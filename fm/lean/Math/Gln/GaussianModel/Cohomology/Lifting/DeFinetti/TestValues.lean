import Gln.GaussianModel.Cohomology.Lifting.DeFinetti.Defs
import Gln.GaussianModel.Cohomology.Rank.Main
import Gln.GaussianModel.Foundations.Laurent.Series.Completion

namespace GaussianCohomology.DeFinettiTheory
open GaussianFoundations GaussianFoundations.Laurent
open RamanujanBound (copyAlong copyAlong_eq)
variable {k R W I N N' : Type} [Field k] [OpField R] [Algebra k R] [Ring N] [Ring N'] {e e' : Site ↪ Site} {S : Set Site} {a : R}

theorem copyAlg_apply : copyAlg k R e a = copyAlong e a := rfl

theorem copy_congr (l : Lies S a) (h : ∀ s ∈ S, e s = e' s) : copyAlong e a = copyAlong e' a := by
  obtain ⟨T, m, c, l⟩ := l.exists_countable
  obtain ⟨g, k⟩ := Site.exists_extend c e.injective.injOn
  rw [copyAlong_eq l k, copyAlong_eq l fun s n => (k s n).trans (h s (m n))]

theorem lies_copy (e : Site ↪ Site) (l : Lies S a) : Lies (e '' S) (copyAlong e a) := by
  obtain ⟨T, m, c, l⟩ := l.exists_countable
  obtain ⟨g, k⟩ := Site.exists_extend c e.injective.injOn
  exact copyAlong_eq l k ▸ (l.image g).mono ((Set.image_congr k).trans_le (Set.image_mono m))

theorem copy_copy : copyAlong e (copyAlong e' a) = copyAlong (e'.trans e) a := by
  obtain ⟨S, c, l⟩ := exists_lies a
  obtain ⟨g, k⟩ := Site.exists_extend c e'.injective.injOn
  obtain ⟨f, h⟩ := Site.exists_extend (c.image g) e.injective.injOn
  rw [copyAlong_eq l k, copyAlong_eq (l.image g) h, copyAlong_eq (e := e'.trans e) (g := f * g) l fun s m => (h _ ⟨s, m, rfl⟩).trans (congrArg e (k s m)), mul_smul]

theorem exists_conj [Algebra k N] (ρ : R →ₐ[k] N) (e : Site ↪ Site) {ι : Type} [Countable ι] (a : ι → R) :
    ∃ c : N →+* N, (∀ z, (∀ a, Commute (ρ a) z) → c z = z) ∧ ∀ i, c (ρ (copyAlong e (a i))) = ρ (a i) := by
  obtain ⟨S, c, l⟩ := exists_lies a
  obtain ⟨g, h⟩ := Site.exists_extend c e.injective.injOn
  obtain ⟨θ, u, -, s⟩ := exists_swap_of_countable g a Set.countable_empty (by simp)
  obtain ⟨v, q⟩ := u.map ρ
  have key {y z} (w : ρ θ * z = y * ρ θ) : ConjAct.toConjAct v⁻¹ • y = z := by
    rw [← q] at w; simp [ConjAct.units_smul_def, mul_assoc, ← w]
  exact ⟨MulSemiringAction.toRingHom _ N (ConjAct.toConjAct v⁻¹), fun _ h => key (h θ), fun i => key (by
    rw [copyAlong_eq (l.apply i) h, ← map_mul, s, map_mul])⟩

def value (x : Finset (R × W)) (ρ : R → N) (w : W → N) : N := ∑ p ∈ x, ρ p.1 * w p.2

omit [OpField R] in
theorem map_value {F : Type} [FunLike F N N'] [RingHomClass F N N'] (φ : F) (x : Finset (R × W)) (ρ : R → N) (w : W → N) :
    φ (value x ρ w) = value x (fun a => φ (ρ a)) fun b => φ (w b) := by simp [value]

structure Leaf (x : I → Finset (R × W)) where
  index : I
  perm : Laurent.Sym
  site : Site
  sites : Set Site
  mem : site ∈ sites
  lies : ∀ p ∈ x index, Lies sites (perm • p.1)

variable {x : I → Finset (R × W)}

def Leaf.op (u : Leaf x) (ρ : R → N) (w : Site → W → N) : N := value (x u.index) (fun a => ρ (u.perm • a)) (w u.site)

@[simps] def Leaf.copy (u : Leaf x) (g : Laurent.Sym) : Leaf x :=
  ⟨u.index, g * u.perm, g u.site, g '' u.sites, ⟨_, u.mem, rfl⟩, fun p m => mul_smul g u.perm p.1 ▸ (u.lies p m).image g⟩

variable [Ring W] [Algebra k W] [Norm N] [Neumann N] [Algebra k N] (P : Pairing k R W N) (e : Site ↪ Site)

theorem mrank_value_copy {ι κ : Type} [Fintype ι] [Fintype κ] (x : ι → κ → Finset (R × W)) :
    mrank (.of fun i j => value (x i j) (fun a => P.left (copyAlong e a)) P.right) = mrank (.of fun i j => value (x i j) P.left P.right) := by
  obtain ⟨c, f, h⟩ := exists_conj P.left e fun p : Σ i j, x i j => p.2.2.1.1
  rw [← mrank_map _ c]; congr 1; ext i j
  simp only [Matrix.map_apply, Matrix.of_apply, map_value, f _ (P.commute · _)]
  exact Finset.sum_congr rfl fun p m => congrArg (· * _) (h ⟨i, j, p, m⟩)

theorem norm_value_copy (x : Finset (R × W)) : ‖value x (fun a => P.left (copyAlong e a)) P.right‖ = ‖value x P.left P.right‖ := by
  simpa only [mrank_unique, Matrix.of_apply] using mrank_value_copy P e fun _ _ : Unit => x

end GaussianCohomology.DeFinettiTheory
