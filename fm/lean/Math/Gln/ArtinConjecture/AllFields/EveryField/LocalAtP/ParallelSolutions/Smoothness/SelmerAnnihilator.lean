import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Models
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Basic
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Presentations
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Defs
import Gln.ArtinConjecture.AllFields.GaloisPoints.FramedLifting.LocallyConstantCochains
namespace ArtinAllFields.EF.Sha
open ArtinSoluble ArtinSoluble.CA DiscreteCohomology Dual Function Gal.Framed Filter
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {S : Set (Place p)} {σ ι A B M M' : Type} [Fintype σ] {v : σ → Place p} {Z : Set σ}
  [CommRing A] [CommRing B] [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A M'] [Fintype ι] [DecidableEq ι] {ρ : MatRep K.toSubgroup ι A}

theorem mittag {F : ℕ → Type} [∀ n, AddCommGroup (F n)] [∀ n, Module A (F n)] (π : ∀ n, M →ₗ[A] F n) (s : ℕ → AffineSubspace A M) (anti : Antitone s)
    (ne : ∀ n, ∃ x, x ∈ s n) (art : ∀ n, ∃ W : Submodule A (F n), IsArtinian A W ∧ ∀ x ∈ s n, ∀ y ∈ s n, π n (x - y) ∈ W) :
    ∃ x : ℕ → M, ∀ n, x n ∈ s n ∧ π n (x (n + 1)) = π n (x n) := by
  have this (n) : ∃ m ≥ n, ∀ x ∈ s m, ∀ k, ∃ y ∈ s k, π n y = π n x := by
    obtain ⟨W, _, w⟩ := art n
    obtain ⟨m, h⟩ := WellFoundedLT.antitone_chain_condition (f := fun k => ((s k).direction.map (π n)).comap W.subtype)
      fun _ _ l => Submodule.comap_mono (Submodule.map_mono (AffineSubspace.direction_le (anti l)))
    refine ⟨n + m, le_self_add, fun x hx k => ?_⟩
    obtain ⟨y, hy⟩ := ne (n + m + k)
    obtain ⟨z, hz, e⟩ := (h (n + m + k) (by omega)).le (x := ⟨_, w x (anti (by omega) hx) y (anti (by omega) hy)⟩)
      ⟨x - y, AffineSubspace.vsub_mem_direction (anti (by omega) hx) (anti (by omega) hy), rfl⟩
    exact ⟨z + y, anti (by omega) (AffineSubspace.vadd_mem_of_mem_direction hz hy), by simp [e]⟩
  choose m l y hy e using this
  let x (n) : {x // x ∈ s (m n)} := Nat.rec (motive := fun n => {x // x ∈ s (m n)}) ⟨_, (ne _).choose_spec⟩ (fun n x => ⟨_, hy n x.1 x.2 _⟩) n
  exact ⟨fun n => (x n).1, fun n => ⟨anti (l n) (x n).2, e n _ (x n).2 _⟩⟩

variable (A M) in
theorem exists_free [IsDomain A] [Module.Finite A M] : ∃ a ≠ (0 : A), ∃ (τ : Type) (_ : Fintype τ) (f : τ → M →ₗ[A] A) (q : τ → M), ∀ m, a • m = ∑ j, f j m • q j := by
  classical
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin (R := A) (M := M)
  obtain ⟨s, li, h⟩ := exists_maximal_linearIndepOn A g
  let N := Submodule.span A (Set.range fun i : s => g i)
  have this (i) : ∃ a ≠ (0 : A), a • g i ∈ N := by
    by_cases m : i ∈ s
    · exact ⟨1, one_ne_zero, N.smul_mem _ (Submodule.subset_span ⟨⟨i, m⟩, rfl⟩)⟩
    · simpa only [Set.image_eq_range] using h i m
  choose a a0 ha using this
  have l : ⊤ ≤ N.comap (LinearMap.lsmul A M (∏ i, a i)) := hg ▸ Submodule.span_le.2 (Set.range_subset_iff.2 fun i => by
    show (∏ i, a i) • g i ∈ N
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_smul]; exact N.smul_mem _ (ha i))
  have b : Module.Basis s A N := .span li
  let F := (LinearMap.lsmul A M (∏ i, a i)).codRestrict N fun _ => l trivial
  refine ⟨∏ i, a i, Finset.prod_ne_zero_iff.2 fun i _ => a0 i, s, inferInstance, fun j => b.coord j ∘ₗ F, fun j => b j, fun m => ?_⟩
  exact (congrArg N.subtype (b.sum_repr (F m)).symm).trans (map_sum _ _ _)

theorem map_tensor (f : M →ₗ[A] M') (g x) : f.compLeft ι (ρ.tensor M g x) = ρ.tensor M' g (f.compLeft ι x) := funext (map_matVec f _ x)

theorem map_cocycle {J y} (h : IsContCocycle A (ρ.tensor M) J y) (f : M →ₗ[A] M') : IsContCocycle A (ρ.tensor M') J fun g => f.compLeft ι (y g) :=
  ⟨fun a b => by rw [h.mul, map_add, map_tensor], h.cont.map _, fun g m => by rw [h.unr g m, map_zero]⟩

theorem map_B1 {H y} (h : y ∈ B1 (ρ.tensor M) H) (f : M →ₗ[A] M') : (fun g => f.compLeft ι (y g)) ∈ B1 (ρ.tensor M') H :=
  let ⟨x, h⟩ := h; ⟨f.compLeft ι x, fun g m => by simp only [h g m, map_sub, map_tensor]⟩

theorem exists_retract {N : Submodule A (ι → M)} (h : N.FG) :
    ∃ (Q : Submodule A M) (r : (ι → M) → ι → Q), Module.Finite A Q ∧ ∀ x ∈ N, Q.subtype.compLeft ι (r x) = x := by
  let Q := ⨆ i, N.map (LinearMap.proj i)
  exact ⟨Q, invFun (Q.subtype.compLeft ι), Module.Finite.iff_fg.2 (Submodule.fg_iSup _ fun i => h.map _),
    fun x h => invFun_eq ⟨fun i => ⟨x i, Submodule.mem_iSup_of_mem i ⟨x, h, rfl⟩⟩, rfl⟩⟩

variable (S v Z ρ) in
def Kills (a : A) : Prop := ∀ (X : Type) [AddCommGroup X] [Module A X], ∀ y ∈ Z1S (ρ.tensor X) S,
  (∀ i ∉ Z, y ∈ B1 (ρ.tensor X) (v i).D) → a • y ∈ B1 (ρ.tensor X) ⊤

theorem Kills.map {a} (h : Kills S v Z ρ a) (φ : A →+* B) : Kills S v Z (ρ.map φ) (φ a) := fun X _ _ => @h X _ (.compHom X φ)

theorem exists_kills [IsCNL A] [IsDomain A] (hK : TotallyComplex K.toSubgroup) (hS : IsLevel K S) (hρ : ρ.IsRep A S)
    (κ : Type) [Field κ] [Algebra A κ] [IsFractionRing A κ]
    (H : ∀ y, IsContCocycle A (ρ.tensor κ) (inertiaOff K S) y → (∀ i ∉ Z, y ∈ B1 (ρ.tensor κ) (v i).D) → y ∈ B1 (ρ.tensor κ) ⊤) :
    ∃ a ≠ 0, Kills S v Z ρ a := by
  classical
  let P (X : Type) [AddCommGroup X] [Module A X] := ∀ y, IsContCocycle A (ρ.tensor X) (inertiaOff K S) y →
    (∀ i ∉ Z, y ∈ B1 (ρ.tensor X) (v i).D) → ∃ a ≠ (0 : A), a • y ∈ B1 (ρ.tensor X) ⊤
  have one : P A := fun y c l => by
    let f := Algebra.linearMap A κ
    obtain ⟨x, e⟩ := H _ (map_cocycle c f) fun i h => map_B1 (l i h) f
    obtain ⟨a, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors A) x
    choose z hz using fun i => show ∃ z, _ from h i
    have ez : f.compLeft ι z = a.1 • x := funext hz
    have inj : Injective (f.compLeft ι) := (IsFractionRing.injective A κ).comp_left
    refine ⟨a, nonZeroDivisors.coe_ne_zero a, z, fun g m => inj ?_⟩
    rw [map_sub, map_tensor, ez, Pi.smul_apply, map_smul, map_smul, ← smul_sub, ← e g m]
  have fin (X : Type) [AddCommGroup X] [Module A X] [Module.Finite A X] : P X := fun y c l => by
    obtain ⟨a, a0, τ, _, f, q, e⟩ := exists_free A X
    choose b b0 hb using fun j => one _ (map_cocycle c (f j)) fun i h => map_B1 (l i h) _
    refine ⟨(∏ j, b j) * a, mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => b0 j) a0, ?_⟩
    convert Submodule.sum_mem _ (t := .univ) fun j _ => Submodule.smul_mem _ (∏ i ∈ Finset.univ.erase j, b i) (map_B1 (hb j) (.toSpanSingleton A X (q j))) using 1
    ext g i
    simp only [Pi.smul_apply, mul_smul, e, Finset.smul_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j m => ?_
    rw [← Finset.prod_erase_mul _ _ m]; simp [mul_smul]
  have all (X : Type) [AddCommGroup X] [Module A X] : P X := fun y c l => by
    choose! x hx using fun i h => show ∃ z, _ from l i h
    obtain ⟨Q, r, _, hr⟩ := exists_retract (c.cont.fg_span.sup (Submodule.fg_span (Set.finite_range x)))
    have ry (g) := hr (y g) (Submodule.mem_sup_left (Submodule.subset_span ⟨g, rfl⟩))
    have rx (g) := hr (x g) (Submodule.mem_sup_right (Submodule.subset_span ⟨g, rfl⟩))
    have inj : Injective (Q.subtype.compLeft ι) := Q.injective_subtype.comp_left
    obtain ⟨a, a0, h⟩ := fin Q (fun g => r (y g)) ⟨fun a b => inj (by simpa only [map_add, map_tensor, ry] using c.mul a b),
      .of_injective _ inj (by simpa only [ry] using c.cont), fun g m => inj (by rw [ry, c.unr g m, map_zero])⟩
      fun i h => ⟨r (x i), fun g m => inj (by simpa only [map_sub, map_tensor, rx, ry] using hx i h g m)⟩
    have := map_B1 h Q.subtype
    simp only [Pi.smul_apply, map_smul, ry] at this
    exact ⟨a, a0, this⟩
  unfold Kills
  by_contra! bad
  choose X i1 i2 y z l bad using fun a : {a : A // a ≠ 0} => bad a a.2
  obtain ⟨m, n, D, u, -, pr, -⟩ := hρ.exists_presents_Z1 hK hS
  choose f _ hf using fun a => show ∃ f, _ from (pr.represents (X a)).surjOn (a := y a)
    ⟨fun g h => (z a).1.2 g h trivial trivial, .of_isLocallyConstant (sm_of_mem_Z1S (z a)).isLocallyConstant, fun g ⟨w, h, k⟩ => (z a).2 w h g k⟩
  have c : (fun g i a => y a g i) ∈ ρ.Z1 A S (∀ a, X a) := by
    simp only [← hf]; exact (pr.represents (∀ a, X a)).mapsTo (x := .pi f) trivial
  obtain ⟨a, a0, h⟩ := all (∀ a, X a) _ c fun i h => by
    choose x hx using fun a => show ∃ z, _ from l a i h
    exact ⟨fun i a => x a i, fun g m => by ext i a; simp [hx a g m, mvec]⟩
  exact bad ⟨a, a0⟩ (map_B1 h (LinearMap.proj (φ := X) ⟨a, a0⟩))

end ArtinAllFields.EF.Sha
