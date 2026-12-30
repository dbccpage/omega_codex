import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.LeadingForms.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.GenericTwist.Twists
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Wreath.Homomorphisms
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinSoluble.L.Purity₂
variable {p : ℕ} [Fact p.Prime] {C ι κ σ : Type} [NontriviallyNormedField C] [Fintype ι] {Z : Sys p C} {E : Site Z ι}
  {N M L : Subgroup (𝔾 p)} {z z' : Marked p} {g : 𝔾 p} {y : 𝔾 p → ℤ_[p]} {S F : Set (Place p)} {w : κ → Marked p}

namespace PurityLeadingForms
variable (L S F) in
def homs : Submodule ℤ_[p] (𝔾 p → ℤ_[p]) where
  carrier := {y | IsHom L S y ∧ TrivAt L F y}
  zero_mem' := ⟨⟨by simp, continuousOn_const, by simp⟩, by simp [TrivAt]⟩
  add_mem' h k := ⟨⟨fun a i b j => by simp [h.1.add a i b j, k.1.add a i b j]; ring, h.1.cont.add k.1.cont,
    fun w n g i j => by simp [h.1.unr w n g i j, k.1.unr w n g i j]⟩, fun w n g i j => by simp [h.2 w n g i j, k.2 w n g i j]⟩
  smul_mem' c _ h := ⟨⟨fun a i b j => by simp [h.1.add a i b j]; ring, h.1.cont.const_smul c,
    fun w n g i j => by simp [h.1.unr w n g i j]⟩, fun w n g i j => by simp [h.2 w n g i j]⟩

theorem hom_pi {y : 𝔾 p → σ → ℤ_[p]} : IsHom L S y ∧ TrivAt L F y ↔ ∀ j, (y · j) ∈ homs L S F :=
  ⟨fun h j => ⟨⟨fun a i b k => congrFun (h.1.add a i b k) j, continuousOn_pi.1 h.1.cont j, fun w n g i k => congrFun (h.1.unr w n g i k) j⟩,
    fun w n g i k => congrFun (h.2 w n g i k) j⟩, fun h => ⟨⟨fun a i b k => funext fun j => (h j).1.add a i b k,
    continuousOn_pi.2 fun j => (h j).1.cont, fun w n g i k => funext fun j => (h j).1.unr w n g i k⟩, fun w n g i k => funext fun j => (h j).2 w n g i k⟩⟩

theorem exists_fun (f : L →ₜ* Multiplicative ℤ_[p]) (u : ∀ w ∉ S, ∀ x : L, x.1 ∈ w.I → f x = 1) :
    ∃ y : 𝔾 p → ℤ_[p], IsHom L S y ∧ ∀ g (h : g ∈ L), y g = (f ⟨g, h⟩).toAdd := by
  classical
  obtain ⟨y, e⟩ : ∃ y : 𝔾 p → ℤ_[p], ∀ g (h : g ∈ L), y g = (f ⟨g, h⟩).toAdd :=
    ⟨fun g => if h : g ∈ L then (f ⟨g, h⟩).toAdd else 0, fun _ h => dif_pos h⟩
  exact ⟨y, ⟨fun a i b j => by rw [e a i, e b j, e _ (mul_mem i j)]; exact map_mul f ⟨a, i⟩ ⟨b, j⟩,
    continuousOn_iff_continuous_restrict.2 ((continuous_toAdd.comp f.continuous).congr fun g => (e g g.2).symm),
    fun w n g i j => (e g j).trans (u w n _ i)⟩, e⟩

theorem triv_prime (h : IsHom L S y) {v : Place p} (k : ∀ g ∈ v.D, g ∈ L → y g = 0) : TrivAt L (v.prime L) y := by
  rintro _ ⟨l, m, rfl⟩ g d i
  rw [← WreathDefect.Hom.conj h.add (inv_mem m) i, inv_inv]
  exact k _ (Place.mem_D_smul.1 d) (mul_mem (mul_mem (inv_mem m) i) m)

theorem triv_marked (o : IsOpen (L : Set (𝔾 p))) (h : IsHom L S y) (d : z.IsDeep L) (a : y z.τ = 0) (b : y z.φ = 0) : TrivAt L (z.w.prime L) y :=
  triv_prime h fun _ i j => (d.toIsOver.D_le (K := ⟨L, o⟩) (H := WreathDefect.Hom.ker h.add)
    (h.cont.preimage_isClosed_of_isClosed (L.isClosed_of_isOpen o) (isClosed_singleton (x := 0))) ⟨d.isTau.1.2, a⟩ ⟨d.isFrob.mem, b⟩ ⟨i, j⟩).2
end PurityLeadingForms

namespace Site
open PurityLeadingForms

theorem smul_mem (m : g ∈ Z.K) : z ∈ E.Q → g • z ∈ E.Q := fun ⟨i, l, k, e⟩ => ⟨i, g * l, mul_mem m k, by rw [mul_smul, e]⟩
theorem q_mem (i) : E.q i ∈ E.Q := ⟨i, 1, one_mem _, one_smul _ _⟩
theorem isDeep : z ∈ E.Q → z.IsDeep Z.K := fun ⟨i, _, k, e⟩ => e ▸ (E.deep i).conj (Place.Aux.conj_iff k)
theorem w_mem : z ∈ E.Q → z.w ∈ E.P := fun ⟨i, l, k, e⟩ => Set.mem_iUnion.2 ⟨i, l, k, congrArg Marked.w e⟩
theorem exists_mark {v} (h : v ∈ E.P) : ∃ z ∈ E.Q, z.w = v := let ⟨i, l, k, e⟩ := Set.mem_iUnion.1 h; ⟨_, ⟨i, l, k, rfl⟩, e⟩

theorem notMem_S {v} (h : v ∈ E.P) : v ∉ E.S := by
  obtain ⟨i, l, k, rfl⟩ := Set.mem_iUnion.1 h
  exact mt (E.level.stable.smul_mem_iff k).1 (E.notMem i)

theorem w_inj : z ∈ E.Q → z' ∈ E.Q → z.w = z'.w → z = z' := by
  rintro ⟨i, g, k, rfl⟩ ⟨j, l, m, rfl⟩ e
  obtain ⟨g, rfl⟩ := mul_left_surjective l g
  replace k : g ∈ Z.K := (mul_mem_cancel_left m).1 k
  simp only [mul_smul, Marked.smul_w, smul_left_cancel_iff] at e ⊢
  obtain rfl := E.inj i j g k e
  have d := E.deep i
  have c {x} h := (d.deep.commute (x := x) ⟨Place.mem_D.2 e, k⟩ h).mul_inv_cancel
  exact Marked.ext e (c ⟨Place.I_le_D _ d.isTau.1.1, d.isTau.1.2⟩) (c ⟨d.isFrob.mem_D, d.isFrob.mem⟩)

theorem orb_iff (le : L ≤ Z.K) (h : z ∈ E.Q) (h' : z' ∈ E.Q) : z' ∈ orb L z ↔ z'.w ∈ z.w.prime L :=
  exists_congr fun _ => and_congr_right fun m => ⟨congrArg Marked.w, w_inj (smul_mem (le m) h) h'⟩

variable (E)
theorem primeSet : IsPrimeSet Z.K E.P := by
  convert isPrimeSet_primesOf Z.K.toSubgroup ((Set.finite_range fun i => (E.q i).w).image _)
  ext; simp [P, primesOf, Place.prime]

theorem levelT : IsLevel Z.K E.T := E.level.union E.primeSet
theorem subT : E.S ⊆ E.T := Set.subset_union_left
theorem reps_q : E.Reps Z.K E.q := ⟨q_mem, fun i => w_mem (q_mem i), fun _ => Set.mem_iUnion.1, E.inj⟩

theorem exists_reps (o : Z.Ok L) : ∃ (n : ℕ) (w : Fin n → Marked p), E.Reps L w := by
  obtain ⟨n, v, h⟩ := (E.primeSet.mono (Z.reach o).le).exists_reps (K := ⟨L, Z.isOpen o⟩)
  choose w m e using fun i => exists_mark (h.mem i)
  exact ⟨n, w, m, by simp only [e]; exact h⟩
variable {E}

theorem Reps.surj (r : E.Reps L w) (le : L ≤ Z.K) (h : z ∈ E.Q) : ∃ i, z ∈ orb L (w i) :=
  (r.reps.surj _ (w_mem h)).imp fun i => (orb_iff le (r.mem i) h).2

theorem Reps.inj (r : E.Reps L w) {i j} : w i ∈ orb L (w j) → i = j := fun ⟨g, m, e⟩ => (r.reps.inj j i g m (congrArg Marked.w e)).symm

theorem Fld.le (f : E.Fld L) : L ≤ Z.K := (Z.reach f.ok).le

theorem Fld.mono (f : E.Fld N) (le : N ≤ L) (o : Z.Ok L) : E.Fld L :=
  ⟨o, Z.wide_mono f.wide f.ok o le le_rfl, fun w n => (f.unram w n).trans le, fun M l => f.onto M (le.trans l)⟩

theorem Fld.prime (f : E.Fld L) (h : z ∈ E.Q) : z.w.prime L ⊆ E.P := fun _ ⟨_, m, e⟩ => e ▸ w_mem (smul_mem (f.le m) h)

theorem Fld.tau (f : E.Fld L) (h : z ∈ E.Q) : z.τ ∈ L := f.unram _ (notMem_S (w_mem h)) (isDeep h).isTau.1

theorem Fld.deg (f : E.Fld L) (h : z ∈ E.Q) : ∃ d : ℕ, (∀ n, z.φ ^ n ∈ L ↔ d ∣ n) ∧ Marked.IsDeep ⟨z.w, z.τ, z.φ ^ d⟩ L :=
  have d := isDeep h
  have u := f.unram _ (notMem_S (w_mem h))
  ⟨_, d.isFrob.pow_mem_iff (L := ⟨L, Z.isOpen f.ok⟩) f.le u, ⟨d.moving, ⟨⟨d.isTau.1.1, (f.tau h :)⟩, fun s k => d.isTau.2 s ⟨k.1, f.le k.2⟩⟩,
    d.isFrob.pow (L := ⟨L, Z.isOpen f.ok⟩) f.le u⟩, d.deep.mono f.le⟩

theorem Fld.coord (f : E.Fld L) (d : ∀ i, (w i).IsDeep L) (r : IsReps L E.P fun i => (w i).w) (a b : κ → ℤ_[p]) :
    ∃ y ∈ homs L E.T (pPlaces p), ∀ i, y (w i).τ = a i ∧ y (w i).φ = b i := by
  choose c c₁ c₂ _ using fun i => Marked.IsDeep.exists_coords (K := ⟨L, Z.isOpen f.ok⟩) (d i)
  obtain ⟨F, h₁, h₂, h₃⟩ := f.onto ⟨L, Z.isOpen f.ok⟩ le_rfl f.le _ (fun i => .inr (r.mem i)) r.inj fun i =>
    (ArtinSoluble.Aux.mulHom (.mk' (fun x : ℤ_[p] × ℤ_[p] => x.1 * a i + x.2 * b i) fun _ _ => by simp; ring)
      ((continuous_fst.mul continuous_const).add (continuous_snd.mul continuous_const))).comp (c i)
  obtain ⟨y, h, e⟩ := exists_fun (S := E.T) F fun v n => h₃ v fun k => n (k.elim (.imp_left (@E.level.2 v)) .inl)
  refine ⟨y, ⟨h, fun v m g i j => (e g j).trans (h₂ v (.inl m)
    (fun i ⟨l, k, e⟩ => notMem_S (e ▸ E.primeSet.stable l (f.le k) _ (r.mem i)) (E.level.2 m)) _ i)⟩, fun i => ?_⟩
  have k {x} (m : x ∈ (w i).w.D ⊓ L) : y x = (c i ⟨x, m⟩).toAdd.1 * a i + (c i ⟨x, m⟩).toAdd.2 * b i := (e x m.2).trans (h₁ i _ m.1)
  constructor
  · rw [k ⟨Place.I_le_D _ (d i).isTau.1.1, (d i).isTau.1.2⟩, c₁ i _ rfl]; simp
  · rw [k ⟨(d i).isFrob.mem_D, (d i).isFrob.mem⟩, c₂ i _ rfl]; simp

theorem Fld.exists_arc (f : E.Fld L) (r : E.Reps L w) (t : κ → ℤ_[p]) : ∃ y, E.Arc L y ∧ ∀ i, y (w i).τ = t i := by
  choose d dv dp using fun i => f.deg (r.mem i)
  obtain ⟨y, h, e⟩ := f.coord dp r.reps t (-d ·)
  refine ⟨y, ⟨h.1, h.2, fun z q n k => ?_⟩, fun i => (e i).1⟩
  obtain ⟨i, l, m, rfl⟩ := r.surj f.le q
  rw [Marked.smul_φ, conj_pow] at k ⊢
  rw [Place.Aux.conj_iff m] at k
  obtain ⟨n, rfl⟩ := (dv i n).1 k
  rw [WreathDefect.Hom.conj h.1.add m k, pow_mul, WreathDefect.Hom.pow h.1.add ((dv i _).2 dvd_rfl), (e i).2]; push_cast; ring

theorem Arc.mono (h : E.Arc L y) (le : M ≤ L) : E.Arc M y :=
  ⟨Gen.hmono h.hom le le_rfl, fun w m g i j => h.triv w m g i (le j), fun z m d k => h.frob z m d (le k)⟩

theorem Arc.conj (h : E.Arc L y) (m : g ∈ Z.K) (n : ∀ l ∈ L, g * l * g⁻¹ ∈ L) : E.Arc L fun l => y (g * l * g⁻¹) :=
  ⟨⟨fun a i b j => by rw [← h.hom.add _ (n a i) _ (n b j), conj_mul], h.hom.cont.comp (IsTopologicalGroup.continuous_conj g).continuousOn n,
    fun v k l i j => h.hom.unr (g • v) (mt (E.levelT.stable.smul_mem_iff m).1 k) _ (by simpa) (n l j)⟩,
    fun v k l i j => h.triv (g • v) (by simpa) _ (by simpa) (n l j),
    fun z k d i => by simpa using h.frob _ (smul_mem m k) d (by simpa using n _ i)⟩

variable [NormedAlgebra ℚ_[p] C]

variable (E) in
def sl (y : 𝔾 p → ℤ_[p]) (z : E.Q) : C := algebraMap ℚ_[p] C (y z.1.τ)

variable (E L) in
def Slope (t : E.Q → C) : Prop := ∀ z z' : E.Q, z.1 ∈ orb L z'.1 → t z = t z'

theorem Slope.mono {t} (h : E.Slope L t) (le : M ≤ L) : E.Slope M t := fun _ _ m => h _ _ (orb_mono le m)

theorem Fld.slope (f : E.Fld L) (h : E.Arc L y) : E.Slope L (E.sl y) := fun z z' ⟨l, m, e⟩ => by
  rw [sl, ← e, Marked.smul_τ, WreathDefect.Hom.conj h.hom.add m (f.tau z'.2), sl]

open MvPolynomial

theorem Fld.dense [Finite κ] (f : E.Fld L) {P : κ → MvPolynomial E.Q C} (h : ∀ k, ∃ t, E.Slope L t ∧ (P k).eval t ≠ 0) :
    ∃ y, E.Arc L y ∧ ∀ k, (P k).eval (E.sl y) ≠ 0 := by
  have := Fintype.ofFinite κ
  obtain ⟨n, w, r⟩ := E.exists_reps f.ok
  choose π hπ using fun z : E.Q => r.surj f.le z.2
  by_contra! no
  obtain ⟨k, -, z⟩ := Finset.prod_eq_zero_iff.1 <| funext_set (p := ∏ k, (P k).rename π) (q := 0)
    (fun _ => Set.range fun a : ℤ_[p] => algebraMap ℚ_[p] C a) (fun _ => Set.infinite_range_of_injective
      ((algebraMap ℚ_[p] C).injective.comp fun _ _ => PadicInt.ext)) fun x m => by
    choose t ht using fun i => m i trivial
    obtain ⟨y, a, e⟩ := f.exists_arc r t
    have : x ∘ π = E.sl y := _root_.funext fun z => by rw [f.slope a z ⟨_, r.mem _⟩ (hπ z), sl, e]; exact (ht _).symm
    simpa [Finset.prod_eq_zero_iff, eval_rename, this] using no y a
  obtain ⟨t, s, ne⟩ := h k
  rw [show t = (fun i => t ⟨_, r.mem i⟩) ∘ π from _root_.funext fun z => s _ _ (hπ z), ← eval_rename, z] at ne
  exact ne (map_zero _)

theorem Fld.ext (f : E.Fld L) (P P' : MvPolynomial E.Q C) {t} (s : E.Slope L t) (h : ∀ y, E.Arc L y → P.eval (E.sl y) = P'.eval (E.sl y)) :
    P.eval t = P'.eval t := by
  by_contra n
  obtain ⟨y, a, n⟩ := f.dense (P := fun _ : Unit => P - P') fun _ => ⟨t, s, by rwa [map_sub, sub_ne_zero]⟩
  simp [h y a] at n

end Site
end ArtinSoluble.L.Purity₂
