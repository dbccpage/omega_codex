import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part13
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.SecondLemmas.Part03

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
section
variable {p : ℕ} [Fact p.Prime] {Q Q' : Type} [Group Q] [TopologicalSpace Q] [Group Q'] [TopologicalSpace Q'] {n : ℕ} (a b : Fin n → Q)
def generatorSystemBilinForm : LinearMap.BilinForm ℤ_[p] (Q → ℤ_[p]) :=
  LinearMap.mk₂ ℤ_[p] (fun E E' => ∑ i, (E (a i) * E' (b i) - E (b i) * E' (a i)))
    (fun x y z => by simp only [Pi.add_apply, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring)
    (fun c x y => by simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring)
    (fun x y z => by simp only [Pi.add_apply, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring)
    (fun c x y => by simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring)
omit [TopologicalSpace Q] in
theorem generatorSystemBilinForm_swap (E E' : Q → ℤ_[p]) : generatorSystemBilinForm a b E E' = -generatorSystemBilinForm a b E' E := by
  show ∑ i, (E (a i) * E' (b i) - E (b i) * E' (a i)) = -∑ i, (E' (a i) * E (b i) - E' (b i) * E (a i))
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring
variable {a b}
theorem v4_hc (f : Q' →* Q) (cf : Continuous f) {E : Q → ℤ_[p]} (h : E ∈ HomClassModule p) : E ∘ f ∈ HomClassModule p :=
  mem_homClassModule_iff.2 ⟨(mem_homClassModule_iff.1 h).1.comp cf, fun x y => by simp [(mem_homClassModule_iff.1 h).2]⟩
theorem cupProductVanishes_comp (f : Q' →* Q) (cf : Continuous f) {E E' : Q → ℤ_[p]} (h : CupProductVanishes E E') : CupProductVanishes (E ∘ f) (E' ∘ f) := by
  obtain ⟨φ, c, e⟩ := h
  exact ⟨φ ∘ f, c.comp cf, fun x y => by simp [e]⟩
theorem v4_one {E : Q → ℤ_[p]} (h : E ∈ HomClassModule p) : E 1 = 0 := by
  have := (mem_homClassModule_iff.1 h).2 1 1
  rw [mul_one] at this
  linear_combination -this
theorem v4_neg {E : Q → ℤ_[p]} (h : E ∈ HomClassModule p) (x : Q) : E x⁻¹ = -E x := by
  have := (mem_homClassModule_iff.1 h).2 x x⁻¹
  rw [mul_inv_cancel, v4_one h] at this
  linear_combination -this
theorem Hm_inner_invariant {E : Q → ℤ_[p]} (h : E ∈ HomClassModule p) (x y : Q) : E (x * y * x⁻¹) = E y := by
  rw [(mem_homClassModule_iff.1 h).2, (mem_homClassModule_iff.1 h).2, v4_neg h]
  ring
theorem v4_inv (om : ∀ E ∈ HomClassModule (P := Q) p, ∀ E' ∈ HomClassModule p, CupProductVanishes E E' ↔ generatorSystemBilinForm a b E E' = 0) (κ : Q →* Q) (cκ : Continuous κ) {x₀ y₀ : Q → ℤ_[p]} (hx : x₀ ∈ HomClassModule p) (hy : y₀ ∈ HomClassModule p)
    (ex : x₀ ∘ κ = x₀) (ey : y₀ ∘ κ = y₀) (ne : ¬ CupProductVanishes x₀ y₀) {E E' : Q → ℤ_[p]} (hE : E ∈ HomClassModule p) (hE' : E' ∈ HomClassModule p) : generatorSystemBilinForm a b (E ∘ κ) (E' ∘ κ) = generatorSystemBilinForm a b E E' := by
  let r : HomClassModule (P := Q) p →ₗ[ℤ_[p]] HomClassModule (P := Q) p := (LinearMap.funLeft ℤ_[p] ℤ_[p] κ).restrict fun x hx => v4_hc κ cκ hx
  have := nf_eq ((generatorSystemBilinForm a b).restrict (HomClassModule p)) (((generatorSystemBilinForm a b).restrict (HomClassModule p)).comp r r) (fun x y h => (om _ (r x).2 _ (r y).2).1 (cupProductVanishes_comp κ cκ ((om _ x.2 _ y.2).2 h)))
    (x₀ := ⟨x₀, hx⟩) (y₀ := ⟨y₀, hy⟩) (fun h => ne ((om _ hx _ hy).2 h)) (by
      show generatorSystemBilinForm a b (x₀ ∘ κ) (y₀ ∘ κ) = generatorSystemBilinForm a b x₀ y₀
      rw [ex, ey])
  exact congrFun (congrArg DFunLike.coe (congrFun (congrArg DFunLike.coe this) ⟨E, hE⟩)) ⟨E', hE'⟩
theorem v4_fin (u : ∀ α β, ∃! E : Q → ℤ_[p], E ∈ HomClassModule p ∧ E ∘ a = α ∧ E ∘ b = β) (T : Submodule ℤ_[p] (Q → ℤ_[p])) (hT : T ≤ HomClassModule p) : Module.Finite ℤ_[p] T ∧ Module.Free ℤ_[p] T := by
  let ev : T →ₗ[ℤ_[p]] (Fin n → ℤ_[p]) × (Fin n → ℤ_[p]) := ((LinearMap.funLeft ℤ_[p] ℤ_[p] a).prod (LinearMap.funLeft ℤ_[p] ℤ_[p] b)).comp T.subtype
  have inj : Function.Injective ev := fun x y e => Subtype.ext ((u (x.1 ∘ a) (x.1 ∘ b)).unique ⟨hT x.2, rfl, rfl⟩ ⟨hT y.2, (congrArg Prod.fst e).symm, (congrArg Prod.snd e).symm⟩)
  exact ⟨Module.Finite.of_injective ev inj, Module.Free.of_equiv (LinearEquiv.ofInjective ev inj).symm⟩
end
theorem v4_bij {p : ℕ} [Fact p.Prime] {T : Type} [AddCommGroup T] [Module ℤ_[p] T] [Module.Finite ℤ_[p] T] [Module.Free ℤ_[p] T] (ω : LinearMap.BilinForm ℤ_[p] T)
    (h : ∀ x, (∀ y, (p : ℤ_[p]) ∣ ω x y) → ∃ x', x = (p : ℤ_[p]) • x') : Function.Bijective ω := by
  classical
  let b := Module.Free.chooseBasis ℤ_[p] T
  let M : Matrix _ _ ℤ_[p] := Matrix.of fun i j => ω (b i) (b j)
  have fm : ∀ (w : _ → ℤ_[p]) j, ω (∑ i, w i • b i) (b j) = (Matrix.vecMul w M) j := fun w j => by
    simp [Matrix.vecMul, dotProduct, M, map_sum, LinearMap.sum_apply]
  have dz : ∀ x : ℤ_[p], PadicInt.toZMod x = 0 ↔ (p : ℤ_[p]) ∣ x := fun x => by
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
  have ud : IsUnit M.det := by
    by_contra nu
    have d0 : (M.map (PadicInt.toZMod (p := p))).det = 0 := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, dz, ← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p]
      exact (IsLocalRing.mem_maximalIdeal _).2 nu
    obtain ⟨v, v0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.2 d0
    have lw : ∀ i, PadicInt.toZMod (((v i).val : ℕ) : ℤ_[p]) = v i := fun i => by rw [map_natCast, ZMod.natCast_zmod_val]
    obtain ⟨x', hx'⟩ := h (∑ i, (((v i).val : ℕ) : ℤ_[p]) • b i) fun y => by
      rw [← b.sum_repr y, map_sum]
      refine Finset.dvd_sum fun j _ => ?_
      rw [map_smul, smul_eq_mul]
      refine Dvd.dvd.mul_left ((dz _).1 ?_) _
      rw [fm]
      have := congrFun hv j
      simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Pi.zero_apply] at this ⊢
      rw [map_sum, ← this]
      exact Finset.sum_congr rfl fun i _ => by rw [map_mul, lw]
    refine v0 (funext fun i => ?_)
    have := congrArg (fun z => b.repr z i) hx'
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, b.repr_self, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
    rw [Pi.zero_apply, ← lw i, this, dz]
    exact Dvd.intro _ rfl
  refine ⟨fun x y e => ?_, fun φ => ⟨∑ i, (Matrix.vecMul (fun j => φ (b j)) M⁻¹) i • b i, b.ext fun j => ?_⟩⟩
  · have e0 : ω (x - y) = 0 := by rw [map_sub, e, sub_self]
    have : Matrix.vecMul (fun i => b.repr (x - y) i) M = 0 := funext fun j => by rw [← fm, b.sum_repr, e0]; rfl
    have := Matrix.eq_zero_of_vecMul_eq_zero ud.ne_zero this
    exact sub_eq_zero.1 (b.repr.injective (Finsupp.ext fun i => by simpa using congrFun this i))
  · rw [fm, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ ud, Matrix.vecMul_one]
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
