import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.Deformations.InversesInSubring

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open TensorProduct
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion.C
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord Dv LL)

section
variable {k : Type} [Field k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

def orderGeSubmodule₂ (V : Place k F) (n : ℤ) : Submodule k F where
  carrier := {a | OrderAtPlaceBound V n a}
  zero_mem' := Or.inl rfl
  add_mem' ha hb := ord_add_ge V ha hb
  smul_mem' c a ha := by
    by_cases hc : c = 0
    · left; rw [hc, zero_smul]
    · rcases ha with rfl | h
      · left; rw [smul_zero]
      · right; rwa [ord_smul V hc]

theorem mul_mem_orderFiltration {V : Place k F} {m n : ℤ} {a b : F} (ha : a ∈ orderGeSubmodule₂ V m) (hb : b ∈ orderGeSubmodule₂ V n) :
    a * b ∈ orderGeSubmodule₂ V (m + n) := by
  by_cases ha0 : a = 0
  · left; rw [ha0, zero_mul]
  by_cases hb0 : b = 0
  · left; rw [hb0, mul_zero]
  right
  rw [ord_mul V ha0 hb0]
  exact add_le_add (ha.resolve_left ha0) (hb.resolve_left hb0)

theorem orderFiltration_antitone (V : Place k F) {m n : ℤ} (h : m ≤ n) : orderGeSubmodule₂ V n ≤ orderGeSubmodule₂ V m := fun _ ha =>
  ha.imp id fun h1 => h.trans h1

theorem one_mem_orderFiltration (V : Place k F) {n : ℤ} (h : n ≤ 0) : (1 : F) ∈ orderGeSubmodule₂ V n := Or.inr (by rwa [ord_one])

theorem mem_orderFiltration_zero_of_mem {V : Place k F} {a : F} (h : a ∈ V.1) : a ∈ orderGeSubmodule₂ V 0 := Or.inr ((mem_iff_ord V a).1 h)

theorem mem_LS_iff_orderFiltration (E : Dv k F) (a : F) : a ∈ RiemannRochSubmodule₅ E ↔ ∀ V, a ∈ orderGeSubmodule₂ V (-E V) := by
  rw [mem_riemannRochSpace]
  constructor
  · rintro (h | h) V
    · exact Or.inl h
    · exact Or.inr (h V)
  · intro h
    by_cases ha : a = 0
    · exact Or.inl ha
    · exact Or.inr fun V => (h V).resolve_left ha

omit [IsAlgClosed k] in
theorem algebraMap_laurentSeries_eq_C (c : k) : algebraMap k (LaurentSeries k) c = HahnSeries.C c := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]; rfl

def laurentCoeffLinearMap₃ (θ : F →ₐ[k] LaurentSeries k) (j : ℤ) : F →ₗ[k] k where
  toFun a := (θ a).coeff j
  map_add' a b := by rw [map_add, HahnSeries.coeff_add]
  map_smul' c a := by
    show (θ (c • a)).coeff j = c • (θ a).coeff j
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, algebraMap_laurentSeries_eq_C, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul]

theorem coeff_mul_inv_pow_shift {V : Place k F} {u : F} {θ : F →ₐ[k] LaurentSeries k} (h : IsExpansionAtPlace V u θ) (Q : ℕ) (a : F) (j : ℤ) :
    (θ (a * (u ^ Q)⁻¹)).coeff j = (θ a).coeff (j + Q) := by
  have hu : u ^ Q ≠ 0 := pow_ne_zero _ h.1.1
  have h0 : θ (u ^ Q) = HahnSeries.single (Q : ℤ) 1 := by
    rw [map_pow, h.2.1, HahnSeries.single_pow]; simp
  have h1 : θ a = HahnSeries.single (Q : ℤ) 1 * θ (a * (u ^ Q)⁻¹) := by
    rw [← h0, ← map_mul, mul_comm a, mul_inv_cancel_left₀ hu]
  conv_rhs => rw [h1, HahnSeries.coeff_single_mul_add, one_mul]

theorem derivation_mem_orderFiltration {d : Derivation k F F} {K : Dv k F} (hK : IsDivisorOfDualForm d K) {V : Place k F} {u : F}
    {θ : F →ₐ[k] LaurentSeries k} (h : IsExpansionAtPlace V u θ)
    (hθ : ∀ a j, (θ (d a / d u)).coeff j = ((j : k) + 1) * (θ a).coeff (j + 1)) {a : F} (ha : a ∈ orderGeSubmodule₂ V 0) :
    d a ∈ orderGeSubmodule₂ V (-K V) := by
  obtain ⟨hdu, hKV⟩ := hK V u h.1
  have h1 : d a / d u ∈ orderGeSubmodule₂ V 0 := (h.2.2 _ 0).2 fun j hj => by
    rw [hθ]
    rcases (by omega : j + 1 < 0 ∨ j = -1) with h2 | rfl
    · rw [(h.2.2 a 0).1 ha _ h2, mul_zero]
    · simp
  have h2 : d u ∈ orderGeSubmodule₂ V (-K V) := Or.inr (by rw [hKV, neg_neg])
  have := mul_mem_orderFiltration h1 h2
  rwa [div_mul_cancel₀ _ hdu, zero_add] at this

variable {S : Type} [CommRing S] [Algebra k S]

theorem cf_mul_tmul_inv_pow_shift {V : Place k F} {u : F} {θ : F →ₐ[k] LaurentSeries k} (h : IsExpansionAtPlace V u θ) (Q : ℕ) (z : S ⊗[k] F)
    (j : ℤ) : cf S (laurentCoeffLinearMap₃ θ j) (z * ((1 : S) ⊗ₜ[k] (u ^ Q)⁻¹)) = cf S (laurentCoeffLinearMap₃ θ (j + Q)) z := by
  induction z using TensorProduct.induction_on with
  | zero => rw [zero_mul]; rw [cf_zero₂, cf_zero₂]
  | tmul s a =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, cf_tmul₂, cf_tmul₂]
    congr 1
    exact coeff_mul_inv_pow_shift h Q a j
  | add x y hx hy => rw [add_mul, cf_add₂, cf_add₂, hx, hy]

variable [Module.Finite k S]

theorem mem_baseChange_LS_iff (E : Dv k F) (z : S ⊗[k] F) :
    z ∈ (RiemannRochSubmodule₅ E).baseChange S ↔ ∀ V, z ∈ (orderGeSubmodule₂ V (-E V)).baseChange S := by
  simp only [mem_baseChange_iff_forall_cp, mem_LS_iff_orderFiltration]
  exact ⟨fun h V ε => h ε V, fun h ε V => h V ε⟩

theorem mem_baseChange_orderFiltration_iff_cf {V : Place k F} {u : F} {θ : F →ₐ[k] LaurentSeries k} (h : IsExpansionAtPlace V u θ) (m : ℤ) (z : S ⊗[k] F) :
    z ∈ (orderGeSubmodule₂ V m).baseChange S ↔ ∀ j < m, cf S (laurentCoeffLinearMap₃ θ j) z = 0 := by
  rw [mem_baseChange_iff_forall_cp]
  constructor
  · intro hz j hj
    rw [← Module.forall_dual_apply_eq_zero_iff k]
    intro ε
    rw [apply_cf_eq_apply_cp]
    exact (h.2.2 _ m).1 (hz ε) j hj
  · intro hz ε
    refine (h.2.2 _ m).2 fun j hj => ?_
    have := apply_cf_eq_apply_cp (laurentCoeffLinearMap₃ θ j) ε z
    rw [hz j hj, map_zero] at this
    exact this.symm

theorem lTensor_mem_baseChange_orderFiltration {d : Derivation k F F} {K : Dv k F} (hK : IsDivisorOfDualForm d K) {V : Place k F} {u : F}
    {θ : F →ₐ[k] LaurentSeries k} (h : IsExpansionAtPlace V u θ)
    (hθ : ∀ a j, (θ (d a / d u)).coeff j = ((j : k) + 1) * (θ a).coeff (j + 1)) {z : S ⊗[k] F}
    (hz : z ∈ (orderGeSubmodule₂ V 0).baseChange S) : (d : F →ₗ[k] F).lTensor S z ∈ (orderGeSubmodule₂ V (-K V)).baseChange S := by
  rw [mem_baseChange_iff_forall_cp] at hz ⊢
  intro ε
  rw [cp_derivation_lTensor]
  exact derivation_mem_orderFiltration hK h hθ (hz ε)
end
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
