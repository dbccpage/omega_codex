import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.Divisors.DimensionBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.Divisors.WeakApproximation

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem ord_finite (f : F) : (Function.support fun V : Place k F => ord V f).Finite :=
  finite_support_ord₂ f

theorem finite_support_ordw (f : F) : (Function.support fun V : Place k F => formOrder₂ V f).Finite :=
  ordw_support_finite f

def dv (k : Type) [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] (f : F) : Dv k F :=
  Finsupp.ofSupportFinite (fun V : Place k F => ord V f) (ord_finite f)

def dw (k : Type) [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] (f : F) : Dv k F :=
  Finsupp.ofSupportFinite (fun V : Place k F => formOrder₂ V f) (finite_support_ordw f)

theorem principal_divisor_apply_eq_ord (f : F) (V : Place k F) : dv k f V = ord V f := rfl

theorem form_divisor_apply_eq_formOrder (f : F) (V : Place k F) : dw k f V = formOrder₂ V f := rfl

theorem deg_eq_finsum (D : Dv k F) : deg D = ∑ᶠ V : Place k F, D V := divisor_deg_eq_finsum D

theorem deg_zero : deg (0 : Dv k F) = 0 := divisor_deg_zero₆

theorem deg_add (D E : Dv k F) : deg (D + E) = deg D + deg E := divisor_deg_add₂₁ D E

theorem deg_neg (D : Dv k F) : deg (-D) = -deg D := divisor_deg_neg₆ D

theorem deg_sub (D E : Dv k F) : deg (D - E) = deg D - deg E := divisor_deg_sub₁₇ D E

theorem deg_smul (n : ℤ) (D : Dv k F) : deg (n • D) = n * deg D := divisor_deg_smul n D

theorem deg_single (V : Place k F) (n : ℤ) : deg (Finsupp.single V n) = n := divisor_deg_single₁₂ V n

theorem deg_mono {D E : Dv k F} (h : D ≤ E) : deg D ≤ deg E := divisor_deg_mono₃ h

theorem eq_of_le_of_deg {D E : Dv k F} (h : D ≤ E) (hd : deg E ≤ deg D) : D = E :=
  divisor_eq_of_le_of_deg_le h hd

theorem deg_principal_divisor_eq_zero₂ (f : F) : deg (dv k f) = 0 := deg_divisor_of_function f

theorem exists_place : Nonempty (Place k F) := nonempty_place₂

theorem infinite_places : Infinite (Place k F) := infinite_place₂

theorem const_of_regular {f : F} (h : ∀ V : Place k F, 0 ≤ ord V f) : ∃ c : k, f = algebraMap k F c :=
  exists_const_of_ord_nonneg h

theorem approx (S : Finset (Place k F)) (a : Place k F → F) (n : Place k F → ℤ) :
    ∃ f : F, ∀ V ∈ S, f - a V ≠ 0 ∧ ord V (f - a V) = n V := weak_approximation_ord S a n

def RiemannRochSubspace₄ (D : Dv k F) : Submodule k F := Submodule.span k (LL D)

def FormSubspaceOfDivisor (D : Dv k F) : Submodule k F := Submodule.span k (WW D)

theorem mem_riemannRochSpace_iff₆ (D : Dv k F) (f : F) : f ∈ RiemannRochSubspace₄ D ↔ f = 0 ∨ ∀ V : Place k F, -D V ≤ ord V f :=
  mem_span_riemannRoch_iff D f

theorem mem_formSubspaceOfDivisor_iff (D : Dv k F) (f : F) : f ∈ FormSubspaceOfDivisor D ↔ f = 0 ∨ ∀ V : Place k F, D V ≤ formOrder₂ V f := by
  have h : WW D = LL (dw k (1 : F) - D) :=
    WW_eq_LL_of_eq_ordw_one_sub D _ (fun V => by rw [Finsupp.sub_apply, form_divisor_apply_eq_formOrder])
  unfold FormSubspaceOfDivisor
  rw [← SetLike.mem_coe, h, coe_span_riemannRoch, ← h]
  rfl

theorem dim_eq_finrank_riemannRochSpace (D : Dv k F) : dm k (LL D) = Module.finrank k (RiemannRochSubspace₄ D) := rfl

theorem dm_WW_eq_finrank_WS (D : Dv k F) : dm k (WW D) = Module.finrank k (FormSubspaceOfDivisor D) := rfl

theorem formsWithDivisorGe_eq_riemannRoch_canonical_sub (D : Dv k F) : WW D = LL (dw k (1 : F) - D) :=
  WW_eq_LL_of_eq_ordw_one_sub D _ (fun V => by rw [Finsupp.sub_apply, form_divisor_apply_eq_formOrder])

theorem riemannRochSpace_mono₁₁ {D E : Dv k F} (h : D ≤ E) : RiemannRochSubspace₄ D ≤ RiemannRochSubspace₄ E := span_riemannRoch_mono h

theorem riemannRochSpace_finiteDimensional (D : Dv k F) : FiniteDimensional k (RiemannRochSubspace₄ D) := finiteDimensional_span_riemannRoch D

theorem finiteDimensional_WS (D : Dv k F) : FiniteDimensional k (FormSubspaceOfDivisor D) := by
  unfold FormSubspaceOfDivisor
  rw [formsWithDivisorGe_eq_riemannRoch_canonical_sub]
  exact finiteDimensional_span_riemannRoch _

theorem dim_riemannRoch_mono {D E : Dv k F} (h : D ≤ E) : dm k (LL D) ≤ dm k (LL E) := finrank_span_riemannRoch_mono h

theorem dim_riemannRoch_add_single_le (D : Dv k F) (P : Place k F) : dm k (LL (D + Finsupp.single P 1)) ≤ dm k (LL D) + 1 :=
  finrank_span_riemannRoch_add_single_le D P

theorem dim_riemannRoch_sub_le_deg_sub {D E : Dv k F} (h : D ≤ E) : (dm k (LL E) : ℤ) - dm k (LL D) ≤ deg E - deg D :=
  finrank_span_riemannRoch_sub_le_deg_sub h

theorem dim_riemannRoch_zero : dm k (LL (0 : Dv k F)) = 1 := finrank_span_riemannRoch_zero

theorem dim_riemannRoch_eq_zero_of_deg_neg {D : Dv k F} (h : deg D < 0) : dm k (LL D) = 0 := finrank_span_LL_eq_zero_of_deg_neg h

theorem dim_riemannRoch_le_deg_add_one {D : Dv k F} (h : -1 ≤ deg D) : (dm k (LL D) : ℤ) ≤ deg D + 1 := finrank_span_LL_le_deg_add_one h

theorem dim_riemannRoch_pos_iff (D : Dv k F) : 0 < dm k (LL D) ↔ ∃ f : F, f ≠ 0 ∧ ∀ V : Place k F, -D V ≤ ord V f :=
  finrank_span_riemannRoch_pos_iff D

theorem dim_riemannRoch_add_principal (D : Dv k F) {f : F} (hf : f ≠ 0) : dm k (LL (D + dv k f)) = dm k (LL D) :=
  finrank_span_riemannRoch_add_divisorOfFunction D hf

theorem primitivePartOrderPPoint_holds : OrderStatement k F := by
  unfold OrderStatement
  refine ⟨fun V t f ht hf => ⟨ord_spec V ht hf, ordw_eq_ord_div_dx_uniformizer V ht f⟩,
    fun f => ⟨ord_finite f, finite_support_ordw f⟩, fun D => ⟨coe_span_riemannRoch D, ?_⟩⟩
  rw [formsWithDivisorGe_eq_riemannRoch_canonical_sub D]
  exact coe_span_riemannRoch _

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
