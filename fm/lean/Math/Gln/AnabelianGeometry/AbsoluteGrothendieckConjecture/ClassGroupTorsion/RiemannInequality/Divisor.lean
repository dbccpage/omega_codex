import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.RiemannInequality.LinearEquivalence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.RiemannInequality.WeakApproximation

namespace AbsoluteGrothendieck.ClassGroupPTorsion.C
open AbsoluteGrothendieck.ResiduesAndForms.C.Res Polynomial
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg LL dm Dv IsRiemannGenus)
open scoped IntermediateField 
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]


theorem ord_finite (f : F) : (Function.support fun V : Place k F => ord V f).Finite :=
  finite_support_ord₃ f

def dv (k : Type) [Field k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] (f : F) : Dv k F :=
  Finsupp.ofSupportFinite (fun V : Place k F => ord V f) (ord_finite f)

theorem principalDivisor_apply₂ (f : F) (V : Place k F) : dv k f V = ord V f := rfl

theorem deg_eq_finsum (D : Dv k F) : deg D = ∑ᶠ V : Place k F, D V := divisor_deg_eq_finsum₂ D

theorem deg_zero : deg (0 : Dv k F) = 0 := divisor_deg_zero₇

theorem deg_add (D E : Dv k F) : deg (D + E) = deg D + deg E := divisor_deg_add₂₂ D E

theorem deg_neg (D : Dv k F) : deg (-D) = -deg D := divisor_deg_neg₇ D

theorem deg_sub (D E : Dv k F) : deg (D - E) = deg D - deg E := divisor_deg_sub₁₈ D E

theorem deg_smul (n : ℤ) (D : Dv k F) : deg (n • D) = n * deg D := divisor_deg_zsmul₉ n D

theorem deg_single (V : Place k F) (n : ℤ) : deg (Finsupp.single V n) = n := divisor_deg_single₁₃ V n

theorem deg_mono {D E : Dv k F} (h : D ≤ E) : deg D ≤ deg E := divisor_deg_mono₄ h

theorem eq_of_le_of_deg {D E : Dv k F} (h : D ≤ E) (hd : deg E ≤ deg D) : D = E :=
  divisor_eq_of_le_of_deg_le₂ h hd

theorem exists_place : Nonempty (Place k F) := nonempty_place₃

theorem infinite_places : Infinite (Place k F) := infinite_place₃

theorem const_of_regular {f : F} (h : ∀ V : Place k F, 0 ≤ ord V f) : ∃ c : k, f = algebraMap k F c :=
  exists_eq_algebraMap_of_ord_nonneg h

theorem approx (S : Finset (Place k F)) (a : Place k F → F) (n : Place k F → ℤ) :
    ∃ f : F, ∀ V ∈ S, f - a V ≠ 0 ∧ ord V (f - a V) = n V := weak_approximation_ord_sub_eq S a n

def RiemannRochSubmodule₅ (D : Dv k F) : Submodule k F := Submodule.span k (LL D)

theorem mem_riemannRochSpace (D : Dv k F) (f : F) : f ∈ RiemannRochSubmodule₅ D ↔ f = 0 ∨ ∀ V : Place k F, -D V ≤ ord V f :=
  mem_span_riemannRochSpace_iff D f

theorem riemannRochDim_eq_finrank (D : Dv k F) : dm k (LL D) = Module.finrank k (RiemannRochSubmodule₅ D) := rfl

theorem riemannRochSpace_mono₁₂ {D E : Dv k F} (h : D ≤ E) : RiemannRochSubmodule₅ D ≤ RiemannRochSubmodule₅ E := span_riemannRochSpace_mono h

theorem finiteDimensional_riemannRochSpace₂ (D : Dv k F) : FiniteDimensional k (RiemannRochSubmodule₅ D) := finiteDimensional_riemannRochSpace₃ D

theorem riemannRochDim_mono {D E : Dv k F} (h : D ≤ E) : dm k (LL D) ≤ dm k (LL E) := finrank_riemannRochSpace_mono₃ h

theorem riemannRochDim_add_single_le (D : Dv k F) (P : Place k F) : dm k (LL (D + Finsupp.single P 1)) ≤ dm k (LL D) + 1 :=
  finrank_riemannRochSpace_add_single_one_le D P

theorem riemannRochDim_sub_le_deg_sub {D E : Dv k F} (h : D ≤ E) : (dm k (LL E) : ℤ) - dm k (LL D) ≤ deg E - deg D :=
  finrank_riemannRochSpace_sub_le_deg_sub h

theorem riemannRochDim_zero : dm k (LL (0 : Dv k F)) = 1 := finrank_riemannRochSpace_zero₂

theorem riemannRochDim_pos_iff (D : Dv k F) : 0 < dm k (LL D) ↔ ∃ f : F, f ≠ 0 ∧ ∀ V : Place k F, -D V ≤ ord V f :=
  finrank_riemannRochSpace_pos_iff D

theorem riemannRochDim_add_principalDivisor (D : Dv k F) {f : F} (hf : f ≠ 0) : dm k (LL (D + dv k f)) = dm k (LL D) :=
  finrank_riemannRochSpace_add_principalDivisor D hf

theorem dim_riemannRochSpace_le_deg_add_one {D : Dv k F} (h : 0 ≤ D) : (dm k (LL D) : ℤ) ≤ deg D + 1 := by
  have h1 := riemannRochDim_sub_le_deg_sub h
  rw [riemannRochDim_zero, deg_zero] at h1
  push_cast at h1
  omega

end
end AbsoluteGrothendieck.ClassGroupPTorsion.C
