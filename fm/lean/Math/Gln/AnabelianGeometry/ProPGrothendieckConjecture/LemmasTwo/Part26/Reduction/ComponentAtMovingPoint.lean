import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part06

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open AbsoluteGrothendieck.ResiduesAndForms.C.Res Finsupp TensorProduct
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (Dv LL dm)
open AbsoluteGrothendieck.ClassGroupPTorsion.C (RiemannRochSubmodule₅)
section
variable {k F : Type} [Field k] [Field F] [Algebra k F]
def al {g : ℕ} (θ : Fin g → F →ₐ[k] LaurentSeries k) (q : ℕ) (i : Fin g) (r : ℕ) (h : F) : MvPowerSeries (Fin g) k := (PowerSeries.mk fun j => (θ i h).coeff (r + q * j - q)).subst (MvPowerSeries.X i : MvPowerSeries (Fin g) k)
def cf (S : Type) [CommRing S] [Algebra k S] (φ : F →ₗ[k] k) (f : S ⊗[k] F) : S := TensorProduct.rid k S (φ.lTensor S f)
end
def A2 (R : ∀ (_ g : ℕ) (k : Type) [Field k] [IsAlgClosed k] (Y : Fn k), Derivation k Y.F Y.F → (_ _ : Dv k Y.F) → (Fin g → Y.F →ₐ[k] LaurentSeries k) → Prop) : Prop :=
  A1 fun p g k _ _ Y d _ K => ∀ (P : Fin g → Place k Y.F) (u : Fin g → Y.F) (θ : Fin g → _) D, Function.Injective P → (∀ i, IsExpansionAtPlace (P i) (u i) (θ i) ∧ d (u i) = 1) → D = ∑ i, single (P i) 1 → dm k (LL D) = 1 → R p g k Y d K D θ
def DualFunctionStatement : Prop := A2 fun p g k _ _ Y d K D θ => ∀ (S : Type) [CommRing S] [Algebra k S] [IsLocalRing S] [Module.Finite k S] (π : MvPowerSeries (Fin g) k →ₐ[k] S) (q : ℕ) (l : Fin g → ℕ → S) o, l o q = 1 →
  (∀ h ∈ LL (K + (q + 1) • D), ∑ i, ∑ r ∈ Finset.range (q + 1), l i r * π (al θ (q + 1) i r h) = 0) → ∃ f f' : S ⊗[k] Y.F, f * f' = 1 ∧ f' ∈ (RiemannRochSubmodule₅ ((q + 1) • D)).baseChange S ∧
    (∀ i (φ : Y.F →ₗ[k] k), (∀ a, φ a = (θ i a).coeff (-(q + 1))) → Associated (cf S φ f') (π (.X i))) ∧ (q + 1 = p → (d : Y.F →ₗ[k] Y.F).lTensor S f * f' ∈ IsLocalRing.maximalIdeal S • (RiemannRochSubmodule₅ K).baseChange S)
def BoundedOrderStatement : Prop := A2 fun p g k _ _ Y d K D _ => ∀ (S : Type) [CommRing S] [Algebra k S] [IsLocalRing S] [Module.Finite k S] (f f' : S ⊗[k] Y.F), f * f' = 1 → f' ∈ (RiemannRochSubmodule₅ (p • D)).baseChange S →
  (d : Y.F →ₗ[k] Y.F).lTensor S f * f' ∈ IsLocalRing.maximalIdeal S • (RiemannRochSubmodule₅ K).baseChange S → ∀ φ : Y.F →ₗ[k] k, φ 1 = 0 → cf S φ f' ^ p ^ g = 0
def NoExactFormAtMovingPoint : Prop := A2 fun p g k _ _ Y d K D θ => ∀ m (f : Fin m → Y.F) (v : Fin m → MvPowerSeries (Fin g) k), (∀ a, d (f a) ∈ LL (K + p • D)) → LinearIndependent k (fun a => d (f a)) →
  (∀ i, ∀ r < p, ∑ a, v a * al θ p i r (d (f a)) = 0) → v = 0
def MovingPointImplications : Prop := (HS → FunctionFieldAuxiliaryStatement → PrescribedPrincipalParts → DualFunctionStatement) ∧ (HS → RiemannRochWithForms → ConnectionPthPower → OperatorOnForms → BoundedOrderStatement) ∧ (HS → FunctionFieldAuxiliaryStatement → RiemannRochWithForms → PrescribedPrincipalParts → OperatorOnForms → LA → DualFunctionStatement → BoundedOrderStatement → NoExactFormAtMovingPoint) ∧ (HS → FunctionFieldAuxiliaryStatement → NonspecialPointsExist → NoExactFormAtMovingPoint → F1)
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
