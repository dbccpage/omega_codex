import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.AdmissibleFunctions
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.Main

noncomputable section
namespace ProPGrothendieck.IR.J2
open Filter Topology Matrix Multiplicative Module AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.SecondMomentDistributions (Dist NN EigenclassElements)
open AbsoluteGrothendieck.ScaledProcyclicMoments (IsChr HasCosetGrowthOrder HasIntegralCharacterTransform)
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open ProPGrothendieck.SurfaceGroupOuterActions (cH)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
structure InertiaTripod (p : ℕ) [Fact p.Prime] where
  H : Subgroup (padicInertiaSubgroup p)
  T : Type
  [t1 : Group T] [t2 : TopologicalSpace T] [t3 : Pf T]
  S : CuspidalExtension.ProPSurfaceGroup p 0 3 T
  τ : H →* MulAut T
  η : H →* ℤ_[p]ˣ
  odd : p ≠ 2
  op : IsOpen (H : Set (padicInertiaSubgroup p))
  ct : (Continuous fun z : H × T => τ z.1 z.2) ∧ Continuous η
  ex : ∀ e i, IsConj (S.c i (ofAdd (η e : ℤ_[p]))) (τ e (S.c i (ofAdd 1)))
attribute [instance] InertiaTripod.t1 InertiaTripod.t2 InertiaTripod.t3
section
variable {p : ℕ} [Fact p.Prime] (Y : InertiaTripod p) (δ : (Y.H → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p])
abbrev InertiaTripod.x (i : Fin 3) : Y.T := Y.S.c i (ofAdd 1)
abbrev InertiaTripod.e (e : Y.H) : ℂ_[p] := algebraMap ℚ_[p] _ (Y.η e : ℤ_[p])
variable {Y}
def IsSenTangentVector : Prop := (∀ f, f =ᶠ[𝓝 1] 0 → δ f = 0) ∧ (∀ f ∈ MatrixCoefficientGerms p Y.H, ∀ h ∈ MatrixCoefficientGerms p Y.H, δ (f * h) = δ f * h 1 + f 1 * δ h) ∧
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ρ : Y.H →* Matrix ι ι ℚ_[p]), Continuous ρ → SurfaceGroupOuterActions.IsSenOperator ρ (mz δ ρ)
def TripodInducedOperator : End ℂ_[p] (Y.T → ℂ_[p]) := LinearMap.pi fun y => δ ∘ₗ LinearMap.funLeft _ _ (Y.τ ·⁻¹ y)
def Zn (N : OpenNormalSubgroup Y.T) (F : Y.T → ℂ_[p]) : Prop := Continuous F ∧ F 1 = 0 ∧ ∀ n ∈ N, ∀ y, F (n * y) = F n + F y
def SubgroupCharacterCocycles (V : Subgroup Y.T) (ψ : Y.T → ℂ_[p]) : Submodule ℂ_[p] (Y.T → ℂ_[p]) := .span _ {F | Continuous F ∧ F 1 = 0 ∧ ∀ v ∈ V, ∀ y, F (v * y) = F v + ψ v * F y}
def HasIntegralEigenvalues : Prop := ∀ N F (z : ℂ_[p]), Zn N F → F ≠ 0 → TripodInducedOperator δ F = z • F → ∃ k : ℤ, z = k
def IsMomentDistribution₂ (j : ℕ) (Q : Dist p Y.T) : Prop := (∀ g, AbsoluteGrothendieck.SecondMomentDistributions.Inv p Q fun x => g * x * g⁻¹) ∧ (∀ (V : Subgroup Y.T) ψ, IsOpen (V : Set Y.T) → IsChr p V ψ → ∃ A : End ℂ_[p] (SubgroupCharacterCocycles V ψ), Module.Finite ℂ_[p] (SubgroupCharacterCocycles V ψ) ∧ (∀ F, (A F).1 = TripodInducedOperator δ F) ∧
  V.index * Q ψ = LinearMap.trace _ _ (A ^ j)) ∧ ∀ (N : OpenNormalSubgroup Y.T) (V : OpenSubgroup Y.T) (b : ℝ) f, 0 ≤ b → (∀ F, Zn N F → (∀ y, ‖F y‖ ≤ 1) → ∀ y, ‖TripodInducedOperator δ F y‖ ≤ b) →
    (∀ y, ‖f y‖ ≤ 1 ∧ (∀ n ∈ N, f (n * y) = f y) ∧ ∀ v ∈ V, f (v * y * v⁻¹) = f y) → ‖V.toSubgroup.index * Q f‖ ≤ b ^ j
def SpansTwistedCohomology (ψ : Y.T →* ℂ_[p]) (F : Y.T → ℂ_[p]) : Prop := IsLocallyConstant ψ ∧ ψ ≠ 1 ∧ F ∈ ContinuousTwistedCocycles ψ ∧ F ∉ TwistedCoboundaries ψ
end
def ForallTripodSenTangentVector (R : ∀ (p : ℕ) [Fact p.Prime] (Y : InertiaTripod p), ((Y.H → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] Y δ, IsSenTangentVector δ → R p Y δ
def SenTangentVectorExists : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : InertiaTripod p), ∃ δ, IsSenTangentVector (Y := Y) δ ∧ ((∃ e, ¬ IsOfFinOrder (Y.η e)) → δ Y.e ≠ 0)
def TripodTreeStatement : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : InertiaTripod p) (N : OpenNormalSubgroup Y.T) (f : Fin 2 → Y.T → ℂ_[p]), (∀ i, ∀ n ∈ N, ∀ y, f i (n * y) = f i y) →
  (∃! F, Zn N F ∧ ∀ i y, F (y * Y.x i.castSucc) = F y + f i y) ∧ ∀ F, Zn N F → (∀ i y, F (y * Y.x i.castSucc) = F y + f i y) → ∀ A : AddSubgroup ℂ_[p], IsClosed (A : Set ℂ_[p]) → (∀ i y, f i y ∈ A) → ∀ y, F y ∈ A
def DK : Prop := ForallTripodSenTangentVector fun p _ Y δ => ∀ N F, Zn N F → (∀ y, (fun e => F (Y.τ e⁻¹ y)) ∈ MatrixCoefficientGerms p Y.H) ∧ Zn N (TripodInducedOperator δ F) ∧ (∀ q y, TripodInducedOperator δ (fun x => F (q * x) - F q) y = TripodInducedOperator δ F (q * y) - TripodInducedOperator δ F q) ∧
  ∀ e : Y.H, TripodInducedOperator δ (fun y => e.1 • F (Y.τ e⁻¹ y)) = fun y => e.1 • TripodInducedOperator δ F (Y.τ e⁻¹ y)
def IZ : Prop := ForallTripodSenTangentVector fun _ _ Y δ => (∀ h, IsCharacterModIntegers h → ∃ ζ, IsSenSemisimplePartFunctional h ζ ∧ IsIdentityOnLayerHomology Y.τ ζ) → HasIntegralEigenvalues δ
def TripodOperatorBound : Prop := ForallTripodSenTangentVector fun p _ Y δ => ∃ a : ℕ, ∀ V : OpenSubgroup Y.T, ∃ c : ℕ, ∀ n, ∃ N : OpenNormalSubgroup Y.T, (N : Set Y.T) ⊆ NN p n V.toSubgroup ∧ ∀ F, Zn N F → (∀ y, ‖F y‖ ≤ 1) → ∀ y, ‖TripodInducedOperator δ F y‖ ≤ p ^ (a * n + c)
def MomentDistributionExists₂ : Prop := ForallTripodSenTangentVector fun _ _ _ δ => ∀ j, ∃ Q, IsMomentDistribution₂ δ j Q
def MomentIntegralInertiaEquivariant : Prop := ForallTripodSenTangentVector fun p _ Y δ => ∀ j Q (V : Subgroup Y.T) ψ, HasIntegralEigenvalues δ → IsMomentDistribution₂ δ j Q → IsOpen (V : Set Y.T) → IsChr p V ψ → (∃ k : ℤ, V.index * Q ψ = k) ∧
  ∀ (e : Y.H) ψ', (∀ y, Y.τ e y ∈ V ↔ y ∈ V) → (∀ y, ψ' y = e.1 • ψ (Y.τ e⁻¹ y)) → Q ψ' = Q ψ
def MomentDistributionSupport : Prop := ForallTripodSenTangentVector fun p _ Y δ => ∀ j Q, HasIntegralEigenvalues δ → IsMomentDistribution₂ δ j Q → ∀ᶠ e in 𝓝 1, ∀ f : LocallyConstant Y.T ℂ_[p], (∀ d ∈ EigenclassElements p (Y.τ e), f d = 0) → Q f = 0
def TripodCohomologyDuality : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : InertiaTripod p) (ψ ψ' : Y.T →* ℂ_[p]), IsLocallyConstant ψ → ψ ≠ 1 → ψ * ψ' = 1 → (∃ F, SpansTwistedCohomology ψ F) ∧ ∀ F, SpansTwistedCohomology ψ F → (∀ F' ∈ ContinuousTwistedCocycles ψ, ∃! a : ℂ_[p], F' - a • F ∈ TwistedCoboundaries ψ) ∧ (∃ y, ψ y = 1 ∧ F y ≠ 0) ∧
  ∀ e (a : ℂ_[p]), (∀ y, ψ (Y.τ e y) = ψ y) → F ∘ Y.τ e - a • F ∈ TwistedCoboundaries ψ → ((∃ i, ψ (Y.x i) = 1) → ∃ q, a = ψ q * Y.e e) ∧
    ∀ F' (a' : ℂ_[p]), (∀ i, ψ (Y.x i) ≠ 1) → SpansTwistedCohomology ψ' F' → F' ∘ Y.τ e - a' • F' ∈ TwistedCoboundaries ψ' → a * a' = Y.e e
def StableLinesOverCusps : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : InertiaTripod p) e, ¬ IsOfFinOrder (Y.η e) → ∀ d ∈ EigenclassElements p (Y.τ e), ∃ i s, ∀ l : Y.T →* Multiplicative ℤ_[p], Continuous l → l d = l (Y.S.c i s)
def TripodThreeFunctions : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : InertiaTripod p) (Q : Dist p Y.T), (∀ f : LocallyConstant Y.T ℂ_[p], (∀ d i s, (∀ l : Y.T →* Multiplicative ℤ_[p], Continuous l → l d = l (Y.S.c i s)) → f d = 0) → Q f = 0) →
  ∃ φ : Fin 3 → ℂ_[p] → ℂ_[p], (∀ i, φ i 1 = 0) ∧ ∀ ψ, IsChr p ⊤ ψ → Q ψ = Q 1 + ∑ i, φ i (ψ (Y.x i))
def TripodFinalStatement : Prop := ∀ (A C : Type) [AddCommGroup A] [Field C] [CharZero C] (w : A → A → C) (j : C) (φ : ℕ → Fin 3 → A → C) (u : A →+ A), j ≠ 0 → (∀ a : A, IsOfFinAddOrder a) → (∀ k i, φ k i 0 = 0) →
  (∀ a b, a ≠ 0 ∨ b ≠ 0 → (∀ k ∈ ({1, 2} : Set ℕ), w a b ^ k = 2 * j ^ k + φ k 0 a + φ k 1 b + φ k 2 (-a - b)) ∧ (a = 0 ∨ b = 0 ∨ a + b = 0 → w a b = j) ∧ (a ≠ 0 → b ≠ 0 → a + b ≠ 0 → w a b + w (-a) (-b) = j) ∧ w (u a) (u b) = w a b) →
  Function.Injective u → ∀ a, u a = a
def MomentsOnCharacters : Prop := ForallTripodSenTangentVector fun p _ Y δ => ∃ w : (Y.T → ℂ_[p]) → ℂ_[p], (∀ j Q, IsMomentDistribution₂ δ j Q → Q 1 = 2 * (-δ Y.e) ^ j ∧ ∀ ψ, IsChr p ⊤ ψ → ψ ≠ 1 → j ≠ 0 → Q ψ = w ψ ^ j) ∧
  ∀ ψ ψ' : Y.T →* ℂ_[p], IsLocallyConstant ψ → ψ ≠ 1 → ψ * ψ' = 1 → ((∃ i, ψ (Y.x i) = 1) → w ψ = -δ Y.e) ∧ ((∀ i, ψ (Y.x i) ≠ 1) → w ψ + w ψ' = -δ Y.e)
def OfH : Prop := (K1 → NaturalFamilyIsFunctional → SenTangentVectorExists) ∧ (K1 → TripodTreeStatement → DK) ∧ (K1 → K2 → TripodTreeStatement → IZ) ∧ (TripodTreeStatement → TripodOperatorBound) ∧ (TripodTreeStatement → DK → MomentDistributionExists₂) ∧ (DK → MomentIntegralInertiaEquivariant) ∧ (TripodOperatorBound → MomentIntegralInertiaEquivariant → MomentDistributionSupport) ∧ (TripodTreeStatement → TripodCohomologyDuality) ∧ (NoInvariantMeasure → TripodTreeStatement → TripodCohomologyDuality → StableLinesOverCusps) ∧ (K1 → TripodTreeStatement → DK → TripodCohomologyDuality → MomentsOnCharacters) ∧
  (TripodTreeStatement → SenTangentVectorExists → IZ → MomentDistributionExists₂ → MomentIntegralInertiaEquivariant → MomentDistributionSupport → StableLinesOverCusps → TripodThreeFunctions → TripodFinalStatement → MomentsOnCharacters → TripodInertiaStatement)
end ProPGrothendieck.IR.J2
