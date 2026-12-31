import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.FreeCover.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.SenMatrix.Main

namespace AbsoluteGrothendieck.SenOperatorClosedSurface.FreeCoverTraces

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorFreeProP.SenMatrix AbsoluteGrothendieck.SenOperatorClosedSurface Polynomial Matrix

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def comapProjection {Ph F : Type} [Group Ph] [Group F] (pr : Ph →* F) (V : Subgroup F) : V.comap pr →* V :=
  (pr.comp (V.comap pr).subtype).codRestrict V (fun x => x.2)

def CrossedHomRelationDescent : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    (Ph : Type) [Group Ph] [TopologicalSpace Ph] [IsTopologicalGroup Ph] [CompactSpace Ph]
    [T2Space Ph] (pr : Ph →* F) (R : Subgroup Ph), Continuous pr → Function.Surjective pr →
    (∀ v : Ph, pr v = 1 ↔ v ∈ R) → ∀ V : Subgroup F, IsOpen (V : Set F) →
    ∀ ψ : V →* ℂ_[p]ˣ, IsPPowerOrderChar p V ψ →
      (∀ φ ∈ crossedHomSubmodule p V ψ, φ ∘ comapProjection pr V ∈ crossedHomSubmodule p (V.comap pr) (ψ.comp (comapProjection pr V))) ∧
      ∀ φ' ∈ crossedHomSubmodule p (V.comap pr) (ψ.comp (comapProjection pr V)),
        (∀ r : V.comap pr, (r : Ph) ∈ R → φ' r = 0) → ∃ φ ∈ crossedHomSubmodule p V ψ, φ' = φ ∘ comapProjection pr V

def UpData {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
    (ρ : H0 →* MulAut F) (hp2 : p ≠ 2) (Ph : Type) [Group Ph] [TopologicalSpace Ph]
    [IsTopologicalGroup Ph] (g : ℕ) (gen : Fin g × Fin 2 → Ph) (pr : Ph →* F)
    (ρt : H0 →* MulAut Ph) (e : Multiplicative ℤ_[p] →* Ph) (V : Subgroup F) (d : ℕ)
    (gt : Fin d → V.comap pr) (H : Subgroup (padicInertiaSubgroup p)) (a : padicInertiaSubgroup p → Matrix (Fin d) (Fin d) ℤ_[p])
    (U : padicInertiaSubgroup p → Matrix (Fin d) (Fin d) (AbsoluteGrothendieck.MultivariableSenOperator.Stmt.padicIntMvPowerSeries p d)) (n : ℕ)
    (Th : Fin d × (Fin d →₀ ℕ) → Fin d × (Fin d →₀ ℕ) → ℂ_[p]) : Prop :=
  IsSpecialLift p ρ Ph g gen pr ρt e ∧ IsOpen (V : Set F) ∧ IsFreeProPBasis p (V.comap pr) d gt ∧
    IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧
    ∃ hK : actionPreservesSubgroup p ρt H (V.comap pr), isSemilinearModuleData p H a U ∧
      (∀ σ : H0, ∀ hσ : (σ : padicInertiaSubgroup p) ∈ H, ∀ f : V.comap pr → ℤ_[p], IsContinuousPadicAddHom p f → ∀ i,
        f ⟨ρt σ (gt i : Ph), (hK σ hσ (gt i : Ph)).2 (gt i).2⟩ = ∑ j, a σ i j * f (gt j)) ∧
      (∀ σ : H0, ∀ hσ : (σ : padicInertiaSubgroup p) ∈ H, ∀ ψ : V.comap pr →* ℂ_[p]ˣ,
        IsPPowerOrderChar p (V.comap pr) ψ → ∀ φ ∈ crossedHomSubmodule p (V.comap pr) ψ, ∀ j,
          φ ⟨ρt σ (gt j : Ph), (hK σ hσ (gt j : Ph)).2 (gt j).2⟩ =
            ∑ i, φ (gt i) * evalPadicIntSeries p (fun k => (ψ (gt k) : ℂ_[p]) - 1) (U σ i j)) ∧
      isNullColMatrix Th ∧ isSenDerivMatrix p H (rescaledActionMatrix p hp2 a U n) Th

def Col_Cut : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (hG : GalHypS p H0 F ρ)
    (Ph : Type) [Group Ph] [TopologicalSpace Ph] [IsTopologicalGroup Ph] [CompactSpace Ph]
    [T2Space Ph] [TotallyDisconnectedSpace Ph] (g : ℕ) (gen : Fin g × Fin 2 → Ph)
    (pr : Ph →* F) (ρt : H0 →* MulAut Ph) (e : Multiplicative ℤ_[p] →* Ph) (V : Subgroup F)
    (d : ℕ) (gt : Fin d → V.comap pr) (H : Subgroup (padicInertiaSubgroup p)) a U (n : ℕ) Th,
    UpData p ρ hG.1 Ph g gen pr ρt e V d gt H a U n Th →
    ∀ ψ : V →* ℂ_[p]ˣ, IsLocallyConstant ψ → (∀ v, ψ v ^ (p ^ n) = 1) →
      ∃ (m : ℕ) (y : Fin m → Fin d → ℂ_[p]),
        (∀ t, Matrix.of (senMatrixAt p (sharpRootEpsilonSubOne p hG.1 n)
            (fun k => (ψ (comapProjection pr V (gt k)) : ℂ_[p]) - 1) Th) *ᵥ y t = y t) ∧
        ∀ φ ∈ crossedHomSubmodule p (V.comap pr) (ψ.comp (comapProjection pr V)),
          ((∀ r : V.comap pr, (r : Ph) ∈ AbsoluteGrothendieck.DepthThreeHigherOrderDivision.surfaceRelatorClosure gen → φ r = 0) ↔
            ∀ t, (fun j => φ (gt j)) ⬝ᵥ y t = 0)

def SeriesValueWeightSum : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (hG : GalHypS p H0 F ρ)
    (Ph : Type) [Group Ph] [TopologicalSpace Ph] [IsTopologicalGroup Ph] [CompactSpace Ph]
    [T2Space Ph] [TotallyDisconnectedSpace Ph] (g : ℕ) (gen : Fin g × Fin 2 → Ph)
    (pr : Ph →* F) (ρt : H0 →* MulAut Ph) (e : Multiplicative ℤ_[p] →* Ph) (V : Subgroup F)
    (d : ℕ) (gt : Fin d → V.comap pr) (H : Subgroup (padicInertiaSubgroup p)) a U (n : ℕ) Th,
    UpData p ρ hG.1 Ph g gen pr ρt e V d gt H a U n Th →
    ∀ ψ : V →* ℂ_[p]ˣ, IsLocallyConstant ψ → (∀ v, ψ v ^ (p ^ n) = 1) →
      ∃ (m : ℕ) (ks : Fin m → ℤ), HasCohomologyWeights p ρ V ψ m ks ∧
        ∀ f : ℂ_[p][X], f.eval 0 = 0 → f.eval 1 = 0 →
          Matrix.trace (aeval (Matrix.of (senMatrixAt p (sharpRootEpsilonSubOne p hG.1 n)
            (fun k => (ψ (comapProjection pr V (gt k)) : ℂ_[p]) - 1) Th)) f) =
            ∑ i, f.eval ((ks i : ℤ) : ℂ_[p])

end

end AbsoluteGrothendieck.SenOperatorClosedSurface.FreeCoverTraces
