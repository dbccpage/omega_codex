import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeightMultiplicities.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.FreeCover.InterpolationStatements
namespace AbsoluteGrothendieck.SenWeightsSurfaceGroups
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.SenOperatorClosedSurface.FreeCoverTraces AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.InertiaProjectiveLifting AbsoluteGrothendieck.ProPTreeDecomposition Polynomial Matrix
noncomputable section
variable (p : ℕ) [Fact p.Prime]

open scoped Classical in
def HasWeightsIn₂ {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] (ρ : H0 →* MulAut F)
    (V : Subgroup F) (S : Finset ℤ) : Prop :=
  ∀ ψ : V →* ℂ_[p]ˣ, IsPPowerOrderChar p V ψ → ∀ (m : ℕ) (ks : Fin m → ℤ), HasCohomologyWeights p ρ V ψ m ks →
    (∀ i, ks i ∈ S) ∧ (Finset.univ.filter fun i => ks i = 0).card ≤ if ψ = 1 then 1 else 0

def fS (S : Finset ℤ) : ℤ[X] := (X - 1) * ∏ w ∈ S.erase 0, (X - C w)

def UniformMultiplicitiesBoundWeights : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F), GalHypS p H0 F ρ →
    ∀ (s : ℤ → ℕ) (S : Finset ℤ), Unif p ρ s → s 0 = 0 → (∀ k, s k ≠ 0 → k ∈ S) → 0 ∈ S → 1 ∈ S →
    ∀ V : Subgroup F, IsOpen (V : Set F) → HasWeightsIn₂ p ρ V S

def HypothesesPassToLargeGenus : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)), GalHypS p H0 F ρ → SurfSys p ⊤ g a b → ActsOnFormByCyclotomicChar p ρ a b →
    ∀ B : ℕ, ∃ (V : Subgroup F) (H1 : Subgroup (padicInertiaSubgroup p)) (ρ1 : H1 →* MulAut V) (g' : ℕ)
      (a' b' : Fin g' → (⊤ : Subgroup V)), IsOpen (V : Set F) ∧ B ≤ g' ∧ GalHypS p H1 V ρ1 ∧
      SurfSys p ⊤ g' a' b' ∧ ActsOnFormByCyclotomicChar p ρ1 a' b' ∧ ∀ S, HasWeightsIn₂ p ρ V S → HasWeightsIn₂ p ρ1 ⊤ S

def RankAtMostOneAtCharacter : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (hG : GalHypS p H0 F ρ)
    (Ph : Type) [Group Ph] [TopologicalSpace Ph] [IsTopologicalGroup Ph] [CompactSpace Ph]
    [T2Space Ph] [TotallyDisconnectedSpace Ph] (g : ℕ) (gen : Fin g × Fin 2 → Ph)
    (pr : Ph →* F) (ρt : H0 →* MulAut Ph) (e : Multiplicative ℤ_[p] →* Ph) (V : Subgroup F)
    (d : ℕ) (gt : Fin d → V.comap pr) (H : Subgroup (padicInertiaSubgroup p)) a U (n : ℕ) Th,
    UpData p ρ hG.1 Ph g gen pr ρt e V d gt H a U n Th → ∀ S : Finset ℤ, HasWeightsIn₂ p ρ V S →
    ∀ ψ : V →* ℂ_[p]ˣ, IsLocallyConstant ψ → (∀ v, ψ v ^ (p ^ n) = 1) →
      (fun k => (ψ (comapProjection pr V (gt k)) : ℂ_[p]) - 1) ᵥ* Matrix.of (senMatrixAt p (sharpRootEpsilonSubOne p hG.1 n)
          (fun k => (ψ (comapProjection pr V (gt k)) : ℂ_[p]) - 1) Th) = 0 ∧
      (aeval (Matrix.of (senMatrixAt p (sharpRootEpsilonSubOne p hG.1 n)
          (fun k => (ψ (comapProjection pr V (gt k)) : ℂ_[p]) - 1) Th)) (fS S)).rank ≤ 1

def OrderOneMatrixRankBound : Prop := ∀ (d σ : ℕ) (f : ℤ[X]) (C : ℝ)
    (T : ℕ → Matrix (Fin d) (Fin d) (MvPowerSeries (Fin d) ℂ_[p])), σ < d → f.eval 0 ≠ 0 →
    (∀ n i j, T n i j ∈ tateAlgebraEqualRadius ℂ_[p] d (torsionPointRadius p n) ∧
      polyradiusGaussNorm (fun _ => torsionPointRadius p n) (T n i j) ≤ (p : ℝ) ^ ((n : ℝ) + C)) →
    (∀ (n : ℕ) (ζ : Fin d → ℂ_[p]), (∀ k, ζ k ^ (p ^ n) = 1) →
      (fun k => ζ k - 1) ᵥ* (T n).map (evalCpPowerSeries p fun k => ζ k - 1) = 0 ∧
      (aeval ((T n).map (evalCpPowerSeries p fun k => ζ k - 1)) f).rank ≤ σ) →
    d ≤ (f.natDegree + 1) * σ

def GenusBoundedByWeights : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)), GalHypS p H0 F ρ → SurfSys p ⊤ g a b → ActsOnFormByCyclotomicChar p ρ a b →
    ∀ S : Finset ℤ, HasWeightsIn₂ p ρ ⊤ S → 2 * g ≤ S.card + 2

def WeightsOnInvariantPart : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F),
    openSubgroupHomologyHodgeTate p H0 F ρ → ∀ V M : Subgroup F, IsOpen (V : Set F) → IsOpen (M : Set F) → M.Normal → M ≤ V →
    FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p M) → ∀ ThV Th, ThSpec p ρ V ThV → ThSpec p ρ M Th → ∀ k : ℤ,
      Module.finrank ℂ_[p] (Module.End.eigenspace Th (k : ℂ_[p]) ⊓ Iso p M V 1 :
        Submodule ℂ_[p] (ContinuousPadicComplexHoms p M)) = mult p V ThV k

def NormOrNormalizerProperty : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), ProP p F →
    MarkSys p α β x → ∀ c t : F, MaxCyc c → Cyc (t * c * t⁻¹) ≤ Cyc c → t ∈ Cyc c

def Nbr {F : Type} [Group F] {k r : ℕ} (D : Fin r → Subgroup F) (o t : Fin k → Fin r) (a a' : Fin k → F)
    (q q' : Fin r × F) : Prop :=
  (q.1 = q'.1 ∧ q.2⁻¹ * q'.2 ∈ D q.1) ∨ ∃ s g, q = (o s, g * a s) ∧ q' = (t s, g * a' s)

def Reach_Cut : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (n k r : ℕ) (x : Fin n → F) (z : Fin k → F) (D : Fin r → Subgroup F)
    (o t : Fin k → Fin r) (a a' : Fin k → F) gv nv α β y, ProP p F → GraphOf p x z D o t a a' gv nv α β y →
    ∀ (V K : Subgroup F) (q0 : Fin r × F), IsOpen (V : Set F) → IsClosed (K : Set F) →
      (∀ τ ∈ V, Relation.EqvGen (Nbr D o t a a') q0 (q0.1, τ * q0.2) → τ ∈ K) → V ≤ K
end
end AbsoluteGrothendieck.SenWeightsSurfaceGroups
