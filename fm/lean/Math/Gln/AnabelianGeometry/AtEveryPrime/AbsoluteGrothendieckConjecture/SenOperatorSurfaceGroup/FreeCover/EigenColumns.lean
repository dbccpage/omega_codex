import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.FreeCover.EigenColumns
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.FreeCover.InterpolationStatements

namespace AbsoluteGrothendieck.SenOperatorClosedSurface.FreeCoverTraces
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface Polynomial Matrix

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def ColEig_Cut_atEveryPrime : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (hG : SurfaceGroupGaloisHypothesesAtEveryPrime p H0 F ρ)
    (Ph : Type) [Group Ph] [TopologicalSpace Ph] [IsTopologicalGroup Ph] [CompactSpace Ph]
    [T2Space Ph] [TotallyDisconnectedSpace Ph] (g : ℕ) (gen : Fin g × Fin 2 → Ph)
    (pr : Ph →* F) (ρt : H0 →* MulAut Ph) (e : Multiplicative ℤ_[p] →* Ph) (V : Subgroup F)
    (d : ℕ) (gt : Fin d → V.comap pr) (H : Subgroup (padicInertiaSubgroup p)) a U (n : ℕ) Th,
    FreeCoverSenDerivativeDataAtEveryPrime p ρ hG.1 Ph g gen pr ρt e V d gt H a U n Th →
    ∀ ψ : V →* ℂ_[p]ˣ, IsLocallyConstant ψ → (∀ v, ψ v ^ (p ^ n) = 1) →
      ∃ (m : ℕ) (y : Fin m → Fin d → ℂ_[p]) (Hy : Subgroup (padicInertiaSubgroup p)),
        IsOpen (Hy : Set (padicInertiaSubgroup p)) ∧
        (∀ t, ∀ σ ∈ Hy, Matrix.of (fibreMatrix p U
            (fun k => (ψ (comapProjection pr V (gt k)) : ℂ_[p]) - 1) σ) *ᵥ y t = cyclotomicCharCp p σ • y t ∧
          ∀ j, σ • y t j = y t j) ∧
        ∀ φ ∈ crossedHomSubmodule p (V.comap pr) (ψ.comp (comapProjection pr V)),
          ((∀ r : V.comap pr, (r : Ph) ∈ AbsoluteGrothendieck.DepthThreeHigherOrderDivision.surfaceRelatorClosure gen → φ r = 0) ↔
            ∀ t, (fun j => φ (gt j)) ⬝ᵥ y t = 0)

theorem col_of_eig_atEveryPrime (hE : ColEig_Cut_atEveryPrime p) : Col_Cut_atEveryPrime p := by
  intro H0 F _ _ _ _ _ _ ρ hG Ph _ _ _ _ _ _ g gen pr ρt e V d gt H a U n Th hU ψ hψ hψn
  obtain ⟨m, y, Hy, hHyo, hy, hann⟩ :=
    hE H0 F ρ hG Ph g gen pr ρt e V d gt H a U n Th hU ψ hψ hψn
  refine ⟨m, y, fun t => ?_, hann⟩
  have hp3 : 2 ≤ p := by
    have := (Fact.out : p.Prime).two_le
    have := hG.1
    omega
  obtain ⟨-, -, -, hHo, -, -, hMod, -, -, hIsMat, hDer⟩ := hU
  set z : Fin d → ℂ_[p] := fun k => (ψ (comapProjection pr V (gt k)) : ℂ_[p]) - 1 with hzdef
  have hzn : ∀ k, (1 + z k) ^ (p ^ n) = 1 := fun k => by
    have := congrArg Units.val (hψn (comapProjection pr V (gt k)))
    simpa [hzdef] using this
  obtain ⟨ha1, hac⟩ := mod_cong p hMod n
  set Hz := torsionPointFixingSubgroup p H a n ha1 hMod.2.1
  have hHzH : Hz ≤ H := torsionPointFixingSubgroup_le p H a n ha1 hMod.2.1
  have hHzo : IsOpen (Hz : Set (padicInertiaSubgroup p)) := torsionPointFixingSubgroup_open p hHo n ha1 hMod.2.1 hac
  have hHzF : ∀ σ ∈ Hz, isTrivialModPow p a n σ := torsionPointFixingSubgroup_fixes p H a n ha1 hMod.2.1
  have hH2o : IsOpen ((Hz ⊓ Hy : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
    rw [Subgroup.coe_inf]
    exact hHzo.inter hHyo
  have hDz := (senMatrix_at_torsion_point_atEveryPrime p hp3 H (Hz ⊓ Hy) a U n z Th hMod hzn hH2o (inf_le_left.trans hHzH)
    (fun σ hσ => hHzF σ hσ.1) hIsMat hDer).1
  exact derivative_mulVec_eq_self_of_cyclotomic_eigenvector p hH2o hDz (y t) fun σ hσ => hy t σ hσ.2

end

end AbsoluteGrothendieck.SenOperatorClosedSurface.FreeCoverTraces
