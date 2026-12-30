import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SecondMoment.InterpolationBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SecondMoment.WeightRowsDerivative
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SecondMoment.FibreRows
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SecondMoment.FixedCharacters
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SecondMoment.GaussNormTrace
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.PolydiscOperator
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.GaussNormBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.TorsionPointRadius
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.Statement

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights.D

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.FreeProPHodgeTateWeights.B Filter Topology Matrix

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem secondMomentBound_of_weights_trace (hA3 : foxMatricesAction p) (hA1 : freeBasisHoms p) (hC1 : crossedHomHasWeights p)
    (hC2 : traceSqSubEqWeightSum p) : secondMomentBound p := by
  classical
  intro H0 F _ _ _ _ _ _ x y ρ hp2 hHyp V H d g hVo hHo hHH0 hK hF
  have hp3 : 3 ≤ p := by
    have := (Fact.out : p.Prime).two_le
    omega
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  obtain ⟨a, U, hMod, hA3a, hA3U⟩ := hA3 H0 F x y ρ hHyp V H d g hVo hHo hHH0 hK hF
  obtain ⟨-, C, hTh⟩ := existsBoundedActionDerivative_holds p hp3 H a U hMod
  have hAct : Continuous fun q : H0 × F => ρ q.1 q.2 := hHyp.2.2.1
  have hcoord := fun l : Fin d => ((hA1 F V d g hVo hF).2.1
    (fun i => if i = l then (1 : ℤ_[p]) else 0)).exists
  choose f hf hfg using hcoord
  refine secondMoment_norm_le_of_interpolation p ρ hF (2 * max C 0) fun n => ?_
  obtain ⟨Th, hIsMat, hnorm, hDer⟩ := hTh n
  set c := sharpRootEpsilonSubOne p (by omega) n
  set T := senMatrixSeries p c Th
  set B : ℝ := (p : ℝ) ^ ((n : ℝ) + max C 0)
  have hB1 : 1 ≤ B := Real.one_le_rpow hp1 (by positivity)
  have hT : ∀ i j, T i j ∈ tateAlgebraEqualRadius ℂ_[p] d (torsionPointRadius p n) ∧
      polyradiusGaussNorm (fun _ => torsionPointRadius p n) (T i j) ≤ B := fun i j => by
    obtain ⟨h1, h2⟩ := senMatrix_mem_tateAlgebra_gaussNorm_le p hp3 n Th hIsMat i j
    refine ⟨h1, h2.trans (hnorm.trans ?_)⟩
    exact Real.rpow_le_rpow_of_exponent_le hp1 (by linarith [le_max_left C 0])
  obtain ⟨hfT, hfG⟩ := gauss_tr p (torsionRadius_pos n) T hB1 hT
  refine ⟨Matrix.trace (T * T - T), hfT, hfG.trans (le_of_eq ?_), fun ψ => ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
    ring_nf
  set z : Fin d → ℂ_[p] := fun k => (ψ.1 (g k) : ℂ_[p]) - 1 with hzdef
  have hzn : ∀ k, (1 + z k) ^ (p ^ n) = 1 := fun k => by
    have := congrArg Units.val (ψ.2.2 (g k))
    simpa [hzdef] using this
  have hz : ∀ k, ‖z k‖ ≤ torsionPointRadius p n := fun k => torsion_norm_le_levelRadius_of_one_add_pow_eq_one p n (z k) (hzn k)
  obtain ⟨ha1, hac⟩ := mod_cong p hMod n
  set Hz := torsionPointFixingSubgroup p H a n ha1 hMod.2.1
  have hHzH : Hz ≤ H := torsionPointFixingSubgroup_le p H a n ha1 hMod.2.1
  have hHzo : IsOpen (Hz : Set (padicInertiaSubgroup p)) := torsionPointFixingSubgroup_open p hHo n ha1 hMod.2.1 hac
  have hHzF : ∀ σ ∈ Hz, isTrivialModPow p a n σ := torsionPointFixingSubgroup_fixes p H a n ha1 hMod.2.1
  have hKz : actionPreservesSubgroup p ρ Hz V := fun σ hσ => hK σ (hHzH hσ)
  have hkeep : ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ Hz → ∀ v : V, ∀ h : ρ σ (v : F) ∈ V,
      (ψ.1 ⟨ρ σ (v : F), h⟩ : ℂ_[p]) = (σ : padicInertiaSubgroup p) • (ψ.1 v : ℂ_[p]) := by
    intro σ hσ v h
    have hcσ : Continuous fun u : F => ρ σ u :=
      hAct.comp (continuous_const.prodMk continuous_id)
    rw [char_action_eq_of_matrixCongrOneModPow p ρ hF n ψ σ (hK σ (hHzH hσ)) hcσ f hf hfg (a σ)
      (fun l i => hA3a σ (hHzH hσ) (f l) (hf l) i) (hHzF _ hσ).2 v h]
    refine (smul_root_eq_of_dvd_cyclotomicChar_sub_one p ?_ (σ : padicInertiaSubgroup p) (hHzF _ hσ).1).symm
    have := congrArg Units.val (ψ.2.2 v)
    simpa using this
  have hIsChar : IsPPowerOrderChar p V ψ.1 := ⟨ψ.2.1, n, ψ.2.2⟩
  have hDz := (senMatrix_at_torsion_point p hp3 H Hz a U n z Th hMod hzn hHzo hHzH hHzF hIsMat hDer).1
  have hrows := vecMul_fibreMatrix_rows ρ V g ψ.1 ψ.2.1 n ψ.2.2 Hz (hHzH.trans hHH0) hKz U
    (fun σ hσ => hA3U σ (hHzH hσ) ψ.1 hIsChar) (fun σ hσ => (hHzF σ hσ).1) hkeep
  have hq : ∀ (e' : ℕ) (ks : Fin e' → ℤ), HasCohomologyWeights p ρ V ψ.1 e' ks →
      Matrix.trace (Matrix.of (senMatrixAt p c z Th) * Matrix.of (senMatrixAt p c z Th) -
        Matrix.of (senMatrixAt p c z Th)) = (weightQuadraticSum ks : ℂ_[p]) := by
    intro e' ks hW
    refine hC2 H0 F x y ρ hHyp V d g hVo hF ψ.1 hIsChar _ (fun φ hφ k H' hH'o hH'H0 htw => ?_)
      ?_ e' ks hW
    · obtain ⟨cc, hcc⟩ := hrows.2 φ k H' hφ htw
      have hH2 : IsOpen ((Hz ⊓ H' : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
        rw [Subgroup.coe_inf]
        exact hHzo.inter hH'o
      obtain ⟨-, b, hb⟩ := vecMul_derivative_of_weight_row p hp3 hHzo hDz _ _ k hH2 cc hrows.1 hcc
      exact ⟨b, hb⟩
    · have hH2 : IsOpen ((Hz ⊓ Hz : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
        rw [Subgroup.coe_inf]
        exact hHzo.inter hHzo
      exact (vecMul_derivative_of_weight_row p hp3 hHzo hDz (fun j => (ψ.1 (g j) : ℂ_[p]) - 1)
        (fun j => (ψ.1 (g j) : ℂ_[p]) - 1) 0 hH2 (fun _ => 0) hrows.1 (fun σ hσ => by
          rw [(hrows.1 σ hσ.1).1]
          funext j
          simp [chiPow_zero, (hrows.1 σ hσ.1).2 j])).1
  have hev : evalCpPowerSeries p z (Matrix.trace (T * T - T)) =
      Matrix.trace (Matrix.of (senMatrixAt p c z Th) * Matrix.of (senMatrixAt p c z Th) -
        Matrix.of (senMatrixAt p c z Th)) := by
    set S := tateAlgebraEqualRadius ℂ_[p] d (torsionPointRadius p n)
    let T' : Matrix (Fin d) (Fin d) S := fun i j => ⟨T i j, (hT i j).1⟩
    let E := tateAlgebraEvalHom p hz
    have h1 : T = S.subtype.mapMatrix T' := by ext i j; rfl
    have h2 : Matrix.of (senMatrixAt p c z Th) = E.mapMatrix T' := by ext i j; rfl
    have h3 : ∀ {R : Type} [CommRing R] (φ : S →+* R) (A : Matrix (Fin d) (Fin d) S),
        (φ.mapMatrix A).trace = φ A.trace := fun φ A => by
      simp [Matrix.trace, map_sum]
    rw [h1, h2, ← map_mul, ← map_sub, ← map_mul, ← map_sub, h3, h3]
    rfl
  obtain ⟨e', ks, hW⟩ := hC1 H0 F x y ρ hHyp V hVo ψ.1 hIsChar
    ⟨Hz, hHzo, hHzH.trans hHH0, hKz, hkeep⟩
  have hex : ∃ d : ℕ, ∃ ks : Fin d → ℤ, HasCohomologyWeights p ρ V ψ.1 d ks := ⟨e', ks, hW⟩
  rw [hev]
  unfold cohomologyWeightQuadratic
  rw [dif_pos hex]
  exact hq _ _ hex.choose_spec.choose_spec

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights.D
