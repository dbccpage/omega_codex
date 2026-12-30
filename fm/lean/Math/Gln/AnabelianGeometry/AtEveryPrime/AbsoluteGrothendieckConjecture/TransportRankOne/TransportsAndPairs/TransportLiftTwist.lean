import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.TransportsAndPairs.TransportLiftTwist
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZero.Statements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.TransportsAndPairs.OpenSubgroupCentralizer

namespace AbsoluteGrothendieck.TransportRankOne.Pair
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem symmetry_twist_eq_of_step_atEveryPrime {X : CtxAtEveryPrime p} {M M' M1 M1' : ModAtEveryPrime X} {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} {z1 : PtAtEveryPrime M1} {z1' : PtAtEveryPrime M1'}
    (hEx : GenusZeroDataExistAtEveryPrime p) (s : StepAtEveryPrime z z') (t : TrAtEveryPrime z z1) (y' : SymAtEveryPrime M' M1') (hσ : y'.σ = t.y.σ)
    (hφ : ∀ v ∈ M'.V, y'.φ v = t.y.φ v) (act' : OpenInertiaAction p M'.h) (hP' : SenSplittingMarkedGroup.Pair p X.ρ M'.V act' M'.ab)
    (H H' : Subgroup (padicInertiaSubgroup p))
    (hH : ∀ τ : X.H0, (τ : padicInertiaSubgroup p) ∈ H → t.y.u τ ∈ M.V ∧ ∃ τ1 : X.H0,
      ((τ1 : padicInertiaSubgroup p) : padicAbsGaloisGroup p) = t.y.σ * ((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) * t.y.σ⁻¹ ∧
      ∀ v ∈ M.V, X.ρ τ1 (t.y.φ v) = t.y.φ (t.y.u τ * X.ρ τ v * (t.y.u τ)⁻¹))
    (hH' : ∀ τ : X.H0, (τ : padicInertiaSubgroup p) ∈ H' → y'.u τ ∈ M'.V ∧ ∃ τ1 : X.H0,
      ((τ1 : padicInertiaSubgroup p) : padicAbsGaloisGroup p) = y'.σ * ((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) * y'.σ⁻¹ ∧
      ∀ v ∈ M'.V, X.ρ τ1 (y'.φ v) = y'.φ (y'.u τ * X.ρ τ v * (y'.u τ)⁻¹))
    (τ : X.H0) (hτ : (τ : padicInertiaSubgroup p) ∈ H) (hτ' : (τ : padicInertiaSubgroup p) ∈ H') (hτG : (τ : padicInertiaSubgroup p) ∈ act'.G) :
    M.ab (y'.u τ) = M.ab (t.y.u τ) := by
  obtain ⟨-, -, act, c, up, U, hP, hFx, -⟩ := M.ex
  have hR : 2 ≤ M.R := ((hEx.2.2.2 X).2.2 M).1
  obtain ⟨hu, τ1, hτ1, hr⟩ := hH τ hτ
  obtain ⟨hu', τ1', hτ1', hr'⟩ := hH' τ hτ'
  have hk : τ1' = τ1 := Subtype.ext (Subtype.ext (by rw [hτ1, hτ1', hσ]))
  have hsub : ∀ w ∈ M'.V, w ∈ M.V := fun w hw => ((s.hV w).1 hw).1
  have hK' : ∀ v : X.F, X.ρ τ v ∈ M'.V ↔ v ∈ M'.V := hP'.2.1 τ hτG
  set u := t.y.u τ
  set u' := y'.u τ
  have hcomm : ∀ w ∈ M'.V, u⁻¹ * u' * w = w * (u⁻¹ * u') := by
    intro w hw
    set v := (X.ρ τ)⁻¹ w with hv
    have hρv : X.ρ τ v = w := by simp [hv]
    have hvV : v ∈ M'.V := (hK' v).1 (by rw [hρv]; exact hw)
    have hm' : u' * X.ρ τ v * u'⁻¹ ∈ M'.V :=
      M'.V.mul_mem (M'.V.mul_mem hu' ((hK' v).2 hvV)) (M'.V.inv_mem hu')
    have e1 := hr v (hsub v hvV)
    rw [← hφ v hvV, ← hk, hr' v hvV, hφ _ hm'] at e1
    have hm : u * X.ρ τ v * u⁻¹ ∈ M.V := by
      have : X.ρ τ v ∈ M.V := hsub _ ((hK' v).2 hvV)
      exact M.V.mul_mem (M.V.mul_mem hu this) (M.V.inv_mem hu)
    have e2 := t.y.bij.injOn (hsub _ hm') hm e1
    rw [hρv] at e2
    calc u⁻¹ * u' * w = u⁻¹ * (u' * w * u'⁻¹) * u' := by group
      _ = u⁻¹ * (u * w * u⁻¹) * u' := by rw [e2]
      _ = w * (u⁻¹ * u') := by group
  have hκ : u⁻¹ * u' ∈ M.V := M.V.mul_mem (M.V.inv_mem hu) (hsub _ hu')
  have h0 := ab_eq_zero_of_commute_open_subgroup_atEveryPrime M M' s.k s.hV act hP U hFx hR hκ hcomm
  rw [markedPair_ab_mul_atEveryPrime p M act hP (M.V.inv_mem hu) (hsub _ hu'), markedPair_ab_inv_atEveryPrime p M act hP hu] at h0
  linear_combination h0

end

end AbsoluteGrothendieck.TransportRankOne.Pair
