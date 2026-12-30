import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.TransportsAndPairs.InnerTransport
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZero.GaussPointClasses

namespace AbsoluteGrothendieck.TransportRankOne.Pair
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem ab_conj_eq_of_mem₂_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) {v w : X.F} (hv : v ∈ M.V) (hw : w ∈ M.V) :
    M.ab (v * w * v⁻¹) = M.ab w := by
  obtain ⟨-, -, act, c, up, U, hP, -, -⟩ := M.ex
  funext i
  have hI := hP.2.2.1 i
  have h1 := hI.2 _ (M.V.mul_mem hv hw) _ (M.V.inv_mem hv)
  have h2 := hI.2 _ hv _ hw
  have h3 := isHom_map_inv₅ p hI hv
  simp only at h1 h2 h3
  rw [h1, h2, h3]
  ring

open Classical in
def innerConjugationSymmetryAtEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (v : X.F) (hv : v ∈ M.V) : SymAtEveryPrime M M where
  φ := fun w => v * w * v⁻¹
  bij := by
    refine ⟨fun w hw => M.V.mul_mem (M.V.mul_mem hv hw) (M.V.inv_mem hv), fun w _ w' _ h => ?_,
      fun w hw => ⟨v⁻¹ * w * v, M.V.mul_mem (M.V.mul_mem (M.V.inv_mem hv) hw) hv, by group⟩⟩
    simpa using h
  mul := fun w _ w' _ => by group
  cont := ((continuous_const.mul continuous_id).mul continuous_const).continuousOn
  σ := 1
  u := fun τ => if h : τ ∈ X.H0 then v⁻¹ * X.ρ ⟨τ, h⟩ v else 1
  tw := by
    obtain ⟨-, -, act, c, up, U, hP, -, -⟩ := M.ex
    have hA : Continuous fun q : X.H0 × X.F => X.ρ q.1 q.2 := X.hyp.1.2.2.2.2.1
    refine ⟨act.G, act.G_open, hP.1, ?_, fun τ hτ => ?_⟩
    · have hc : ContinuousOn (fun τ : padicInertiaSubgroup p => if h : τ ∈ X.H0 then v⁻¹ * X.ρ ⟨τ, h⟩ v else 1)
          X.H0 := by
        rw [continuousOn_iff_continuous_domRestrict]
        have he : Set.domRestrict (X.H0 : Set (padicInertiaSubgroup p))
            (fun τ : padicInertiaSubgroup p => if h : τ ∈ X.H0 then v⁻¹ * X.ρ ⟨τ, h⟩ v else 1) =
            fun τ : X.H0 => v⁻¹ * X.ρ τ v := by
          funext τ
          simp [Set.domRestrict]
        rw [he]
        exact continuous_const.mul (hA.comp (continuous_id.prodMk continuous_const))
      exact hc.mono hP.1
    · simp only [dif_pos τ.2, Subtype.coe_eta]
      refine ⟨M.V.mul_mem (M.V.inv_mem hv) ((hP.2.1 τ hτ v).2 hv), τ, by simp, fun w _ => ?_⟩
      simp only [map_mul, map_inv]
      group
  q := LinearEquiv.refl ℤ_[p] M.B
  hq := fun w hw => ab_conj_eq_of_mem₂_atEveryPrime p M hv hw

theorem innerConjugationSymmetry_lattice_one_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (v : X.F) (hv : v ∈ M.V) :
    (innerConjugationSymmetryAtEveryPrime p M v hv).Lat z z 1 := by
  refine ⟨fun l j => ?_, ⟨1, fun j l => ?_, by simp, by simp⟩, fun l a => ?_⟩
  · rw [Matrix.one_apply]; split_ifs <;> simp
  · rw [Matrix.one_apply]; split_ifs <;> simp
  · simp [innerConjugationSymmetryAtEveryPrime, chi_map_one₂, Matrix.one_apply]
    exact (one_smul (padicAbsGaloisGroup p) (form (z.c l) a)).symm

end

end AbsoluteGrothendieck.TransportRankOne.Pair
