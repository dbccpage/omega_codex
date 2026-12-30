import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.CuspClasses.EigensectionsModuloCusps
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.CuspClasses.ModuleCusps

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.CuspClasses₃
open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup
  AbsoluteGrothendieck.ClosedSurfaceClasses.L0 AbsoluteGrothendieck.W71 AbsoluteGrothendieck.W71.Ch
open AbsoluteGrothendieck.L0 (Tors val es Eqv onZ dd Hol chi form eps)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CuspSections (surfSys_image_of_markSys conj_cusp_mem_rad rad_le_of_conj_cusps_mem isClosed_rad₂ y_rad cusp_vectors_linearIndependent shiftedSectionSpan isEig_es_smul_and_dd_eq_zero)

noncomputable section
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CuspSections (eigenDefectOperator powerSeriesSaturation)
open Matrix
variable {p : ℕ} [Fact p.Prime]

theorem eigensectionDictionary_of_gradedSenMatrixExists_atEveryPrime (hEx : Up.L0.MarkedGroupDataExist₂AtEveryPrime p) (hGr : Up.L0.GradedOrGrowthStatementAtEveryPrime p) (hEg : UnconditionalSenOperator.SenEigenvalueOfCoboundaryTwistAtEveryPrime p) : EigensectionDictionaryAtEveryPrime p := by
  intro X M z x
  obtain ⟨⟨g, n, α, β, y, hM, hC⟩, h⟩ := cuspStatement_of_gradedSenMatrixExists_atEveryPrime hEx hGr hEg X M
  obtain ⟨-, -, -, -, -, -, -, h⟩ := h g n α β y hM hC
  obtain ⟨a, t, H, xc, w, -, -, -, -, hK, -, hS, hV, hCu⟩ := h z
  have hc := (eucl_exp_atEveryPrime z.up).cl
  have hm := fun x v => mem_KK_iff_isEig_and_dd_eq_zero hc z.T M.δ x v
  have h0 : ∀ v, dd z.β M.δ v = 0 → z.T *ᵥ v - z.T0 *ᵥ v ∈ z.C := fun v hv =>
    (eucl_grd_atEveryPrime z.up hGr).2.2.1 v ((eucl_dot_atEveryPrime z.up v).trans hv)
  have hval : ∀ f, Hol z.β f → val z.β 1 f = PowerSeries.constantCoeff f :=
    (discFunctionProperties_holds₃ p z.G.CC z.G.io M.h z.β z.G.io_norm (eucl_lin_atEveryPrime z.up)).2.2.2.2.1
  have hV1 : z.Cv 1 = Submodule.span z.G.CC (Set.range fun f r => PowerSeries.constantCoeff (w f r)) := by
    rw [(hV 1 ⟨⟨0, by simp⟩, fun _ _ => rfl⟩).1]
    congr 2
    exact funext fun f => funext fun r => hval _ (((hm _ _).1 (hK f).1).1.1 r)
  refine ⟨fun v hv => ?_, fun v h1 h2 h3 => (hCu x).2.2.2.2 v h1 h2 ?_,
    fun v hv ⟨c, c0, hc⟩ => (hCu x).2.2.1 v hv c c0 hc, fun v hv => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨v1, v2⟩ := (hm x v).1 hv
    have e3 := eucl_D_sub (T := z.T) (T0 := z.T0) x v
    rw [show eigenDefectOperator z.T x v = 0 from funext fun i => sub_eq_zero.2 (v1.2 i)] at e3
    show eigenDefectOperator z.T0 x v ∈ z.C
    rw [eq_neg_of_add_eq_zero_left e3.symm]
    exact z.C.neg_mem (h0 v v2)
  · show eigenDefectOperator z.T x v ∈ powerSeriesSaturation z.C
    rw [eucl_D_sub (T0 := z.T0)]
    exact (powerSeriesSaturation z.C).add_mem h3 ⟨1, one_ne_zero, by rw [one_smul]; exact h0 v h2⟩
  · have h1 : (fun r => PowerSeries.constantCoeff (v r)) ∈ z.Cv 1 := by
      refine Submodule.span_induction (p := fun v _ => (fun r => PowerSeries.constantCoeff (v r)) ∈ z.Cv 1)
        (fun v hv => hv.2) ?_ (fun a b _ _ ha hb => ?_) (fun k a _ ha => ?_) h
      · simp [← Pi.zero_def]
      · simp only [Pi.add_apply, map_add]
        exact (z.Cv 1).add_mem ha hb
      · convert (z.Cv 1).smul_mem k ha using 1
        funext r
        simp
    rw [hV1] at h1
    obtain ⟨k, hk⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 h1
    refine ⟨∑ f, (PowerSeries.C (k f) : PowerSeries z.G.CC) • w f, ⟨1, one_ne_zero, ?_⟩, fun r => ?_⟩
    · rw [one_smul, hS]
      exact (Submodule.mem_span_range_iff_exists_fun _).2 ⟨_, rfl⟩
    · rw [← congrFun hk r]
      simp
  · rintro ⟨c, ⟨d, d0, hd⟩, e⟩
    refine Submodule.subset_span ⟨hv, ?_⟩
    rw [hV1]
    exact eucl_val_sat (fun f => ((hm _ _).1 (hK f).1).1.2) ((hm x v).1 hv).1.2 d0 (hS ▸ hd) e

end

end AbsoluteGrothendieck.ClosedSurfaceClasses.CuspClasses₃
