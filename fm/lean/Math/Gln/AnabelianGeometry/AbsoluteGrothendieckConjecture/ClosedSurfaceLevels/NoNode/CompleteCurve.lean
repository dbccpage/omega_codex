import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.NoNode.TowerGroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroupLocalTheorem.Main

namespace AbsoluteGrothendieck.ClosedGroupLevels.NoNodeCase
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.ClosedSurfaceTowers (nil)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Tr AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem.Tr AbsoluteGrothendieck.LevelTreeComparison.NoNodeOpenStabilisers
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem completeCurve_tower_no_node : TowerGroupHasNoNode p := by
  classical
  intro hp F1 _ _ _ _ _ _ g1 n1 α1 β1 y KK _ _ af D _ _ _ _ pr Φ κ hP ⟨hn, hM⟩ hGT hAr hκ c hc hcu
  rintro ⟨S0, hS0⟩
  subst hn
  obtain rfl : y = nil F1 := funext fun i => i.elim0
  obtain ⟨M, _, _, _, _, _, j, O, b, S, ρ, θ0, -, -, -, hg, hb, hS, hrc, hs, -, hA, hθ1, hθ2, -⟩ :=
    ProfiniteSurfaceGroupLocal.curve_group_quotient_holds (Qb p) F1 g1 0 _ KK af hGT (malnormal_cusps_of_no_cusps _)
  obtain rfl := places_eq_empty_of_fin_zero hS
  have hker := (genus_le_and_ker_iff_fixesMaxProPUnramified hp (ClosedSurfaceTowers.unramifiedQuotientGenusBound_holds₂ p) hP hM hrc hs
    fun V O δ h => hA V O δ (Finset.notMem_empty V) h).2 hg
  have hGrp : CurveSurfaceGroup.Grp p ∅ ρ := ⟨hrc, hs, fun γ => (hker γ).trans (curveGroupKernel_iff_fixesMaxProPUnramifiedOutside ∅ γ).symm⟩
  obtain ⟨⟨ε, hε⟩, -, -⟩ := CurveSurfaceGroup.curveGroupExists_holds p (Qb p) M (AlgebraicClosure M) ∅
  have hCus : CurveSurfaceGroup.IsCuspGeneratorFamily p ε ∅ ρ b (nil F1) := ⟨hb, hS, fun c => c.elim0⟩
  obtain ⟨⟨ac, ha⟩, hPl2⟩ := ProPCurveIsomorphisms.place_stabilisers_holds p M F1 0 _ b ∅ ρ ε hGrp hε hCus
  obtain ⟨hinj, -, hfix, -⟩ := hPl2 ac ha
  obtain ⟨B0, hB0⟩ := tr_gens (p := p) (M := M)
  obtain ⟨G2, hG2o, hG2⟩ := tr_D0 hAr (B0.image j)
  have := FunctionFieldAdelesRiemannRoch.infinite_places (k := Qb p) (F := M)
  obtain ⟨V⟩ : Nonempty (Place (Qb p) M) := inferInstance
  obtain ⟨O', hO'⟩ := ProfiniteSurfaceGroupLocal.CompactGroupGalois.exists_valuationSubring_comap_algebraMap_eq₄ (KK := AlgebraicClosure M) V.1
  obtain ⟨G1, s, galoisSubgroup_isOpen, hG12, hSc, hSfx, hSB, -⟩ :=
    CurveSurfaceGroup.w86_Sec p M (AlgebraicClosure M) ∅ (B0.image (algebraMap M _)) V O' G2 hO' hG2o
  obtain ⟨H0, ρ1, ρ0, hAct, hCj⟩ := CurveSurfaceGroup.w86_Rho p M (AlgebraicClosure M) F1 ρ ∅ G1 s galoisSubgroup_isOpen hGrp hSc hSfx
  obtain ⟨a, hf⟩ := tr_res s hSc.2.1
  have inj := (algebraMap M (AlgebraicClosure M)).injective
  have hi : Function.Injective af :=
    (injective_iff_map_eq_one af).2 fun f h => (Subgroup.mem_bot).1 ((hGT.2.1 f).1 h)
  have hG1d : ∀ σ : G1, ∃ d1 : D, pr d1 = σ ∧ ∀ z ∈ B0, Φ d1 (j z) = j z := fun σ => by
    obtain ⟨d, hd, h⟩ := hG2 σ (hG12 σ.2)
    exact ⟨d, hd, fun z hz => h _ (Finset.mem_image_of_mem j hz)⟩
  have hsB : ∀ (σ : G1), ∀ z ∈ B0, s σ (algebraMap M _ z) = algebraMap M _ z := fun σ z hz =>
    hSB σ _ (Finset.mem_image_of_mem _ hz)
  have hX : ProPCurveIsomorphisms.IsCurveW p ρ1 (nil F1) g1 M b ∅ ρ a ε := by
    refine ⟨hg, hb, hS, hrc, hs, hker, fun z => ?_, fun σ => ⟨fun c => inj ?_, fun c => c.elim0, s σ, fun z => hf σ z,
      fun γ γ' h => hCj σ γ γ' h⟩, hε, fun c => c.elim0⟩
    · obtain ⟨U, hU, h⟩ := hSc.2.2 (algebraMap M _ z)
      exact ⟨U, hU, fun σ hσ => inj (by rw [← hf, h σ hσ])⟩
    · rw [← hf, hSc.1]
  have hlk : ∀ (σ : G1) (d : D), pr d = σ → ∃ u : F1, ∀ v : F1, ρ1 σ v = u * κ d v * u⁻¹ :=
    section_conj_inner_difference hAr hκ hi hθ1 hθ2 hs ha hinj hf hCj hSc.1 hB0 hsB hG1d
  obtain ⟨St, hSo, hSt⟩ := exists_open_subgroup_fixing_conjCyc_class κ (continuous_induced_conjugation_action af hGT.1.2 hi Φ hAr.2.2.2.1 κ hκ) hc S0 hS0
  have hNS := NodalSurfaceGroup.smoothCurveGroupNoNode_holds₂ p hp G1 H0 F1 ρ1 ρ0 g1 hM.1 hAct
    ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, b, ∅, ρ, a, ε, hX⟩
  refine hNS c hc hcu ⟨St.map pr, isOpen_map_padicAbsGaloisGroup p pr hAr.1 hAr.2.1 St hSo, fun σ hσ => ?_⟩
  obtain ⟨d, hd, e⟩ := hσ
  obtain ⟨u, hu⟩ := hlk σ d e
  exact conjCyc_trans (hSt d hd) ⟨u, by rw [hu]⟩

end
end AbsoluteGrothendieck.ClosedGroupLevels.NoNodeCase
