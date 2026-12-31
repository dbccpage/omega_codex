import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.ModuleJets.Semisimplicity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.ModuleJets.AugmentationPowerFinite
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.ModuleJets.SemisimpleOnCycles
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.ModuleJets.WeightBasis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.ModuleJets.HomomorphismLattice
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.FoxCalculus.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightOneOccurrence.FreeBases
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.Main

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.ModuleJets
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology
open AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.CleanQuotientHodgeTate AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem moduleJetsOfCycleJets_holds : ModuleJetsOfCycleJets p := by
  classical
  intro hJZ B c hn hcusp hH V hVn hVo hN j
  obtain ⟨⟨p2, hH0o, hPro, -, hAct, -⟩, hMS, -⟩ := c.hyp
  have : CompactSpace V := isCompact_iff_compactSpace.mp (V.isClosed_of_isOpen hVo).isCompact
  have hPV : ProP p V := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.proP_subgroup_of_isOpen p hPro hVo
  obtain ⟨g', m, α', β', y', hMS', -⟩ :=
    AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.Top.open_subgroup_type_with_cusps p c.F c.g c.n c.α c.β c.x hPro hMS V hVo ⟨0, by omega⟩
  obtain ⟨R, b', hb'⟩ := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.EquivariantQuotient.quo_free α' β' y' hMS'
  obtain ⟨μ, hμ⟩ := AbsoluteGrothendieck.MagnusFoxCusps.MagnusSeriesIdentities.magnusIdentityOne_freeBasis_holds p ⊤ V 1 R b' ⟨p2, isOpen_univ, hPV, hb', continuous_snd⟩
  have hb := WeightOneOccurrence.free_of_top V R b' hb'
  have hden := (MagnusCoordinates.magnusExpansion_holds₂ p V R b' hPV hb').1
  obtain ⟨K, hKo, hK0, hK⟩ := OrderOneCase.tgt_grp p c.ρ hAct hH0o V hVo
  have hKV := OrderOneCase.tgt_keeps p c.ρ V K hK
  obtain ⟨k, act, ab, hP, hab0, hy⟩ := exists_pair_spanning_homs_killing p c.ρ hPro hAct hVo hN (rad_keep c) hb hKo hK0 hKV
  obtain ⟨D, U, hF, -⟩ := OpenGroupFoxCalculus.foxDerivationExists_holds p B.H0 c.F c.ρ hPro hAct V V hVo R 0 _ Fin.elim0
    ⟨le_rfl, hb, fun k => k.elim0, fun y hy hy' => absurd hy hy'⟩ k act ab hP hP.2.1
  obtain ⟨H1, h, x, w, u, h1o, -, hx1, hwu, hx0, hli, hsp⟩ := exists_weight_basis_homs_killing_rad c hVn hVo hN _ hy
  have hHo := FiniteFunctionAlgebra.alg_open_inf p h1o hKo
  have hH0 : H1 ⊓ K ≤ B.H0 := inf_le_right.trans hK0
  have hHV := cl_keeps_mono p c.ρ (inf_le_right (a := H1)) hKV
  have hx : ∀ i, w i ≤ 1 ∧ isCyclotomicEigenHom p c.ρ V (H1 ⊓ K) (w i : ℤ) (x i) :=
    fun i => ⟨(hx1 i).1, cl_eig_mono p c.ρ inf_le_left (hx1 i).2⟩
  have hxh : ∀ i, isContinuousHomToCp p V (x i) := fun i => (hx i).2.1
  have hQ : ∀ j, polynomialFunctions₂ x j = polynomialFunctions₂ (fun i (v : V) => GaussFieldAbelConverse.zc p (ab v i)) j := fun j =>
    le_antisymm (polynomialFunctions_le_of_mem_span (fun i => hy _ (hxh i) (hx0 i)) j) (polynomialFunctions_le_of_mem_span (fun i => hsp _ ⟨by
      simp only [← GaussFieldAbelConverse.Ch.rankOneBaseCp_iota]
      exact (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).ι_cont.comp (hP.2.2.1 i).1.domRestrict, fun s t => by
      simp only [Subgroup.coe_mul, OpenGroupFoxCalculus.abelianCoords_mul hP.2.2.1 s.2 t.2, Pi.add_apply, map_add]⟩
      fun r hr => by simp [hab0 r hr]) j)
  have hD1 : D 1 = 0 := by
    have := hF.1 1 V.one_mem 1 V.one_mem
    rw [mul_one, OpenGroupFoxCalculus.abelianCoords_one hP.2.2.1, OpenGroupFoxCalculus.binomialMonomial_zero, one_smul] at this
    exact add_eq_left.mp this.symm
  obtain ⟨lam, hl⟩ := exists_leftInverse_eval x (WeightFrameBasis.frame_alg_indep p x hxh hli)
  obtain ⟨T, hT⟩ := SenOperatorExistence.ext_main p p2 c.F (ac p c.ρ)
  have hP1 := pol_subset_finiteDimensional p c.ρ p2 hAct V hVn hVo hPV hKo hK0 hKV hb' hμ T hT
  have hFin := fun m => (hP1 m).1
  have hFn : ∀ j, ∀ f ∈ polynomialDifferenceFunctions x j, f ∈ Fn p (ac p c.ρ) := fun j f hf => (hFin j f (mem_pol_of_polynomialDifference hxh hf)).1
  have hfin : ∀ j, FiniteDimensional ℂ_[p] (polynomialDifferenceFunctions x j) := fun j => by
    obtain ⟨S, hS, hle⟩ := (hP1 j).2
    exact Submodule.finiteDimensional_of_le (S₂ := S) fun f hf => hle (mem_pol_of_polynomialDifference hxh hf)
  have hEJ : ∀ j, ∀ f ∈ polynomialDifferenceFunctions x j, IsQuotientJetFunctional p (Up.L0.Rad c.x) V j f := fun j f hf => E_jet hN hxh hx0 hf
  have hJE : ∀ j f, IsQuotientJetFunctional p (Up.L0.Rad c.x) V j f → f ∈ polynomialDifferenceFunctions x j := fun j f hf =>
    jet_E hVo hPV hb' hμ hN hsp hf
  have hst : ∀ j, ∀ G : Subgroup (padicInertiaSubgroup p), G ≤ act.G → ∀ σ ∈ G, ∀ f ∈ polynomialDifferenceFunctions x j,
      (fun y => σ⁻¹ • f (ac p c.ρ σ y)) ∈ polynomialDifferenceFunctions x j := fun j G hG σ hσ f hf =>
    hJE j _ (isQuotientJetFunctional_galois_twist hAct (hP.1 (hG hσ)) (fun v hv => (hP.2.1 _ (hG hσ) v).2 hv) (rad_keep c _) (hEJ j f hf))
  have hlei := differenceCoeff_leibniz p2 hVo hHo hH0 hHV hx hT hFin hVn hl
  have S : jetOperatorSystem V (Up.L0.Rad c.x) x w u T (polynomialDifferenceFunctions x) fun i => differenceCoeff lam (Finsupp.single i 1) :=
    { ind := hli
      w1 := fun i => (hx i).1
      wu := hwu
      fin := hfin
      st := fun j f hf => (hlei j f hf).1
      zero := fun f hf => polynomialDifferenceFunctions_zero hf
      low := differenceCoeff_single_mem hl hxh
      lei := fun j f hf => (hlei j f hf).2
      tay := taylor_difference_eq_add_linear hl hxh
      onto := differenceCoeff_single_surjective hQ hF.1 hF.2.1 hF.2.2.2.1 hD1 hden hVn hVo hxh hl u
      cyc := fun j f hf ν hg => by
        obtain ⟨G, hGo, hG, hZ⟩ := hJZ B c hn hcusp hH V hVn hVo hN R k _ act ab D U hb hP hab0 hF j
        have := hfin j
        have key := semisimple_on_cycles p2 hb hP hF hGo hG hZ hT (polynomialDifferenceFunctions x j) (hFn j) (hst j G hG)
          (fun f hf => exists_eq_sum_coeff_foxDerivative hQ hF.1 hF.2.1 hF.2.2.2.1 hD1 hden hf) hf hg
        refine ⟨fun s t => key (s * t) (t * s) ?_, fun r hr => (key ⟨r, hN hr⟩ 1 ?_).trans ?_⟩
        · simp only [Subgroup.coe_mul, OpenGroupFoxCalculus.abelianCoords_mul hP.2.2.1 s.2 t.2, OpenGroupFoxCalculus.abelianCoords_mul hP.2.2.1 t.2 s.2, add_comm]
        · exact (hab0 r hr).trans (hab0 1 (one_mem _)).symm
        · exact (sub_mem (hlei j f hf).1 (Submodule.smul_mem _ ν hf)).2.1
      cusp := fun j f hf ν hg hν h2 => eq_zero_on_rad_of_additive p2 hT hKo hAct hK0 hK hcusp hN hf.1 (hFn j f hf) hg hν
        (fun r hr y => by
          have := (hEJ j f hf).2 r hr 1 V.one_mem y
          rw [one_mul, one_mul, hf.2.1] at this
          linear_combination this) h2
      down := fun j f hf h0 => mem_iSup_eigenspace_of_rad_invariant c hH hVn hVo hN hT (fun g hg => hFn j g (hJE j g hg)) (hEJ j f hf) h0
      hom := fun j f hf ν hg h1 h2 => by
        obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (hsp (fun v => f v)
          ⟨hf.1.comp continuous_subtype_val, fun s t => h1 s t⟩ fun r hr => h2 r hr)
        have ha' : ∀ v : V, f v = ∑ i, a i * x i v := fun v => by
          simpa [Finset.sum_apply] using (congrFun ha v).symm
        exact ⟨a, ha', hom_coeff_eq_zero_of_weight_ne p2 hT hHo hVo hH0 hHV hx hli hFin (hFn j f hf) hg ha'⟩
      cst := fun j f hf h0 => senOperator_eq_zero_of_invariant p2 hT hKo hK (hFn j f hf) h0 }
  obtain ⟨H', hH'o, hH', hS⟩ := Top.eigenSpanSpannedByWeightVectors_holds p p2 c.F _ T hT (polynomialDifferenceFunctions x j) act.G act.G_open (hfin j) (hFn j)
    (hst j _ le_rfl) ((jets_le_span_integer_eigenvectors S j).trans (Submodule.span_mono fun g ⟨h1, k, _, h2⟩ => ⟨h1, k, by simpa using h2⟩))
  refine ⟨H', hH'o, hH'.trans hP.1, fun f hf => Submodule.span_le.2 ?_ (hS f (hJE j f hf))⟩
  rintro g ⟨hg, k, hk⟩
  by_cases h0 : g = 0
  · rw [h0]; exact zero_mem _
  · obtain ⟨k0, k1⟩ := core_wt S j g hg k (Top.weightVectorIsEigenvector_holds p p2 _ _ T hT g (hFn j g hg) H' k hH'o hk) h0
    exact Submodule.subset_span ⟨hEJ j g hg, k, k0, k1, fun σ hσ y => by simpa [ac] using hk σ hσ y⟩

end
end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.ModuleJets
