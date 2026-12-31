import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.CuspsJetsWeights.JetFunctionals
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.PolynomialDifferences.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.CuspidalHomomorphisms.ClosedGroupHomomorphisms

namespace AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.CuspsJetsWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Base Cap IsQuotientJetFunctional)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.ModuleJets
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] {ρ : H0 →* MulAut F}

theorem first_jet_map_mul_left {N V : Subgroup F} {f : F → ℂ_[p]} (hf : IsQuotientJetFunctional p N V 1 f) (v : F) (hv : v ∈ V) (y : F) :
    f (v * y) = f v + f y := by
  have := hf.1.2.2.2 [v] (by simpa using hv) rfl y
  simp only [dif, mul_one, one_mul, hf.1.2.1] at this
  linear_combination this

theorem eigen_restrict_of_first_jet_weight {N V : Subgroup F} {f : F → ℂ_[p]} (hf : IsQuotientJetFunctional p N V 1 f) {H : Subgroup (padicInertiaSubgroup p)} {k : ℤ}
    (hk : HasCyclotomicWeightOn p ρ H k f) : isCyclotomicEigenHom p ρ V H k fun v : V => f v :=
  ⟨⟨hf.1.1.comp continuous_subtype_val, fun u v => first_jet_map_mul_left hf u u.2 v⟩, fun σ hσ u _ => hk σ hσ u⟩

theorem operator_eq_weight_smul (hC : Ctx p ρ) {T : Module.End ℂ_[p] (F → ℂ_[p])} (hT : IsSen p (ac p ρ) T) {V : Subgroup F}
    (hV : V.Normal) (hVo : IsOpen (V : Set F)) {j : ℕ} {f : F → ℂ_[p]} (hf : f ∈ CuspQuotientBidegreeFunctionals p ρ V (TotalDegreeBelow j))
    {H : Subgroup (padicInertiaSubgroup p)} (hHo : IsOpen (H : Set (padicInertiaSubgroup p))) (hH0 : H ≤ H0) {k : ℤ} (hk : HasCyclotomicWeightOn p ρ H k f) :
    T f = (k : ℂ_[p]) • f :=
  Top.weightVectorIsEigenvector_holds p hC.1.1 _ _ T hT f ((U.poly_difference_finite_dim p H0 F ρ hC T hT V hV hVo (j + 1)).1 f
    ((U.bidegreeSpanBasicFacts_holds p H0 F ρ hC V hV hVo).2.2.2.2.2.2.2.2.1 j hf)).1 H k hHo fun σ hσ y => by
      rw [ac, dif_pos (hH0 hσ)]; exact hk ⟨σ, hH0 hσ⟩ hσ y

omit [ClosedNormalSubgroupData F] in
theorem senOperatorJetWeights_holds : SenOperatorJetWeights p := by
  classical
  intro B c _ _ T hT hM V hV hVo hN
  have hC := DepthThreeHypothesesOverSubgroup.cappedGroupContext_holds p B c
  obtain ⟨H, hHo, hH0, hS⟩ := spd_jets_inter_of_PP_eq_zero (U.poly_difference_finite_dim p) (U.galois_stableUnderOpenSubgroup_holds p) (U.directionalLeibnizRule_holds p) (U.bidegreeSpanBasicFacts_holds p) hC hT hV hVo 1 2 ⊤
    (fun _ _ _ => trivial) (fun _ _ _ => trivial) (hM V hV hVo hN)
  obtain ⟨K, hKo, -, hK⟩ := DepthThreeHypothesesOverSubgroup.exists_open_inertia_subgroup_preserving c hVo
  have hJ := mem_polyDifference_iff_jet_functional (U.frameExists_holds p) hC hV hVo hN 1
  refine ⟨H ⊓ K, FiniteFunctionAlgebra.alg_open_inf p hHo hKo, inf_le_left.trans hH0,
    SenSplittingMarkedGroup.CleanQuotientHodgeTate.cl_keeps_mono p c.ρ inf_le_right hK, fun φ hφ => ?_⟩
  obtain ⟨hP, R, b, μ, hb, -⟩ := hC.2.2 V hVo
  have hone : ∀ a : ℂ_[p], (fun _ : V => a) ∈ BidegreeSpan p c.ρ V (TotalDegreeBelow 1) := fun a => by
    have : (1 : V → ℂ_[p]) ∈ BidegreeSpan p c.ρ V (TotalDegreeBelow 1) :=
      Submodule.subset_span ⟨(0, 0), by simp [TotalDegreeBelow], [], [], rfl, rfl, by simp, by simp, by simp⟩
    convert Submodule.smul_mem _ a this using 1
    funext v; simp
  obtain ⟨h, hh, hb1, -, -⟩ := (U.freeOnDifferentials_holds p B.H0 c.F c.ρ hC V hV hVo R b hb (TotalDegreeBelow 1) (Top.finite_totalDegreeBelow 1) (by
    rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨h1, h2⟩ h3
    simp only [TotalDegreeBelow, Set.mem_ofPred_eq] at *
    omega)).2 (fun r _ => φ (b r)) 0 (fun r => hone _) (fun _ => zero_mem _)
  have hhJ := (hJ h).1 hh
  have e : φ = fun v : V => h v := by
    have := WeightFrameBasis.frame_hom_det p (MagnusCoordinates.magnusExpansion_holds₂ p) V hVo b hP hb (φ - fun v : V => h v)
      ⟨hφ.1.sub (hh.1.comp continuous_subtype_val), fun u v => by
        simp only [Pi.sub_apply, hφ.2, Subgroup.coe_mul, first_jet_map_mul_left hhJ u u.2]; ring⟩ (fun r => by
        have := congrFun (hb1 r) 1
        simp only [dy, OneMemClass.coe_one, one_mul, hh.2.1, sub_zero] at this
        simp [this])
    exact sub_eq_zero.1 this
  have h2 := Submodule.mem_map_of_mem (f := LinearMap.funLeft ℂ_[p] ℂ_[p] (Subtype.val : V → c.F))
    (hS h ⟨hh, trivial⟩)
  rw [Submodule.map_span] at h2
  have h3 : φ ∈ Submodule.span ℂ_[p] {ψ : V → ℂ_[p] | ∃ k : ℤ, (k = 0 ∨ k = 1) ∧ isCyclotomicEigenHom p c.ρ V (H ⊓ K) k ψ} := by
    rw [e]
    refine Submodule.span_le.2 ?_ h2
    rintro _ ⟨f, ⟨⟨hf, -⟩, k, hk⟩, rfl⟩
    by_cases h0 : f = 0
    · rw [h0, map_zero]; exact zero_mem _
    refine Submodule.subset_span ⟨k, ?_, SenSplittingMarkedGroup.CleanQuotientHodgeTate.cl_eig_mono p c.ρ inf_le_left (eigen_restrict_of_first_jet_weight ((hJ f).1 hf) hk)⟩
    have h4 := hM V hV hVo hN f hf
    rw [Top.fallingFactorial_apply_eigenvector T 2 _ f (operator_eq_weight_smul hC hT hV hVo hf hHo hH0 hk), smul_eq_zero] at h4
    have h5 := h4.resolve_right h0
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.cast_zero, sub_zero, Nat.cast_one,
      mul_eq_zero, sub_eq_zero] at h5
    exact h5.imp (fun h => by exact_mod_cast h) fun h => by exact_mod_cast h
  obtain ⟨n, a, ψ, hs⟩ := Submodule.mem_span_set'.1 h3
  choose k hk using fun i => (ψ i).2
  exact ⟨n, a, fun i => ψ i, k, hk, by rw [← hs]; funext u; simp [Finset.sum_apply]⟩

end
end AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.CuspsJetsWeights
