import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.TwistedClasses.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.FirstOrderJets.CuspidalHomomorphisms.VanishingOnCusps
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.InnerNilpotentPart.GroupStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.InnerNilpotentPart.TwistedClasses.IsotypicWeights
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.InnerNilpotentPart.TwistedClasses.CuspidalClassCount

namespace AbsoluteGrothendieck.InnerNilpotentPart.TwistedClasses
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorOnFunctions
open AbsoluteGrothendieck.SenSplittingMarkedGroup.CleanQuotientHodgeTate AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 AbsoluteGrothendieck.ClosedSurfaceGroupGalois.ModuleJets AbsoluteGrothendieck.FirstOrderJetsCompleteCurves AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.DepthThreeHypothesesOverSubgroup AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.DepthThreeHypothesesOverSubgroupAtEveryPrime Topology

noncomputable section
open Module AbsoluteGrothendieck.FreeProPHodgeTateWeights.CrossedHomWeights
variable (p : ℕ) [Fact p.Prime]

theorem twistedClassesClosedGroup_holds₂_atEveryPrime : TwistedClassesClosedGroupAtEveryPrime p := by
  classical
  rintro B c ⟨hn, -⟩ ⟨s, hU, hs⟩ ψ hψ h1
  obtain ⟨hlc, n0, hn0⟩ := id hψ
  have hUo := characterKerInAmbient_open (V := ⊤) isOpen_univ hlc
  have hNM := rad_le_characterKerInAmbient_atEveryPrime c hlc ((exists_freeProPBasis_and_character_cusp_eq_one hn c.hyp.2.1).2 ψ)
  have hψM : ∀ v : (⊤ : Subgroup c.F), (v : c.F) ∈ characterKerInAmbient ⊤ ψ → ψ v = 1 := fun v hv => (characterKerInAmbient_mem ⊤ ψ v).1 hv
  have hMn : (characterKerInAmbient ⊤ ψ).Normal := ⟨fun u hu t =>
    (characterKerInAmbient_mem ⊤ ψ (⟨t, trivial⟩ * ⟨u, trivial⟩ * ⟨t, trivial⟩⁻¹)).2 (by simp [hψM ⟨u, trivial⟩ hu])⟩
  generalize characterKerInAmbient ⊤ ψ = M at hUo hNM hψM hMn
  have hNU : ∀ v ∈ (⊤ : Subgroup c.F), ∀ u ∈ M, v * u * v⁻¹ ∈ M := fun v _ u hu => hMn.conj_mem u hu v
  obtain ⟨χ, hχ⟩ := AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.DepthThreeHypothesesOverSubgroupAtEveryPrime.exists_character_descent_projToImage c ⊤ ψ fun r hr => hψM r (hNM hr)
  have hVo := AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.DepthThreeHypothesesOverSubgroupAtEveryPrime.isOpen_map_proj c (U := ⊤) isOpen_univ
  have hWo := AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.DepthThreeHypothesesOverSubgroupAtEveryPrime.isOpen_map_proj c hUo
  have hWn := hMn.map _ c.pr_surjective₅
  have hWV : M.map c.pr ≤ (⊤ : Subgroup c.F).map c.pr := Subgroup.map_mono le_top
  have hNW : ∀ v ∈ (⊤ : Subgroup c.F).map c.pr, ∀ u ∈ M.map c.pr, v * u * v⁻¹ ∈ M.map c.pr :=
    fun v _ u hu => hWn.conj_mem u hu v
  have hχM : ∀ v : (⊤ : Subgroup c.F).map c.pr, (v : B.F) ∈ M.map c.pr → χ v = 1 := by
    rintro u ⟨w, hw, e⟩
    rw [show u = AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.DepthThreeHypothesesOverSubgroupAtEveryPrime.projToImage c ⊤ ⟨w, trivial⟩ from Subtype.ext e.symm, hχ]
    exact hψM _ hw
  have : CompactSpace ((⊤ : Subgroup c.F).map c.pr) :=
    isCompact_iff_compactSpace.mp (Subgroup.isClosed_of_isOpen _ hVo).isCompact
  have : Finite (((⊤ : Subgroup c.F).map c.pr) ⧸ (M.map c.pr).subgroupOf ((⊤ : Subgroup c.F).map c.pr)) :=
    Subgroup.quotient_finite_of_isOpen _ (hWo.preimage continuous_subtype_val)
  let _ : Fintype (((⊤ : Subgroup c.F).map c.pr) ⧸ (M.map c.pr).subgroupOf ((⊤ : Subgroup c.F).map c.pr)) :=
    Fintype.ofFinite _
  have : FiniteDimensional ℂ_[p] (continuousHomSubmodule p (M.map c.pr)) :=
    (show continuousHomSubmodule p (M.map c.pr) = ContinuousPadicComplexHoms p _ from Submodule.ext fun _ => Iff.rfl) ▸
      AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceSenOperatorExistence.th_fd_atEveryPrime B.ρ B.hyp.1 _ hWo
  obtain ⟨K, hKo, hK0, hK⟩ := OrderOneCase.tgt_grp p c.ρ c.hyp.1.2.2.2.2.1 c.hyp.1.2.1 M hUo
  obtain ⟨H1, hH1o, -, hH1K, hdec⟩ := B.hyp.1.2.2.2.2.2 _ hWo
  obtain ⟨H2, hH2o, h2K, h21, h2n⟩ : ∃ H2 : Subgroup (padicInertiaSubgroup p), IsOpen (H2 : Set (padicInertiaSubgroup p)) ∧ H2 ≤ K ∧ H2 ≤ H1 ∧
      H2 ≤ cyclotomicCongruenceSubgroupSucc p n0 := ⟨K ⊓ H1 ⊓ cyclotomicCongruenceSubgroupSucc p n0, FiniteFunctionAlgebra.alg_open_inf p (FiniteFunctionAlgebra.alg_open_inf p hKo hH1o)
        (cyclotomicCongruenceSubgroupSucc_open p n0), inf_le_left.trans inf_le_left, inf_le_left.trans inf_le_right, inf_le_right⟩
  have hfix : ∀ σ : B.H0, (σ : padicInertiaSubgroup p) ∈ H2 → ∀ v, (σ : padicInertiaSubgroup p) • (ψ v : ℂ_[p]) = ψ v := fun σ hσ v =>
    cyclotomicCongruenceSubgroupSucc_fix p n0 _ (h2n hσ) _ (by rw [← Units.val_pow_eq_pow_val, hn0 v, Units.val_one])
  have hKV : actionPreservesSubgroup p c.ρ H2 ⊤ := fun _ _ _ => by simp
  have hKψ : ∀ σ : B.H0, (σ : padicInertiaSubgroup p) ∈ H2 → ∀ v : (⊤ : Subgroup c.F), ∀ h : c.ρ σ (v : c.F) ∈ ⊤,
      (ψ ⟨c.ρ σ (v : c.F), h⟩ : ℂ_[p]) = (σ : padicInertiaSubgroup p) • (ψ v : ℂ_[p]) := by
    intro σ hσ v h
    have h2 : c.ρ σ v * (v : c.F)⁻¹ ∈ M := by simpa [ac] using hK σ (h2K hσ) v
    rw [hfix σ hσ v, show (⟨c.ρ σ (v : c.F), h⟩ : (⊤ : Subgroup c.F)) = ⟨_, Subgroup.mem_top
      (c.ρ σ v * (v : c.F)⁻¹)⟩ * v from Subtype.ext (by simp), map_mul, hψM _ h2, one_mul]
  have hKM : actionPreservesSubgroup p c.ρ H2 M := cl_keeps_mono p c.ρ h2K (OrderOneCase.tgt_keeps p c.ρ M K hK)
  have hKW : actionPreservesSubgroup p B.ρ H2 (M.map c.pr) := cl_keeps_mono p B.ρ h21 hH1K
  have hall : ∀ u : B.F, u ∈ (⊤ : Subgroup c.F).map c.pr := fun u => by
    obtain ⟨w, hw⟩ := c.pr_surjective₅ u
    exact ⟨w, trivial, hw⟩
  obtain ⟨e, fi, ks, hfW, hfE, hfli, hfspan⟩ := exists_eigenvector_basis_homPsiPart hNW χ (fun v hv => hχM v hv) B.ρ H1 H2 hdec
    (fun σ hσ => h21 hσ) (fun _ _ _ => iff_of_true (hall _) (hall _)) hKW (fun σ hσ v h => by
      obtain ⟨v, rfl⟩ := AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.DepthThreeHypothesesOverSubgroupAtEveryPrime.projToImage_surjective c ⊤ v
      rw [hχ, ← hKψ σ hσ v trivial, ← hχ]
      exact congrArg (fun t => (χ t : ℂ_[p])) (Subtype.ext (c.pr_eq σ v).symm))
  obtain ⟨hk, cB⟩ := isotypic_weights_zero_or_one_and_card_le_atEveryPrime hU (by simpa using hs 1) hVo hWn hWo hWV hNW
    (fun h => h1 (MonoidHom.ext fun v => by rw [← hχ, h]; rfl)) hχM hH2o (h2K.trans hK0) hKW fi ks hfW hfE hfli hfspan
  let gi : Fin e → M → ℂ_[p] := fun i v => fi i (AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.DepthThreeHypothesesOverSubgroupAtEveryPrime.projToImage c M v)
  have hgE : ∀ i, isCyclotomicEigenHom p c.ρ M H2 (ks i) (gi i) ∧ KillsInterCuspSubgroup M (gi i) := fun i =>
    eig_pull_atEveryPrime c (V := M) (U := M.map c.pr) (fun v hv => ⟨v, hv, rfl⟩) (hfE i)
  have hgI : ∀ i (v : (⊤ : Subgroup c.F)) (u : M), gi i ⟨v * u * (v : c.F)⁻¹, hNU v v.2 u u.2⟩ =
      (ψ v : ℂ_[p]) * gi i u := fun i v u => by
    rw [← hχ]
    refine Eq.trans ?_ ((hfW i).2 (AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.DepthThreeHypothesesOverSubgroupAtEveryPrime.projToImage c ⊤ v) (AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.DepthThreeHypothesesOverSubgroupAtEveryPrime.projToImage c M u))
    exact congrArg (fi i) (Subtype.ext (by simp [AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.DepthThreeHypothesesOverSubgroupAtEveryPrime.projToImage]))
  have cA := two_genus_le_card_spanning_add_two_atEveryPrime c hn hUo hNM hNU hψ (fun u => hψM _ u.2) gi fun h hh h0 => by
    obtain ⟨g, hg, he⟩ := AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.DepthThreeHypothesesOverSubgroupAtEveryPrime.exists_hom_descent_of_killsInterCuspSubgroup c hUo hh.1 h0
    obtain ⟨a, ha⟩ := hfspan g ⟨hg, fun v u => by
      obtain ⟨v, rfl⟩ := AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.DepthThreeHypothesesOverSubgroupAtEveryPrime.projToImage_surjective c ⊤ v
      obtain ⟨u, rfl⟩ := AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.DepthThreeHypothesesOverSubgroupAtEveryPrime.projToImage_surjective c M u
      rw [hχ, he, ← hh.2 v u, ← he]
      exact congrArg _ (Subtype.ext (by simp [AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.DepthThreeHypothesesOverSubgroupAtEveryPrime.projToImage]))⟩
    refine ⟨a, funext fun u => ?_⟩
    rw [← he, ← ha]
    simp only [Finset.sum_apply, Pi.smul_apply, gi]
  have hres := crossedHom_restriction_iso_psiPart p c.F ⊤ M le_top isOpen_univ hUo hNU ψ hψ fun u => hψM _ u.2
  choose φs hφZ hφU using fun i => hres.2 (gi i) (hgE i).1.1 (hgI i)
  obtain ⟨em, hem, hcard⟩ := exists_injective_selection_card_weight_one ks cA cB
  refine ⟨H2, hH2o, h2K.trans hK0, ⟨hKV, hKψ⟩, fun j => φs (em j), fun j => ks (em j),
    fun j => ⟨hφZ _, fun i => ?_, hk _⟩, fun a ha => ?_, fun σ hσ j => ?_, hcard⟩
  · exact (hφU (em j) ⟨c.x i, hNM (cusp_generator_mem_rad_atEveryPrime c i)⟩).trans ((hgE _).2 _ (cusp_generator_mem_rad_atEveryPrime c i))
  · have h0 := (hres.1 _ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hφZ _))).2 ha
    have hsum : ∑ j, a j • fi (em j) = 0 := by
      funext u
      obtain ⟨u, rfl⟩ := AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.DepthThreeHypothesesOverSubgroupAtEveryPrime.projToImage_surjective c M u
      have := h0 u
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hφU] at this
      simpa [Finset.sum_apply] using this
    exact funext (Fintype.linearIndependent_iff.mp (hfli.comp em hem) a hsum)
  · exact tw_B le_top isOpen_univ hUo ψ c.ρ σ (ks (em j)) (hKV σ hσ) (hKM σ hσ)
      (hKψ σ hσ) (hfix σ hσ) (hφZ (em j)) (fun u h => by
        beta_reduce
        rw [hφU (em j) ⟨_, h⟩, hφU (em j) u]
        exact (hgE (em j)).1.2 σ hσ u h)

end

end AbsoluteGrothendieck.InnerNilpotentPart.TwistedClasses
