import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.CuspidalHomomorphisms.GenusCount
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.CrossedHomExistence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightsAtCusps.IsotypicProjection

namespace AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.DepthThreeHypothesesOverSubgroup
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorOnFunctions
open AbsoluteGrothendieck.SenSplittingMarkedGroup.CleanQuotientHodgeTate AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 AbsoluteGrothendieck.ClosedSurfaceGroupGalois.ModuleJets Topology
noncomputable section
open Module AbsoluteGrothendieck.FreeProPHodgeTateWeights.CrossedHomWeights
variable {p : ℕ} [Fact p.Prime] {B : Base p} (c : Cap p B)

theorem rank_le_succ_of_span_homPsiPart {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] {V M : Subgroup F} (hMV : M ≤ V) (hVo : IsOpen (V : Set F))
    (hMo : IsOpen (M : Set F)) (hN : ∀ v ∈ V, ∀ u ∈ M, v * u * v⁻¹ ∈ M) {ψ : V →* ℂ_[p]ˣ}
    (hψ : IsPPowerOrderChar p V ψ) (hψM : ∀ u : M, ψ ⟨u, hMV u.2⟩ = 1) {d : ℕ} {b : Fin d → V}
    (hb : IsFreeProPBasis p V d b) {e : ℕ} (f : Fin e → M → ℂ_[p])
    (hsp : ∀ h ∈ homPsiPart p hN ψ, ∃ a : Fin e → ℂ_[p], ∑ i, a i • f i = h) : d ≤ e + 1 := by
  classical
  have hres := crossedHom_restriction_iso_psiPart p F V M hMV hVo hMo hN ψ hψ hψM
  choose Φ hZ hΦ using fun j : Fin d => AbsoluteGrothendieck.FreeProPHodgeTateWeights.RootsOfUnityAffineGroup₂.cross_exists hb ψ hψ (Pi.single j 1)
  have hli : LinearIndependent ℂ_[p] Φ := by
    rw [Fintype.linearIndependent_iff]
    intro a ha j
    simpa [hΦ, Pi.single_apply] using congrFun ha (b j)
  let t : M → V := fun u => ⟨u, hMV u.2⟩
  let L := Fintype.linearCombination ℂ_[p] Φ
  have hL : ∀ a, L a ∈ crossedHomSubmodule p V ψ := fun a => by
    rw [Fintype.linearCombination_apply]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hZ l)
  let R := (LinearMap.funLeft ℂ_[p] ℂ_[p] t).comp L
  have hran : LinearMap.range R ≤ Submodule.span ℂ_[p] (Set.range f) := by
    rintro _ ⟨a, rfl⟩
    refine (Submodule.mem_span_range_iff_exists_fun _).2 (hsp _ ⟨⟨(hL a).1.comp
      (Continuous.subtype_mk continuous_subtype_val _), fun u v => ?_⟩, fun v u => ?_⟩)
    · have := (hL a).2 (t u) (t v)
      rwa [hψM, Units.val_one, one_mul] at this
    · exact AbsoluteGrothendieck.CrossedProductTowers.WeightsAtCusps.crossedHom_conj_of_char_eq_one₃ (hL a) v (t u) (hψM u)
  have hker : (LinearMap.ker R).map L ≤ coboundarySubmodule p V ψ := by
    rintro _ ⟨a, ha, rfl⟩
    exact (hres.1 _ (hL a)).1 fun u => congrFun ha u
  have : FiniteDimensional ℂ_[p] (coboundarySubmodule p V ψ) := FiniteDimensional.span_singleton _ _
  have : FiniteDimensional ℂ_[p] (Submodule.span ℂ_[p] (Set.range f)) :=
    FiniteDimensional.span_of_finite _ (Set.finite_range _)
  have h1 := (Submodule.finrank_mono hker).trans (finrank_span_le_card _)
  have h2 := (Submodule.finrank_mono hran).trans (finrank_range_le_card f)
  rw [← (Submodule.equivMapOfInjective L hli.fintypeLinearCombination_injective _).finrank_eq] at h1
  have h3 := LinearMap.finrank_range_add_finrank_ker R
  simp only [finrank_fintype_fun_eq_card, Fintype.card_fin, Set.toFinset_singleton, Finset.card_singleton] at h1 h2 h3
  omega

theorem exists_twisted_weightOne_classes {s : ℤ → ℕ} (hU : SenWeightsSurfaceGroups.Unif p B.ρ s) (hW : HomologyHodgeTateZeroOne p c.ρ) {V : Subgroup c.F} (hVo : IsOpen (V : Set c.F))
    {ψ : V →* ℂ_[p]ˣ} (hψ : IsPPowerOrderChar p V ψ) (h1 : ψ ≠ 1) (hN : ClosedSurfaceGroupGalois.Up.L0.Rad c.x ≤ characterKerInAmbient V ψ)
    {d : ℕ} {b : Fin d → V} (hb : IsFreeProPBasis p V d b) {R : ℕ} (hR : R + (V.map c.pr).index * s 0 + 1 ≤ d) :
    ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ B.H0 ∧ PreservesSubgroupChar p c.ρ H V ψ ∧
      ∃ φ : Fin R → V → ℂ_[p], (∀ j, φ j ∈ crossedHomSubmodule p V ψ) ∧
        (∀ a : Fin R → ℂ_[p], (∑ j, a j • φ j) ∈ coboundarySubmodule p V ψ → a = 0) ∧
        ∀ σ : B.H0, (σ : padicInertiaSubgroup p) ∈ H → ∀ j, twistedEquivarianceDefect p c.ρ V σ 1 (φ j) ∈ coboundarySubmodule p V ψ := by
  classical
  obtain ⟨hlc, n0, hn0⟩ := id hψ
  obtain ⟨M, hMn, hMo, hNM, hMU⟩ : ∃ M : Subgroup c.F, M.Normal ∧ IsOpen (M : Set c.F) ∧
      ClosedSurfaceGroupGalois.Up.L0.Rad c.x ≤ M ∧ M ≤ characterKerInAmbient V ψ := by
    have hUo := characterKerInAmbient_open hVo hlc
    have : Finite (c.F ⧸ characterKerInAmbient V ψ) := Subgroup.quotient_finite_of_isOpen _ hUo
    have : (characterKerInAmbient V ψ).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    have : (ClosedSurfaceGroupGalois.Up.L0.Rad c.x).Normal := (instCpCapGroup p c).nrm
    exact ⟨_, inferInstance, Subgroup.isOpen_of_isClosed_of_finiteIndex _
      (Subgroup.normalCore_isClosed _ (Subgroup.isClosed_of_isOpen _ hUo)),
      Subgroup.normal_le_normalCore.2 hN, Subgroup.normalCore_le _⟩
  have hMV : M ≤ V := hMU.trans (characterKerInAmbient_le V ψ)
  have hψM : ∀ v : V, (v : c.F) ∈ M → ψ v = 1 := fun v hv => (characterKerInAmbient_mem V ψ v).1 (hMU hv)
  have hNU : ∀ v ∈ V, ∀ u ∈ M, v * u * v⁻¹ ∈ M := fun v _ u hu => hMn.conj_mem u hu v
  have : CompactSpace V := isCompact_iff_compactSpace.mp (V.isClosed_of_isOpen hVo).isCompact
  have : Finite (V ⧸ M.subgroupOf V) := Subgroup.quotient_finite_of_isOpen _ (hMo.preimage continuous_subtype_val)
  let _ : Fintype (V ⧸ M.subgroupOf V) := Fintype.ofFinite _
  have : FiniteDimensional ℂ_[p] (continuousHomSubmodule p M) :=
    (show continuousHomSubmodule p M = ContinuousPadicComplexHoms p M from Submodule.ext fun _ => Iff.rfl) ▸ finiteDimensional_homs_of_isOpen c hMo
  obtain ⟨K, hKo, hK0, hK⟩ := OrderOneCase.tgt_grp p c.ρ c.hyp.1.2.2.2.2.1 c.hyp.1.2.1 M hMo
  obtain ⟨H1, hH1o, -, hH1K, hdec⟩ := hW M hMn hMo hNM
  obtain ⟨H2, hH2o, h2K, h21, h2n⟩ : ∃ H2 : Subgroup (padicInertiaSubgroup p), IsOpen (H2 : Set (padicInertiaSubgroup p)) ∧ H2 ≤ K ∧ H2 ≤ H1 ∧
      H2 ≤ cyclotomicCongruenceSubgroupSucc p n0 := ⟨K ⊓ H1 ⊓ cyclotomicCongruenceSubgroupSucc p n0, FiniteFunctionAlgebra.alg_open_inf p (FiniteFunctionAlgebra.alg_open_inf p hKo hH1o)
        (cyclotomicCongruenceSubgroupSucc_open p n0), inf_le_left.trans inf_le_left, inf_le_left.trans inf_le_right, inf_le_right⟩
  have hfix : ∀ σ : B.H0, (σ : padicInertiaSubgroup p) ∈ H2 → ∀ v : V, (σ : padicInertiaSubgroup p) • (ψ v : ℂ_[p]) = ψ v := fun σ hσ v =>
    cyclotomicCongruenceSubgroupSucc_fix p n0 _ (h2n hσ) _ (by rw [← Units.val_pow_eq_pow_val, hn0 v, Units.val_one])
  have hKV : actionPreservesSubgroup p c.ρ H2 V := OrderOneCase.tgt_keeps p c.ρ V H2 fun σ hσ y => hMV (hK σ (h2K hσ) y)
  have hKψ : ∀ σ : B.H0, (σ : padicInertiaSubgroup p) ∈ H2 → ∀ v : V, ∀ h : c.ρ σ (v : c.F) ∈ V,
      (ψ ⟨c.ρ σ (v : c.F), h⟩ : ℂ_[p]) = (σ : padicInertiaSubgroup p) • (ψ v : ℂ_[p]) := by
    intro σ hσ v h
    have h2 : c.ρ σ v * (v : c.F)⁻¹ ∈ M := by simpa [ac] using hK σ (h2K hσ) v
    rw [hfix σ hσ v, show (⟨c.ρ σ (v : c.F), h⟩ : V) = ⟨_, hMV h2⟩ * v from Subtype.ext (by simp), map_mul,
      hψM _ h2, one_mul]
  have hKM : actionPreservesSubgroup p c.ρ H2 M := cl_keeps_mono p c.ρ h21 hH1K
  obtain ⟨e, fi, ks, hfW, hfE, hfli, hfspan⟩ := exists_eigenvector_basis_homPsiPart hNU ψ (fun v hv => hψM v hv) c.ρ H1 H2
    (fun φ hφ => by
      obtain ⟨n, a, g, k, h3, h4⟩ := hdec φ hφ
      exact ⟨n, a, g, k, fun i => (h3 i).2, h4⟩) (fun σ hσ => h21 hσ) hKV hKM hKψ
  have hres := crossedHom_restriction_iso_psiPart p c.F V M hMV hVo hMo hNU ψ hψ fun u => hψM _ u.2
  choose φs hφZ hφU using fun i => hres.2 (fi i) (hfW i).1 (hfW i).2
  have cA := rank_le_succ_of_span_homPsiPart hMV hVo hMo hNU hψ (fun u => hψM _ u.2) hb fi hfspan
  have cB := card_le_index_mul_of_linearIndependent c hU hVo hMn hMo hNM hMV h1 hψM hH2o (h2K.trans hK0) hKM
    (fun i : {i // ¬ ks i = 1} => fi i) (fun i => ks i) (fun i => i.2) (fun i => hfE i) (fun i => (hfW i).2)
    (hfli.comp _ Subtype.val_injective)
  have cC := Fintype.card_subtype_compl fun i => ks i = 1
  have cD := Fintype.card_subtype_le fun i => ks i = 1
  rw [Fintype.card_fin] at cC cD
  obtain ⟨em⟩ : Nonempty (Fin R ↪ {i // ks i = 1}) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; omega)
  refine ⟨H2, hH2o, h2K.trans hK0, ⟨hKV, hKψ⟩, fun j => φs (em j), fun j => hφZ _, fun a ha => ?_,
    fun σ hσ j => ?_⟩
  · have h0 := (hres.1 _ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hφZ _))).2 ha
    have hsum : ∑ j, a j • fi (em j) = 0 := by
      funext u
      have := h0 u
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hφU] at this
      simpa [Finset.sum_apply] using this
    exact funext (Fintype.linearIndependent_iff.mp (hfli.comp (fun j => ((em j : {i // ks i = 1}) : Fin e))
      (Subtype.val_injective.comp em.injective)) a hsum)
  · have := tw_B hMV hVo hMo ψ c.ρ σ (ks (em j)) (hKV σ hσ) (hKM σ hσ)
      (hKψ σ hσ) (hfix σ hσ) (hφZ (em j)) (fun u h => by
        rw [hφU (em j) ⟨_, h⟩, hφU (em j) u]
        exact (hfE (em j)).2 σ hσ u h)
    rwa [(em j).2] at this

end
end AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.DepthThreeHypothesesOverSubgroup
