import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.TorsionPointWeights.WeightBasis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.CharacterKernel

namespace AbsoluteGrothendieck.WeightTowerSplitting.TorsionPointWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.WeightTowerSplitting.ChainComplexLemmas Matrix
open AbsoluteGrothendieck.DeterminantFactorization (ev Tor lin)
open AbsoluteGrothendieck.UniformWeightSurfaceGroups (inv)
open AbsoluteGrothendieck.L0 (chi)
open scoped MvPowerSeries.WithPiTopology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {W : Subgroup F} {g h : ℕ} {s : ProPSurfaceGroupDuality.Gen g 0 → W} {ab : F → Fin h → ℤ_[p]}
  {ψ : W →* (padicIntMvPowerSeries p h)ˣ} {ζ : Fin h → ℂ_[p]}
variable {N : Subgroup F} {χ : W →* ℂ_[p]ˣ} {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F} {act : OpenInertiaAction p h}

theorem weights_at_torsion_point (D : FloorTorsionPointCharacter N s ab ψ ζ χ) (hG : SenOperatorClosedSurface.GalHypS p H0 F ρ) {t : ℤ → ℕ} (hT : SenWeightsSurfaceGroups.Unif p ρ t)
    (hP : Pair p ρ W act ab)
    {U : padicInertiaSubgroup p → Matrix (Fin (Fintype.card (ProPSurfaceGroupDuality.Gen g 0))) (Fin (Fintype.card (ProPSurfaceGroupDuality.Gen g 0))) (padicIntMvPowerSeries p h)}
    (hU : ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ act.G → ∀ (y y' : W) k, (y' : F) = ρ σ y → IsChainOf₂ p s ψ y k →
      IsChainOf₂ p s ψ y' (auxiliaryActionDatum p act U σ k))
    {M : Subgroup F} (hMW : M ≤ W) (hMo : IsOpen (M : Set F)) (hMn : ∀ v ∈ W, ∀ u ∈ M, v * u * v⁻¹ ∈ M)
    (hχM : ∀ u : M, χ ⟨u, hMW u.2⟩ = 1) (hNM : N ≤ M) {HN : Subgroup (padicInertiaSubgroup p)}
    (hNo : IsOpen (HN : Set (padicInertiaSubgroup p))) (hNK : actionPreservesSubgroup p ρ HN N)
    (h1 : ∀ f ∈ HomsOfWeight₂ p ρ M 1, ∀ y : M, (y : F) ∈ N → f y = 0)
    (hneg : ∀ (k : ℤ) (f : M → ℂ_[p]), k < 0 → f ∈ HomsOfWeight₂ p ρ M k → (∀ u : M, (u : F) ∈ N → f u = 0) → f = 0) :
    (al p s ab ψ N).HasWeightBasisAt act U (fun k => W.index * t k) ζ := by
  classical
  obtain ⟨m, f, k, I, hf, li, sp, hI⟩ := exists_weight_basis_isotypic_forms D hG hP hMW hMo hNo hNK
  have hfE : ∀ i, f i ∈ isotypicFormsAsFunctions M W χ := fun i => sp ▸ Submodule.subset_span ⟨i, rfl⟩
  choose φ hφ hr using fun i => exists_isCoc_restriction_eq D hMW hMo hMn hχM (hfE i)
  obtain rfl : f = fun i => restrictFunToSubgroup hMW (φ i) := funext fun i => (hr i).symm
  have h0 : ProPSurfaceGroupDuality.IsCoc χ (0 : W → ℂ_[p]) := (crossedHomSubmodule p W χ).zero_mem
  have hE : ∀ i, (al p s ab ψ N).EigR act U ζ (k i) (generatorValueRow s (φ i)) := fun i =>
    (generatorValueRow_weight_iff_restrict_weight D hG.2.2.2.2.1 hG.2.2.2.2.2 hP hU hMW hMo hMn hχM (hφ i) (k i)).2 (hf i)
  have hli : ∀ c : Fin m → ℂ_[p], (∃ e : ℂ_[p], generatorValueRow s (0 : W → ℂ_[p]) = ∑ i, c i • generatorValueRow s (φ i) +
      e • generatorValueRow s fun v => (χ v : ℂ_[p]) - 1) → c = 0 := fun c hc =>
    funext (Fintype.linearIndependent_iff.1 li c ((restriction_eq_sum_iff_row_eq_sum_add D hMW hMo hMn hχM hφ h0 c).2 hc).symm)
  have hsp : ∀ φ', ProPSurfaceGroupDuality.IsCoc χ φ' → ∃ (c : Fin m → ℂ_[p]) (e : ℂ_[p]), generatorValueRow s φ' = ∑ i, c i • generatorValueRow s (φ i) +
      e • generatorValueRow s fun v => (χ v : ℂ_[p]) - 1 := fun φ' hφ' => by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (sp.symm ▸ restriction_mem_E_of_isCoc hMW hχM hφ')
    exact ⟨c, (restriction_eq_sum_iff_row_eq_sum_add D hMW hMo hMn hχM hφ hφ' c).1 hc.symm⟩
  refine ⟨m, fun i => generatorValueRow s (φ i), k, I, hE, fun c e hc => hli c ⟨-e, ?_⟩, fun x hx => ?_, fun w => ?_,
    fun x => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rw [dz_eq_row_character_sub_one D] at hc
    exact ((congrArg (· + (-e) • generatorValueRow s fun v => (χ v : ℂ_[p]) - 1) hc).trans (by
      rw [neg_smul]; exact add_neg_cancel _)).symm
  · obtain ⟨φ', hφ', rfl⟩ := (dotProduct_relation_eq_zero_iff_generatorValueRow D x).1 hx
    rw [dz_eq_row_character_sub_one D]
    exact hsp φ' hφ'
  · have : Finite (F ⧸ M) := Subgroup.quotient_finite_of_isOpen M hMo
    have : M.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    have ho : IsOpen (M.normalCore : Set F) :=
      Subgroup.isOpen_of_isClosed_of_finiteIndex _ (M.normalCore_isClosed (M.isClosed_of_isOpen hMo))
    have hn : M.normalCore.Normal := Subgroup.normalCore_normal M
    have hle : M.normalCore ≤ W := M.normalCore_le.trans hMW
    have hn' : ∀ v ∈ W, ∀ u ∈ M.normalCore, v * u * v⁻¹ ∈ M.normalCore := fun v _ u hu => hn.conj_mem u hu v
    have hχ' : ∀ u : M.normalCore, χ ⟨u, hle u.2⟩ = 1 := fun u => hχM ⟨u, M.normalCore_le u.2⟩
    have := card_weights_eq_index_mul_add D hG hT hle ho hn hχ' hφ (k := k)
      (fun i => (generatorValueRow_weight_iff_restrict_weight D hG.2.2.2.2.1 hG.2.2.2.2.2 hP hU hle ho hn' hχ' (hφ i) (k i)).1 (hE i))
      (Fintype.linearIndependent_iff.2 fun c hc =>
        congrFun (hli c ((restriction_eq_sum_iff_row_eq_sum_add D hle ho hn' hχ' hφ h0 c).1 hc.symm)))
      (fun φ' hφ' => by
        obtain ⟨c, hc⟩ := hsp φ' hφ'
        exact ⟨c, (restriction_eq_sum_iff_row_eq_sum_add D hle ho hn' hχ' hφ hφ' c).2 hc⟩) w
    convert this
    exact Iff.rfl
  · refine (dotProduct_Jz_eq_zero_iff_exists_isCoc D x).trans ?_
    rw [dz_eq_row_character_sub_one D]
    constructor
    · rintro ⟨φ', hφ', rfl, hk⟩
      obtain ⟨c, hc, hc'⟩ := (mem_span_image_iff_exists_supported_coeffs _ I _).1 ((hI _).2 ⟨restriction_mem_E_of_isCoc hMW hχM hφ', fun u hu => hk _ hu⟩)
      obtain ⟨e, he⟩ := (restriction_eq_sum_iff_row_eq_sum_add D hMW hMo hMn hχM hφ hφ' c).1 hc'
      exact ⟨c, e, hc, he⟩
    · rintro ⟨c, e, hc, he⟩
      have hφ' : ProPSurfaceGroupDuality.IsCoc χ (∑ i, c i • φ i + e • fun v => (χ v : ℂ_[p]) - 1) := (crossedHomSubmodule p W χ).add_mem
        (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hφ i))
        ((crossedHomSubmodule p W χ).smul_mem e (isCocycle_character_sub_one D.chr D.tor.choose_spec χ D.chi))
      have e1 : generatorValueRow s (∑ i, c i • φ i + e • fun v => (χ v : ℂ_[p]) - 1) = ∑ i, c i • generatorValueRow s (φ i) +
          e • generatorValueRow s fun v => (χ v : ℂ_[p]) - 1 := by
        funext r
        simp [generatorValueRow, Finset.sum_apply]
      refine ⟨_, hφ', he.trans e1.symm, fun y hy => ?_⟩
      exact ((hI _).1 ((mem_span_image_iff_exists_supported_coeffs _ I _).2 ⟨c, hc, (restriction_eq_sum_iff_row_eq_sum_add D hMW hMo hMn hχM hφ hφ' c).2 ⟨e, e1⟩⟩)).2
        ⟨y, hNM hy⟩ hy
  · by_contra hn
    exact li.notMem_span_image (s := (I : Set (Fin m))) hn ((hI _).2 ⟨hfE i, h1 _ (hi ▸ hf i)⟩)
  · by_contra hn
    exact li.ne_zero i (hneg _ _ (not_le.1 hn) (hf i) ((hI _).1 (Submodule.subset_span ⟨i, hi, rfl⟩)).2)

variable (p) in
theorem torsionPointWeights_of_tower_of_duality : UniformWeightSurfaceGroups.SubAuxiliaryStatement p → UniformWeightSurfaceGroups.TowerProperty p → FloorSatisfiesDuality p → TorsionPointWeightsExist p := by
  intro _ hTow hOk H0 F _ _ _ _ _ _ ρ g a b t hyp hNN V W hVo hWo hNW hWV g' s h act ab ψ U h2 hS hP hC hab hU
  have hG := hyp.1
  obtain ⟨-, -, ⟨HN, hNo, -, hNK⟩, hT⟩ := hTow H0 F ρ g a b t hyp V hVo
  obtain ⟨ho, hch⟩ := hOk F W (T0.TowerIntersection p ρ V) g' h s ab ψ hG.2.2.1 hWo hS hC fun y _ hy => hab y hy
  have hD : ∀ ζ, Tor p ζ → ∃ χ, FloorTorsionPointCharacter (T0.TowerIntersection p ρ V) s ab ψ ζ χ := fun ζ hζ =>
    (exists_character_eq_eval_at_torsion_point ψ hζ).imp fun χ hχ => ⟨hWo, proP_of_isOpen_subgroup₂ hG.2.2.1 hWo, hS, hC, ho, hch, h2, hζ, hχ⟩
  refine ⟨fun ζ hζ => ?_, fun k x => ?_⟩
  · obtain ⟨χ, D⟩ := hD ζ hζ
    have hMo := CrossedHomWeights.characterKerInAmbient_open hWo (isPPowerOrderChar_of_eval_torsion_point hC hζ.choose_spec χ D.chi).1
    have hNM : T0.TowerIntersection p ρ V ≤ CrossedHomWeights.characterKerInAmbient W χ := fun y hy => (CrossedHomWeights.characterKerInAmbient_mem W χ ⟨y, hNW hy⟩).2 (Units.ext (by
      rw [D.chi, hC.2.2, hab y hy, ap_th_grp, (DeterminantFactorization.w64_GR p h).1]
      exact (torsionEvalHom_apply (h := h) hζ 1).symm.trans (map_one _)))
    exact weights_at_torsion_point D hG hyp.2.2.2 hP hU (CrossedHomWeights.characterKerInAmbient_le W χ) hMo (CrossedHomWeights.characterKerInAmbient_normal W χ)
      (fun u => (CrossedHomWeights.characterKerInAmbient_mem W χ _).1 u.2) hNM hNo hNK (hT _ hMo hNM).2.2.2
      (hNN V _ hVo hMo hNM ((CrossedHomWeights.characterKerInAmbient_le W χ).trans hWV))
  · obtain ⟨χ, D⟩ := hD 1 ap_tor_one
    obtain rfl : χ = 1 := (character_eq_one_iff_point_eq_one hC ap_tor_one χ D.chi).2 rfl
    have key := fun φ hφ => generatorValueRow_weight_iff_restrict_weight D hG.2.2.2.2.1 hG.2.2.2.2.2 hP hU le_rfl hWo
      (fun v hv u hu => W.mul_mem (W.mul_mem hv hu) (W.inv_mem hv)) (fun _ => rfl) (φ := φ) hφ k
    constructor
    · intro hx
      obtain ⟨φ, hφ, rfl⟩ := (dotProduct_relation_eq_zero_iff_generatorValueRow D x).1 hx.1
      exact ⟨φ, (key φ hφ).1 hx, rfl⟩
    · rintro ⟨φ, hφ, rfl⟩
      have h1 := hφ.choose_spec.2.2.1
      exact (key φ ⟨h1.1, fun v w => by simpa using h1.2 v w⟩).2 hφ

end
end AbsoluteGrothendieck.WeightTowerSplitting.TorsionPointWeights
