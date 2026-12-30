import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.CuspidalHomomorphisms.VanishingOnCusps
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.DemushkinWeights.WeightOrthogonality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.WeightOneMultiplicity.LowerBound

namespace AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.DepthThreeHypothesesOverSubgroup
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorOnFunctions
open AbsoluteGrothendieck.SenSplittingMarkedGroup.CleanQuotientHodgeTate AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 AbsoluteGrothendieck.ClosedSurfaceGroupGalois.ModuleJets Topology
noncomputable section
open Module AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.WeightOneMultiplicity₂
variable {p : ℕ} [Fact p.Prime] {B : Base p} (c : Cap p B)

theorem index_mul_add_one_le_genus {s : ℤ → ℕ} (hU : SenWeightsSurfaceGroups.Unif p B.ρ s) (hs : s 1 = s 0) {V : Subgroup c.F} (hVn : V.Normal)
    (hVo : IsOpen (V : Set c.F)) {g m : ℕ} {α β : Fin g → V} {y : Fin (m + 1) → V} (hM : MarkSys p α β y)
    (hy : ∀ i, (y i : c.F) ∈ ClosedSurfaceGroupGalois.Up.L0.Rad c.x) : (V.map c.pr).index * s 0 + 1 ≤ g := by
  have hWo := isOpen_map_proj c hVo
  have : CompactSpace V := isCompact_iff_compactSpace.mp (V.isClosed_of_isOpen hVo).isCompact
  have := AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceSenOperatorExistence.th_fd B.ρ B.hyp.1 _ hWo
  obtain ⟨Th, hTh, -⟩ := AbsoluteGrothendieck.UniformWeights.DemushkinWeights.exists_sen_eigenspace_eq_span_homsOfWeight B.hyp.1 _ hWo
  have hc := hU _ _ hWo hWo (hVn.map _ c.pr_surjective₅) le_rfl 1 (fun _ _ => rfl) Th hTh
  have h0 := hc 0
  have h1 := hc 1
  simp only [if_true, zero_ne_one, one_ne_zero, if_false, add_zero, zero_add, hs] at h0 h1
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq
    (End.eigenspace Th ((0 : ℤ) : ℂ_[p]) ⊓ Iso p (V.map c.pr) (V.map c.pr) 1)
    (End.eigenspace Th ((1 : ℤ) : ℂ_[p]) ⊓ Iso p (V.map c.pr) (V.map c.pr) 1)
  have h3 : (End.eigenspace Th ((0 : ℤ) : ℂ_[p]) ⊓ Iso p (V.map c.pr) (V.map c.pr) 1) ⊓
      (End.eigenspace Th ((1 : ℤ) : ℂ_[p]) ⊓ Iso p (V.map c.pr) (V.map c.pr) 1) = ⊥ := by
    rw [eq_bot_iff]
    rintro f ⟨⟨a, -⟩, b, -⟩
    have a' := End.mem_eigenspace_iff.1 a
    have b' := End.mem_eigenspace_iff.1 b
    rw [a', Int.cast_zero, Int.cast_one, zero_smul, one_smul] at b'
    exact b'.symm
  rw [h3, finrank_bot, h0, h1] at h2
  let L : ContinuousPadicComplexHoms p (V.map c.pr) →ₗ[ℂ_[p]] (Fin g ⊕ Fin g → ℂ_[p]) :=
    { toFun := fun f j => (f : V.map c.pr → ℂ_[p]) (projToImage c V (iso0_gen α β y (.inl j) : (⊤ : Subgroup V)))
      map_add' := fun f g => rfl
      map_smul' := fun c f => rfl }
  have hL : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    have h4 := markSys_hom_eq_zero_of_generators p hM (φ := fun v => (f : V.map c.pr → ℂ_[p]) (projToImage c V (v : V)))
      ⟨f.2.1.comp ((c.pr_cont.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _),
        fun u v => by
          rw [← f.2.2]; exact congrArg _ (Subtype.ext (map_mul c.pr _ _))⟩ fun j => by
      rcases j with j | j
      · exact congrFun hf j
      · rw [← cl_hom_one p f.2]; exact congrArg _ (Subtype.ext ((c.pr_ker _).2 (hy _)))
    refine Subtype.ext (funext fun u => ?_)
    obtain ⟨v, rfl⟩ := projToImage_surjective c V u
    exact congrFun h4 (iso0_t v)
  have h5 := LinearMap.finrank_le_finrank_of_injective hL
  rw [finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin] at h5
  have h6 := Submodule.finrank_le ((End.eigenspace Th ((0 : ℤ) : ℂ_[p]) ⊓ Iso p (V.map c.pr) (V.map c.pr) 1) ⊔
    (End.eigenspace Th ((1 : ℤ) : ℂ_[p]) ⊓ Iso p (V.map c.pr) (V.map c.pr) 1))
  omega

theorem card_le_index_mul_of_linearIndependent {s : ℤ → ℕ} (hU : SenWeightsSurfaceGroups.Unif p B.ρ s) {V M : Subgroup c.F} (hVo : IsOpen (V : Set c.F))
    (hMn : M.Normal) (hMo : IsOpen (M : Set c.F)) (hN : ClosedSurfaceGroupGalois.Up.L0.Rad c.x ≤ M) (hMV : M ≤ V)
    {ψ : V →* ℂ_[p]ˣ} (h1 : ψ ≠ 1) (hψ : ∀ v : V, (v : c.F) ∈ M → ψ v = 1) {H : Subgroup (padicInertiaSubgroup p)}
    (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (hH0 : H ≤ B.H0) (hK : actionPreservesSubgroup p c.ρ H M) {ι : Type} [Fintype ι]
    (f : ι → M → ℂ_[p]) (k : ι → ℤ) (hk : ∀ i, k i ≠ 1) (hf : ∀ i, isCyclotomicEigenHom p c.ρ M H (k i) (f i))
    (hI : ∀ i (v : V) (u : M), f i ⟨v * u * (v : c.F)⁻¹, hMn.conj_mem _ u.2 _⟩ = (ψ v : ℂ_[p]) * f i u)
    (li : LinearIndependent ℂ_[p] f) : Fintype.card ι ≤ (V.map c.pr).index * s 0 := by
  have hWo := isOpen_map_proj c hMo
  have := AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceSenOperatorExistence.th_fd B.ρ B.hyp.1 _ hWo
  obtain ⟨Th, hTh, -⟩ := AbsoluteGrothendieck.UniformWeights.DemushkinWeights.exists_sen_eigenspace_eq_span_homsOfWeight B.hyp.1 _ hWo
  obtain ⟨K, hKo, -, hKK, -⟩ := B.hyp.1.2.2.2.2.2 _ hWo
  obtain ⟨χ, hχ⟩ := exists_character_descent_projToImage c V ψ fun r hr => hψ r (hN hr)
  have hc := hU _ _ (isOpen_map_proj c hVo) hWo (hMn.map _ c.pr_surjective₅) (Subgroup.map_mono hMV) χ (by
    rintro u ⟨w, hw, e⟩
    rw [show u = projToImage c V ⟨w, hMV hw⟩ from Subtype.ext e.symm, hχ]
    exact hψ _ hw) Th hTh 0
  rw [if_neg (fun h => h1 (MonoidHom.ext fun v => by rw [← hχ, h]; rfl)), add_zero] at hc
  have hkl := fun i => killsInterCuspSubgroup_of_weight_ne_one c hMn hMo hN hH hH0 (hf i) (hk i)
  have hk0 : ∀ i, k i = 0 := fun i =>
    (weightsZeroOne_punctured c M H _ _ hMo hH hH0 (li.ne_zero i) (hf i) (hkl i)).resolve_right (hk i)
  choose g hg he using fun i => exists_hom_descent_of_killsInterCuspSubgroup c hMo (hf i).1 (hkl i)
  let g' : ι → ContinuousPadicComplexHoms p (M.map c.pr) := fun i => ⟨g i, hg i⟩
  have li' : LinearIndependent ℂ_[p] g' := by
    refine LinearIndependent.of_comp ((LinearMap.funLeft ℂ_[p] ℂ_[p] (projToImage c M)).comp (ContinuousPadicComplexHoms p _).subtype) ?_
    convert li using 1
    exact funext fun i => funext (he i)
  rw [← hc, ← finrank_span_eq_card li']
  refine Submodule.finrank_mono (Submodule.span_le.2 ?_)
  rintro _ ⟨i, rfl⟩
  refine ⟨End.mem_eigenspace_iff.2 (hTh (H ⊓ K) 0 _ (FiniteFunctionAlgebra.alg_open_inf p hH hKo) (inf_le_left.trans hH0)
    (cl_keeps_mono p B.ρ inf_le_right hKK)
    (cl_eig_mono p B.ρ inf_le_left (eig_desc c hK (hk0 i ▸ hf i) (hg i) (he i)))), fun v a b hab => ?_⟩
  obtain ⟨v, rfl⟩ := projToImage_surjective c V v
  obtain ⟨a, rfl⟩ := projToImage_surjective c M a
  show g i b = _ * g i _
  rw [hχ, he, ← hI, ← he]
  exact congrArg _ (Subtype.ext (by rw [hab]; simp [projToImage]))

end
end AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.DepthThreeHypothesesOverSubgroup
