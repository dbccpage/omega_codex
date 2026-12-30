import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.MarkedCurves.LiftLimits
import Gln.AnabelianGeometry.Foundations.Valuations.DecompositionGroup.FrobeniusInertiaGenerate

noncomputable section

namespace PadicSections
namespace G
namespace DecompositionLiftClosed

open B HR FrobeniusDatumAction GaloisActionValuationRings DecompositionLiftGroup UltrafilterLiftLimits FamCut Filter Topology

variable {p l n g : ℕ} {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* HE.GK K} {c : Fin n → π.ker} {u : ValuationSubring (HE.Cl K)}
  {D : Dat p l n g π c u} {tr : ∀ h : HE.GK K, HE.act h u = u → D.L ≃+* D.L}

theorem closed [CompactSpace E] [T2Space E] (htr : IsDecompositionActionOnCurve D tr) (hπ : Continuous π) :
    IsClosed (LiftableDecompositionSubgroup htr : Set (HE.GK K)) := by
  classical
  rw [← closure_subset_iff_isClosed]
  intro g₀ hg
  obtain ⟨U, hG, hU⟩ := mem_closure_iff_ultrafilter.1 hg
  set G := LiftableDecompositionSubgroup htr
  let ψf : HE.GK K → TT D ≃+* TT D := fun h =>
    if hh : h ∈ G then Classical.choose (Classical.choose_spec hh) else RingEquiv.refl _
  let ef : HE.GK K → E := fun h =>
    if hh : h ∈ G then Classical.choose (Classical.choose_spec (Classical.choose_spec hh)).2 else 1
  have spec : ∀ h (hh : h ∈ G), ∃ hi, LOk D tr h hi (ψf h) ∧ LiesOverAndIntertwines D h (ψf h) (ef h) := by
    intro h hh
    simp only [ψf, ef, dif_pos hh]
    exact ⟨Classical.choose hh, (Classical.choose_spec (Classical.choose_spec hh)).1,
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hh)).2⟩
  have hU' : Tendsto id (U : Filter (HE.GK K)) (𝓝 g₀) := hU
  have hGev : ∀ᶠ h in (U : Filter (HE.GK K)), h ∈ G := hG
  have hh₀ : HE.act g₀ u = u := act_closed (h := id) hU' (by
    filter_upwards [hGev] with h hh
    obtain ⟨hi, -⟩ := spec h hh
    exact hi)
  obtain ⟨ψ₀, hψ₀⟩ := psi_lim htr U hh₀ hU' ψf (by
    filter_upwards [hGev] with h hh
    obtain ⟨hi, h1, -⟩ := spec h hh
    exact ⟨hi, h1⟩)
  obtain ⟨e₀, -, he⟩ := isCompact_univ.ultrafilter_le_nhds (U.map ef) (by simp)
  have he' : Tendsto ef (U : Filter (HE.GK K)) (𝓝 e₀) := he
  have hπe : π e₀ = g₀ := by
    have h1 : Tendsto (fun h => π (ef h)) (U : Filter (HE.GK K)) (𝓝 (π e₀)) :=
      (hπ.tendsto e₀).comp he'
    have h2 : Tendsto (fun h => π (ef h)) (U : Filter (HE.GK K)) (𝓝 g₀) := by
      refine hU'.congr' ?_
      filter_upwards [hGev] with h hh
      obtain ⟨-, -, h3⟩ := spec h hh
      exact h3.1.symm
    exact tendsto_nhds_unique h1 h2
  have hOk : LOk D tr g₀ hh₀ ψ₀ := by
    intro x
    obtain ⟨h, h1, h2, h3⟩ :=
      ((hψ₀ (algebraMap D.L (TT D) x)).1.and (hGev.and (tr_ev htr hh₀ hU' x))).exists
    obtain ⟨hi, hok, -⟩ := spec h h2
    rw [← h1, hok]
    exact congrArg _ (h3 hi)
  refine ⟨hh₀, ψ₀, hOk, e₀, hπe, fun τ τ' hτ => ?_⟩
  have hτ'eq : τ' = ad hOk τ := ad_eq hOk τ τ' hτ
  let Fh : HE.GK K → towerGaloisGroup₂ (kF (K := K) p) D.L D.A l (Set.range D.S) := fun h =>
    if hh : h ∈ G then ad (spec h hh).choose_spec.1 τ else τ
  have hF : Tendsto Fh (U : Filter (HE.GK K)) (𝓝 τ') := by
    apply krull_tendsto_of_eventually_apply_eq
    intro x
    filter_upwards [hGev, (hψ₀ x).2, (hψ₀ (τ (ψ₀.symm x))).1] with h hh h1 h2
    simp only [Fh, dif_pos hh]
    show ψf h (τ ((ψf h).symm x)) = τ' x
    rw [h1, h2, hτ'eq]; rfl
  have hL : Tendsto (fun h => ((D.al (Fh h) : π.ker) : E)) (U : Filter (HE.GK K))
      (𝓝 ((D.al τ' : π.ker) : E)) :=
    ((continuous_subtype_val.comp D.al.continuous).tendsto τ').comp hF
  have hR : Tendsto (fun h => ((D.al (Fh h) : π.ker) : E)) (U : Filter (HE.GK K))
      (𝓝 (e₀ * (D.al τ : E) * e₀⁻¹)) := by
    have h3 : Tendsto (fun h => ef h * (D.al τ : E) * (ef h)⁻¹) (U : Filter (HE.GK K))
        (𝓝 (e₀ * (D.al τ : E) * e₀⁻¹)) := (he'.mul tendsto_const_nhds).mul he'.inv
    refine h3.congr' ?_
    filter_upwards [hGev] with h hh
    simp only [Fh, dif_pos hh]
    exact ((spec h hh).choose_spec.2.2 τ _ (ad_apply _ τ)).symm
  exact tendsto_nhds_unique hL hR

theorem act_of_keep {h : HE.GK K} (hk : ∀ a, h a ∈ u ↔ a ∈ u) : HE.act h u = u := by
  ext a
  rw [mem_act]
  have := hk (h.symm a)
  rw [AlgEquiv.apply_symm_apply] at this
  exact this.symm

theorem mem_fr (htr : IsDecompositionActionOnCurve D tr) : π D.e ∈ LiftableDecompositionSubgroup htr := by
  have hh : HE.act (π D.e) u = u := act_of_keep D.hFr.2.1
  refine ⟨hh, D.ph, htr.2.2.2.2.2.1 _ hh D.hFr, D.e, rfl, fun τ τ' hτ => D.hR τ τ' (fun x => ?_)⟩
  have := hτ (D.ph.symm x)
  rwa [RingEquiv.apply_symm_apply] at this

theorem mem_inert (htr : IsDecompositionActionOnCurve D tr) {S₀ : Set (ValuationSubring K)} (hI : InertiaInnerOutside π S₀) (hu : u ≠ ⊤)
    (hb : HE.below u ∉ S₀) (hs : Function.Surjective π) {h : HE.GK K} (hin : HE.InertAt h u) :
    h ∈ LiftableDecompositionSubgroup htr := by
  have hh : HE.act h u = u := act_of_keep hin.1
  obtain ⟨e₁, he₁⟩ := hs h
  obtain ⟨f, hf, hfx⟩ := hI u hu hb e₁ (he₁ ▸ hin)
  refine ⟨hh, RingEquiv.refl _, fun x => ?_, f⁻¹ * e₁, ?_, fun τ τ' hτ => ?_⟩
  · rw [htr.2.2.1 h hh hin x]; rfl
  · rw [map_mul, map_inv, MonoidHom.mem_ker.1 hf, inv_one, one_mul, he₁]
  · have : τ' = τ := AlgEquiv.ext fun x => hτ x
    subst this
    have := hfx _ (D.al τ').2
    rw [show (f⁻¹ * e₁) * (D.al τ' : E) * (f⁻¹ * e₁)⁻¹ = f⁻¹ * (e₁ * (D.al τ' : E) * e₁⁻¹) * f by group,
      this]
    group

theorem towerAutomorphismLift_holds : FrobeniusDatumAction.TowerAutomorphismLift₂ := by
  intro p l n g ka K _ _ _ _ _ E _ _ _ _ _ _ π c S₀ PL hy u hu D tr htr h hh gh hgh
  obtain ⟨hp, -, -, hK, hπ, hs, -, hI, hPL, hD, -⟩ := hy
  have hu0 : u ≠ ⊤ := fun e => hD.1 (e ▸ hu)
  have hgen : insert (π D.e) {i | HE.InertAt i u} ⊆ (DecompositionLiftGroup.LiftableDecompositionSubgroup htr : Set (HE.GK K)) := by
    intro i hi
    rcases hi with rfl | hi
    · exact DecompositionLiftClosed.mem_fr htr
    · exact DecompositionLiftClosed.mem_inert htr hI hu0 (hPL u hu) hs hi
  have hle := (Subgroup.closure_le _).2 hgen
  have hcl := DecompositionLiftClosed.closed htr hπ
  have hgG : h ∈ DecompositionLiftGroup.LiftableDecompositionSubgroup htr :=
    hcl.closure_subset (closure_mono hle (FamCut.decomposition_le_closure_frobenius_inertia p ka K hp hK u D.d (π D.e) hu0 D.hD D.hFr h hh))
  obtain ⟨hh', ψ₀, hok₀, e₀, hP₀⟩ := hgG
  exact DecompositionLiftGroup.transfer hok₀ hP₀ (show DecompositionLiftGroup.LOk D tr h hh gh from hgh)

end DecompositionLiftClosed
end G
end PadicSections
