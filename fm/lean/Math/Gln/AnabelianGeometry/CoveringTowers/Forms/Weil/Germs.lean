import Gln.AnabelianGeometry.CoveringTowers.Forms.Weil.Restriction

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Forms.Weil

open Filter Topology AnabelianReciprocityLaw.Galois

open AnabelianReciprocityLaw (GaloisGroup)

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {p n : ℕ} [Fact p.Prime]
  {s t : galoisGroup K → PadicAlgCl p} {f : GaloisGroup L →ₜ* GaloisGroup K}

theorem isWeilGerm_congr (h : s =ᶠ[𝓝 1] t) (hs : IsWeilGerm s) : IsWeilGerm t := by
  obtain ⟨L, _, _, e, f, n, r, hf, hr, hs⟩ := hs
  refine ⟨L, _, ‹_›, e, f, n, r, hf, hr, ?_⟩
  filter_upwards [hs, ((map_continuous f).tendsto' 1 1 (map_one f)).eventually h] with σ hs h
  exact h.symm.trans hs

theorem isWeilGerm_conj (γ : GaloisGroup K) (ht : IsWeilGerm t) :
    IsWeilGerm fun σ : GaloisGroup K => t (γ⁻¹ * σ * γ) := by
  obtain ⟨L, _, _, e, f, n, r, hf, hr, ht⟩ := ht
  obtain ⟨f', hf'⟩ : ∃ f' : GaloisGroup L →ₜ* GaloisGroup K, ∀ σ, f' σ = γ * f σ * γ⁻¹ :=
    ⟨⟨(MulAut.conj γ).toMonoidHom.comp f.toMonoidHom,
      (continuous_const.mul f.continuous).mul continuous_const⟩, fun _ => rfl⟩
  refine ⟨L, _, ‹_›, e.trans γ.toRingEquiv, f', n, r, fun σ x => by simp [hf', hf], hr,
    ht.mono fun σ h => ?_⟩
  simpa [hf', mul_assoc] using h

theorem IsInduced.eventually_exists (hf : IsInduced f) {P : GaloisGroup L → Prop}
    (h : ∀ᶠ τ in 𝓝 1, P τ) : ∀ᶠ σ in 𝓝 1, ∃ τ, P τ ∧ f τ = σ := by
  have := hf.isOpenEmbedding.isOpenMap.image_mem_nhds h
  rwa [map_one] at this

theorem IsInduced.isWeilGerm_iff (hf : IsInduced f) (h : AbelianCuspForms.GaloisFormAllNumberFields) {r : AbelianCuspForms.Rep L p n}
    (hr : ∀ᶠ σ in 𝓝 1, t (f σ) = (r σ).val.trace) : IsWeilGerm t ↔ IsAbelianRep r := by
  constructor
  · rintro ⟨M, _, _, e, f', m, r', he, hw, hr'⟩
    have hf' : IsInduced f' := ⟨e, he⟩
    obtain ⟨H, hH⟩ := exists_openSubgroup ((hf.eventually_exists hr).and (hf'.eventually_exists hr'))
    replace hH (σ) := hH _ (embedding_mem H σ)
    obtain ⟨j, hj, hjf⟩ := hf.exists_factor (isInduced_embedding H) fun σ => (hH σ).1.imp fun _ => (·.2)
    obtain ⟨j', hj', hjf'⟩ :=
      hf'.exists_factor (isInduced_embedding H) fun σ => (hH σ).2.imp fun _ => (·.2)
    refine (hj.isAbelianRep_iff h r).1 (isAbelianRep_of_trace_eq
      ((abelianIffWeil h _ p m _).2 (hj'.weilOfWeightOne hw)) fun σ => ?_)
    obtain ⟨⟨τ, h₁, h₂⟩, τ', h₁', h₂'⟩ := hH σ
    change (r (j σ)).val.trace = (r' (j' σ)).val.trace
    rw [hjf σ τ h₂, hjf' σ τ' h₂', ← h₁, ← h₁', h₂, h₂']
  · intro ha
    obtain ⟨e, he⟩ := hf
    obtain ⟨s, -, hs, hw⟩ := (abelianIffWeil h L p n r).1.1 ha
    exact ⟨L, _, ‹_›, e, f, n, s, he, hw, hr.mono fun σ h => h.trans (trace_eq_of_charpoly_eq (hs σ).symm)⟩

theorem isWeilGerm_character (h : AbelianCuspForms.GaloisFormAllNumberFields) {H H' : OpenSubgroup (galoisGroup K)}
    (R : OpenRep p H) (hH : H' ≤ H) : IsWeilGerm R.character ↔ IsAbelianRep (toRep R hH) :=
  (isInduced_embedding H').isWeilGerm_iff h (.of_forall (character_embedding R hH))

theorem isWeilGerm_sum (h : AbelianCuspForms.GaloisFormAllNumberFields) {I : Type} [Fintype I]
    {H : I → OpenSubgroup (galoisGroup K)} (R : ∀ i, OpenRep p (H i)) :
    IsWeilGerm (fun σ => ∑ i, (R i).character σ) ↔ ∀ i, IsWeilGerm (R i).character := by
  obtain ⟨H', hH⟩ : ∃ H', ∀ i, H' ≤ H i := ⟨Finset.univ.inf H, fun i => Finset.inf_le (Finset.mem_univ i)⟩
  obtain ⟨r, -, hr, ha⟩ := exists_directSum (fun i => toRep (R i) (hH i)) rfl
  refine ((isInduced_embedding H').isWeilGerm_iff h (.of_forall fun σ => ?_)).trans
    (ha.trans (forall_congr' fun i => (isWeilGerm_character h (R i) (hH i)).symm))
  rw [hr]
  exact Finset.sum_congr rfl fun i _ => character_embedding (R i) (hH i) σ

end MainClauses.AnabelianReciprocity.Tower.Forms.Weil
