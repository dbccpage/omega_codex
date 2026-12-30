import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.Disc.Basic

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc.OneDisc

open Matrix Filter MumfordTateTateForms.LG

variable {K₀ K : IntermediateField ℚ ℂ} {n g l : ℕ} [Fact l.Prime] {ι : ℂ ≃+* ℂ_[2]} {Φ : Raw K₀ n g}
  {γ γ' δ : Mx g ℤ_[l]} {T T' : Mx g ℂ} {s s' v w : Fin n → ℂ} {U : Set (Fin n → ℂ)}

theorem sends_map {F F' : Type} [Field F] [Field F'] {s t : Fn n → F} (h : Φ.Sends s t γ) (j : F →+* F') :
    Φ.Sends (fun G => j (s G)) (fun G => j (t G)) γ := fun a m m' e =>
  let ⟨c, hc⟩ := h a m m' e
  ⟨j c, fun i => (congrArg j (hc i)).trans (map_mul j _ _)⟩

theorem sends_conj {s t : Fn n → ℂ_[2]} (forth : Φ.Sends s t γ) (back : Φ.Sends t s γ')
    (σ : ℂ_[2] →+* ℂ_[2]) (h : Φ.Sends (fun G => σ (t G)) t δ) :
    Φ.Sends (fun G => σ (s G)) s (γ' * δ * γ) :=
  LevelRing.C.sends_mul (sends_map forth σ) (LevelRing.C.sends_mul h back)

theorem sends_inv (h : MumfordTateTateForms.LG.Std Φ K₀ l) (c : Carries ι Φ s v γ T) :
    Φ.Sends (fun F => ι (F v)) (Φ.val ι.toRingHom s (ι ∘ Φ.y v)) γ⁻¹ := fun a m m' e => by
  obtain ⟨d, hd⟩ := c.sends a m' m (by
    rw [e, mulVec_mulVec, ← Matrix.map_mul, mul_nonsing_inv _ c.isUnit_det_tate,
      Matrix.map_one _ (map_zero _) (map_one _), one_mulVec])
  obtain ⟨i, hi⟩ := (c.point.sep h a m').1
  exact ⟨d⁻¹, fun j => by rw [hd, inv_mul_cancel_left₀ (left_ne_zero_of_mul ((hd i).symm.trans_ne hi))]⟩

theorem sends_val (h : MumfordTateTateForms.LG.Std Φ K₀ l) (c : Carries ι Φ s v γ T) {σ : ℂ ≃+* ℂ}
    (k : Φ.Sends (fun F => σ (F v)) (· v) δ) :
    Φ.Sends (fun F => ι (σ (ι.symm (Φ.val ι.toRingHom s (ι ∘ Φ.y v) F))))
      (Φ.val ι.toRingHom s (ι ∘ Φ.y v)) (γ⁻¹ * δ * γ) :=
  sends_conj c.sends (sends_inv h c) (ι.symm.trans (σ.trans ι)).toRingHom
    (by simpa using sends_map k ι.toRingHom)

theorem conj_mem_galoisGroup₂ (h : MumfordTateTateForms.LG.Std Φ K₀ l) (c : Carries ι Φ s v γ T) (c' : Carries ι Φ s' v γ' T')
    (hδ : δ ∈ Φ.Gal ι.toRingHom K s (ι ∘ Φ.y v)) :
    γ'⁻¹ * (γ * δ * γ⁻¹) * γ' ∈ Φ.Gal ι.toRingHom K s' (ι ∘ Φ.y v) := by
  obtain ⟨σ, k⟩ := hδ
  have e : Φ.Kx ι.toRingHom K s' (ι ∘ Φ.y v) = Φ.Kx ι.toRingHom K s (ι ∘ Φ.y v) := by
    rw [Raw.Kx, Raw.Kx, c.regular _ Disc.primitive_mem_regular, c'.regular _ Disc.primitive_mem_regular]
  exact ⟨{ σ.toRingEquiv with commutes' := fun x => σ.commutes ⟨x, e.le x.2⟩ },
    sends_conj c'.sends (sends_inv h c') σ.toRingEquiv.toRingHom
      (sends_conj (sends_inv h c) c.sends σ.toRingEquiv.toRingHom k)⟩

variable (ι Φ l U) in
structure IsGroupoid : Prop where
  carries : ∀ u ∈ U, ∀ v ∈ U, ∃ (γ : Mx g ℤ_[l]) (T : _), Carries ι Φ u v γ T
  trans : ∀ {u v w} {γ γ' : Mx g ℤ_[l]} {T T'}, u ∈ U → v ∈ U → w ∈ U → Carries ι Φ u v γ T →
    Carries ι Φ v w γ' T' → Carries ι Φ u w (γ' * γ) (T' * T)

theorem exists_isGroupoid (h : MumfordTateTateForms.LG.Std Φ K₀ l) (D : HasSmallDisc ι Φ l w) {W : Set (Fin n → ℂ)}
    (hW : W ∈ nearby ι Φ w) : ∃ U ∈ nearby ι Φ w, U ⊆ W ∧ IsGroupoid l ι Φ U := by
  obtain ⟨V, hV, cocycle⟩ := D.cocycle
  refine ⟨_, inter_mem hW (inter_mem hV D.carries), Set.inter_subset_left, ?_, ?_⟩
  · rintro u ⟨-, hu, _, _, a⟩ v ⟨-, hv, _, _, b⟩
    exact ⟨_, _, cocycle u hu v hv _ _ _ _ a b⟩
  rintro u v x γ γ' T T' ⟨-, hu, _, _, a⟩ ⟨-, hv, _, _, b⟩ ⟨-, hx, _, _, c⟩ k k'
  obtain ⟨rfl, rfl⟩ := k.unique h (cocycle u hu v hv _ _ _ _ a b)
  obtain ⟨rfl, rfl⟩ := k'.unique h (cocycle v hv x hx _ _ _ _ b c)
  simpa only [Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ b.isUnit_det_tate,
    nonsing_inv_mul_cancel_left _ _ b.isUnit_det_deRham] using cocycle u hu x hx _ _ _ _ a c

theorem IsGroupoid.mem_gal (D : IsGroupoid l ι Φ U) (h : MumfordTateTateForms.LG.Std Φ K₀ l) (hs : s ∈ U) (hs' : s' ∈ U)
    (hv : v ∈ U) (hw : w ∈ U) (c : Carries ι Φ s v γ T) (c' : Carries ι Φ s' v γ' T')
    (hδ : γ⁻¹ * δ * γ ∈ Φ.Gal ι.toRingHom K s (ι ∘ Φ.y w)) :
    γ'⁻¹ * δ * γ' ∈ Φ.Gal ι.toRingHom K s' (ι ∘ Φ.y w) := by
  obtain ⟨_, _, k⟩ := D.carries v hv w hw
  simpa only [Matrix.mul_inv_rev, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ k.isUnit_det_tate,
    mul_nonsing_inv_cancel_left _ _ c.isUnit_det_tate] using
    conj_mem_galoisGroup₂ h (D.trans hs hv hw c k) (D.trans hs' hv hw c' k) hδ

end MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc.OneDisc
