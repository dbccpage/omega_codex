import Gln.AnabelianGeometry.CoveringTowers.Forms.Layers.Frobenius

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Forms

open Filter NumberField Layers

variable {K : Type} [Field K] [NumberField K] {p g : ℕ} [Fact p.Prime]

theorem weilLayerStep (h14 : AbelianCuspForms.WeightsZeroOneIffAbelianVarieties) (hG : GermStep K p) : WeilLayerStep K p g := fun Φ => by
  simpa only [GaloisAction.HasWeilLayers, bot_le, true_imp_iff] using
    forall_hasWeilNumbers_iff (Φ := Φ) h14 hG ⊥ bot_le

theorem lift_hasWeilLayers_iff (h14 : AbelianCuspForms.WeightsZeroOneIffAbelianVarieties) (hG : GermStep K p) {k : ℕ}
    {X : Level p g k (galoisGroup K)} (L : Lift X) : L.HasWeilLayers ↔
      ∀ (N : Subgroup X.group) [N.Normal], IsOpenIn N X.kernel → HasWeilGerm X (L.family N) := by
  have : IsTopologicallyFG L.level.toLaw.Δ := Level.isTopologicallyFG_kernel L.level
  have key (N : Subgroup X.group) [N.Normal] : HasWeilGerm X (L.family N) ↔
      HasWeilGerm L.level (homologyTrace p (N.comap L.down.hom.toMonoidHom)) := by
    rw [← hasWeilGerm_comp_iff L.down]
    exact (congrArg _ (funext (family_apply L.down N))).to_iff
  refine (forall_hasWeilNumbers_iff h14 hG _ L.down.ker_le_kernel).trans ⟨fun h N _ hN => ?_,
    fun h N hn hN hle => ?_⟩
  · exact (key N).2 (h _ (L.down.isOpenIn_comap hN) (N.ker_le_comap _))
  · have := hn.map L.down.hom.toMonoidHom L.down.surjective
    exact Subgroup.comap_map_eq_self hle ▸ (key _).1 (h _ (L.down.isOpenIn_map hN))

theorem curveStep (law : AnabelianReciprocityLaw.ReciprocityLaw) (hR : ReciprocityStep K p) (hg : 2 ≤ g) :
    CurveStep K p g := by
  intro Y hY hC
  have r := law K Y ⟨⟨g, 0, by omega, hY⟩,
    fun _ x hx => (notMem_cuspidal (cuspGroups_eq_empty hY) x hx).elim⟩
  have hW : Y.HasWeilLayers := (r.equivalent _ (by simp) _ (by simp)).1 hC
  obtain ⟨Φ₀, f₀, hf₀, hπ₀, -⟩ := exists_quotient p hY
  refine ⟨⟨Φ₀, f₀, hf₀, hπ₀⟩, fun Φ hΦ => ⟨layer_of_quotient hY hΦ
    (fun _ _ _ _ ρ => AnabelianReciprocityLaw.HasWeilNumbers ρ) (hW p), fun ρ X f hρ => hasIntegerTraces hR ?_ hρ f⟩⟩
  refine layer_of_quotient hY hΦ (fun L _ _ _ ρ => ∀ᶠ w : AnabelianReciprocityLaw.Place L in cofinite,
    ∃ P, AnabelianReciprocityLaw.IsWeilPolynomial w.asIdeal.absNorm P ∧ AnabelianReciprocityLaw.FrobeniusPolynomial ρ w P) fun Z V => ?_
  have hp : Ideal.span {(p : 𝓞 Z.L)} ≠ 0 := by simpa using (Fact.out : p.Prime).ne_zero
  filter_upwards [r.compatible hC Z, (Ideal.finite_factors hp).eventually_cofinite_notMem]
  rintro w ⟨P, hP, h⟩ hw
  exact ⟨P, hP, (h p V (mt Ideal.dvd_span_singleton.2 hw)).2⟩

end MainClauses.AnabelianReciprocity.Tower.Forms
