import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Relations.Cyclotomic
import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Relations.Hodge
import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Relations.Model

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Count
open Finset Relations

theorem Relations.exists_isProjOver_family {V : Type} {r t : ℕ} (S : Finset ℂ) (s : Finset V)
    {A : V → Mat r ℂ} (h : ∀ v ∈ s, ∃ T : Finset ℂ, #T ≤ t ∧ IsProjOver (hull (S ∪ T)) (A v)) :
    ∃ T : Finset ℂ, hull S ≤ hull T ∧ #T ≤ #S + #s * t ∧ ∀ v ∈ s, IsProjOver (hull T) (A v) := by
  classical
  choose! T card hT using h
  refine ⟨S ∪ s.biUnion T, hull_mono (by simp), ?_, fun v hv => (hT v hv).mono (hull_mono ?_)⟩
  · grw [card_union_le, card_biUnion_le_card_mul s T t card]
  · exact_mod_cast union_subset_union_right (subset_biUnion_of_mem T hv)

theorem linksGiveRelations : LinksGiveRelations := by
  classical
  refine fun r hr => ⟨r * r * r ^ 2 + 2 * r ^ 2 + 1, ?_⟩
  intro g n k S Ω τ f V _ R i centre u v w _ same hf inj stars link proper
  have := Fintype.ofFinite V
  choose m model using fun y => exists_isModel hf (i y).is_le (R y)
  obtain ⟨T₀, card₀, le₀, hu, centres⟩ : ∃ T : Finset ℂ, #T ≤ #S + r * r * r ^ 2 + 2 * r ^ 2 ∧
      hull S ≤ hull T ∧ (∀ a b, IsOver (hull T) (u (.single a b 1))) ∧
      ∀ x, IsOver (hull T) (m (centre (v x))) ∧ IsOver (hull T) (m (centre (w x))) := by
    obtain ⟨D, two, hD⟩ : ∃ D : Finset V, #D ≤ 2 ∧ ∀ x, centre (v x) ∈ D ∧ centre (w x) ∈ D := by
      obtain _ | ⟨⟨y⟩⟩ := isEmpty_or_nonempty (Fin k)
      · exact ⟨∅, by simp, isEmptyElim⟩
      · exact ⟨{centre (v y), centre (w y)}, card_le_two, fun x => by simp [(stars x y).2]⟩
    obtain ⟨U, cardU, hU⟩ := exists_isOver univ fun x : Fin r × Fin r => u (.single x.1 x.2 1)
    obtain ⟨M, cardM, hM⟩ := exists_isOver D m
    have le : hull M ≤ hull (S ∪ U ∪ M : Finset ℂ) := hull_mono (by grind)
    refine ⟨S ∪ U ∪ M, ?_, hull_mono (by grind),
      fun a b => (hU (a, b) (mem_univ _)).mono (hull_mono (by grind)),
      fun x => ⟨(hM _ (hD x).1).mono le, (hM _ (hD x).2).mono le⟩⟩
    grw [card_union_le, card_union_le, cardU, cardM, two]
    simp
  let E : Finset V := {y | centre y ≠ y}
  let W := univ.image w
  obtain ⟨T₁, le₁, card₁, free⟩ := exists_isProjOver_family T₀ (E \ W) fun y _ =>
    (exists_isProjOver (m y * (m (centre y))⁻¹)).imp fun _ h =>
      ⟨h.1, h.2.mono (hull_mono Set.subset_union_right)⟩
  have first (x) : IsProjOver (hull T₁) (m (v x)) := by
    have defined := ((centres x).1.mono le₁).isProjOver
    by_cases h : centre (v x) = v x
    · rwa [h] at defined
    have mem : v x ∈ E \ W := by simpa [E, W, h] using fun y => (stars x y).1.symm
    simpa only [Matrix.nonsing_inv_mul_cancel_right _ _ (model _).isUnit] using (free _ mem).mul defined
  obtain ⟨T₂, le₂, card₂, bound⟩ := exists_isProjOver_family (t := r ^ 2 - 2)
      (A := fun y => m y * (m (centre y))⁻¹) T₁ (E ∩ W) fun y hy => by
    obtain ⟨x, -, rfl⟩ := mem_image.1 (mem_inter.1 hy).2
    obtain ⟨X, defined, keeps, hX⟩ := ((model (v x)).mono (le₀.trans le₁)).exists_keeps_image hr (first x) u
    obtain ⟨T, card, hT⟩ := ((model (w x)).mono (le₀.trans le₁)).exists_parameters (proper x)
      (defined.linear fun a b => (hu a b).mono le₁) (link x X keeps) hX
    exact ⟨T, by omega,
      hT.mul ((centres x).2.inv.mono (le₁.trans (hull_mono Set.subset_union_left))).isProjOver⟩
  refine ⟨#T₂, ⟨T₂, le_rfl, fun y hy => ?_⟩, ?_⟩
  · have le := (le₀.trans le₁).trans le₂
    obtain ⟨z, hz, defined⟩ := ((model y).mono le).isProjOver_edge (same y ▸ (model (centre y)).mono le) <| by
      by_cases h : y ∈ W
      · exact bound y (by simp [E, hy, h])
      · exact (free y (by simp [E, hy, h])).mono le₂
    exact ⟨z, hz, fun a b => mem_hull.1 (defined a b)⟩
  have one : #(W \ E) ≤ 1 := by
    simp only [card_le_one, mem_sdiff, W, E, mem_image, mem_filter, mem_univ, true_and, not_not]
    rintro _ ⟨⟨x, rfl⟩, hx⟩ _ ⟨⟨y, rfl⟩, hy⟩
    rw [← hx, ← hy, (stars x y).2.2]
  have pairs : #(W \ E) + #(E ∩ W) = k := by
    rw [inter_comm, card_sdiff_add_card_inter, card_image_of_injective _ inj, card_fin]
  have edges : Nat.card {y // centre y ≠ y} = #(E \ W) + #(E ∩ W) := by
    rw [card_sdiff_add_card_inter, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have four := Nat.pow_le_pow_left hr 2
  rw [show r ^ 2 - 1 = r ^ 2 - 2 + 1 by omega] at card₁ ⊢
  rw [edges]
  linarith

theorem filtrationsAreProper : FiltrationsAreProper := by
  intro g r n S Ω τ f R hΩ hf both i hi
  have frame := rank_firstKind hΩ hf hi R
  have total := rank_add_rank_conj hΩ (R.conj (τ ^ i).symm)
  have conjugate : (Family.periods Ω * ((R.conj (τ ^ i).symm).conj starRingAut).incl).rank ≠ 0 :=
    rank_ne_zero (both ((τ ^ i).symm.trans starRingAut))
  exact exists_not_keeps R (frame.trans_ne (rank_ne_zero (both _))) (by omega)

theorem conjugatesAreLocal : ConjugatesAreLocal := by
  intro p _ ι g r Ω R hR c
  obtain ⟨a, ζ, ha, hζ, h⟩ := exists_primitiveRoot hR
  obtain ⟨σ, hσ⟩ := exists_algEquiv_primitiveRoot ha (hζ.map_of_injective ι.injective)
    ((hζ.map_of_injective c.injective).map_of_injective ι.injective)
  let c' := (ι.trans σ.toRingEquiv).trans ι.symm
  exact ⟨c', fun x => by simp [c'], by simpa using h c' c (by simp [c', hσ])⟩

end MainClauses.AnabelianReciprocity.ProP.Count
