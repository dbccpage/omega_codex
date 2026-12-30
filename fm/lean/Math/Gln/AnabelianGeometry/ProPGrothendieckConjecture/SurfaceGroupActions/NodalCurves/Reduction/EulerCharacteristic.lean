import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Reduction.DirectionPoints

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical

theorem eu_eq_sum_genus_add_card_h (Y : GenusWeightedGraph) : Y.eu = ∑ v, (2 * (Y.g v : ℤ) - 2) + Nat.card Y.H := by
  have h1 : ∑ v, ({η | Y.s η = v}.ncard : ℤ) = Nat.card Y.H := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := Y.s) (t := Finset.univ) (by simp)]
    push_cast
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Set.ncard_coe_finset]
    simp
  simp only [GenusWeightedGraph.eu, GenusWeightedGraph.dg, Finset.sum_add_distrib, h1]

theorem reductionNodesStatement_of_nrm_ga1_reg_chr_cnt_con : FunctionAndNormValues₂ → GaussValueGroupApproximation → RegionValuesAndResidues → CharacterMultisetStatement → ReductionCountFormula → ConnectednessStatement → ReductionNodesStatement := by
  intro hN hG hR hC hK hO K _ _ _ k _ _ _ O π hπ T B h X Φ H _ nd hi ι hv hT hX hP
  have hE := hX.2.2.2.2.1
  have hB := hX.2.2.2.2.2
  choose d hd using fun η : X.H => exists_direction_of_place (Φ (X.nd η).1) hR hC hπ hT (hE _) (X.nd η).2
  have hq : ∀ η, VertexPlaceRelation Φ ⟨⟨_, (d η).1⟩, (d η).2⟩ ⟨⟨_, (d (X.ι η)).1⟩, (d (X.ι η)).2⟩ := fun η =>
    .inr ⟨_, _, ⟨η, rfl, rfl⟩, ⟨d η, rfl, hd η⟩, ⟨d (X.ι η), rfl, hd _⟩⟩
  constructor
  · obtain ⟨⟨a⟩, hc⟩ := hX.1
    obtain ⟨v, -⟩ := (hG K k O π hπ (X.C a) _ _ _ (Φ a) fun j => (hT.ne j).1).1 T.o
    refine ⟨⟨⟨a, v⟩⟩, fun φ hφ => ?_⟩
    have h1 : ∀ z w, VertexPlaceRelation Φ z w → φ z.1 → φ w.1 := fun z w hzw => by
      obtain ⟨η, rfl, rfl⟩ := (hP z w).2 hzw
      exact hφ η
    have h2 : ∀ a (v w : (Φ a).V), φ ⟨a, v⟩ → φ ⟨a, w⟩ := fun a =>
      hO K k O π hπ T B _ (Φ a) hT (hE a) (fun v => φ ⟨a, v⟩) fun δ ε he => by
        by_cases e : δ = ε
        · rw [e]; exact id
        · exact h1 ⟨⟨a, δ.1⟩, δ.2⟩ ⟨⟨a, ε.1⟩, ε.2⟩ (.inl ⟨a, δ, ε, rfl, rfl, e, he⟩)
    rintro ⟨a, v⟩ ⟨b, w⟩ h3
    obtain ⟨u, hu⟩ := hc (fun a => ∃ v : (Φ a).V, φ ⟨a, v⟩) (fun η ⟨u, hu⟩ => ⟨_, h1 _ _ (hq η) (h2 _ _ _ hu)⟩) a b ⟨v, h3⟩
    exact h2 _ _ _ hu
  · let F : (Σ a, {δ : (Φ a).GaussFamilyDirection | IsAnnulusDirection π T ((Φ a).dw δ)}) ⊕ X.H → Σ v : Σ a, (Φ a).V, ((Φ v.1).F v.2).FunctionFieldPlace :=
      Sum.elim (fun x => ⟨⟨x.1, x.2.1.1⟩, x.2.1.2⟩) fun η => ⟨⟨_, (d η).1⟩, (d η).2⟩
    have hn : ∀ η, ¬ IsAnnulusDirection π T ((Φ _).dw (d η)) := fun η => not_annulus_of_specialises_of_xp_mem _ hR hπ hT (hB η) (hd η)
    have hm : ∀ (P Q : X.Pt) (δ : (Φ P.1).GaussFamilyDirection) (ε : (Φ Q.1).GaussFamilyDirection), (∃ b ∈ B, CoordinatisedFunctionField.xp P.2 = some b) → (∃ b ∈ B, CoordinatisedFunctionField.xp Q.2 = some b) →
        (Φ _).SpecializesToDirection P.2 δ → (Φ _).SpecializesToDirection Q.2 ε → (⟨P.1, δ⟩ : Σ a, (Φ a).GaussFamilyDirection) = ⟨Q.1, ε⟩ → P = Q := by
      rintro ⟨a, P⟩ ⟨b, Q⟩ δ ε h1 h2 h3 h4 e
      obtain ⟨e1, e2⟩ := Sigma.mk.inj e
      dsimp only at e1
      subst e1
      cases e2
      exact congrArg _ (place_eq_of_specialises_of_xp_mem (Φ a) hR hK hπ hT (hE a) h1 h2 h3 h4)
    have hA : ∀ x y : Σ a, (Φ a).GaussFamilyDirection, x = y → IsAnnulusDirection π T ((Φ _).dw x.2) → IsAnnulusDirection π T ((Φ _).dw y.2) := by
      rintro x _ rfl; exact id
    have hF : F.Injective := by
      rintro (⟨a, δ, hδ⟩ | η) (⟨b, ε, hε⟩ | θ) e
      · obtain ⟨e1, e2⟩ := Sigma.mk.inj (directionPoint_sigma_injective Φ e)
        subst e1
        cases e2
        rfl
      · exact (hn θ (hA _ _ (directionPoint_sigma_injective Φ e) hδ)).elim
      · exact (hn η (hA _ _ (directionPoint_sigma_injective Φ e).symm hε)).elim
      · rw [X.inj (hm _ _ _ _ (hB η) (hB θ) (hd η) (hd θ) (directionPoint_sigma_injective Φ e))]
    have hr : Set.range nd = Set.range F := by
      ext z
      constructor
      · rintro ⟨η, rfl⟩
        rcases (hP _ _).1 ⟨η, rfl, rfl⟩ with ⟨a, δ, ε, h1, -, hne, he⟩ | ⟨_, _, ⟨θ, rfl, rfl⟩, ⟨δ, h1, hδ⟩, -⟩
        · exact ⟨.inl ⟨a, δ, annulus_of_partner_ne _ hK hπ hT (hE a) hne he⟩, h1.symm⟩
        · rw [← specialisation_unique_of_not_annulus _ hR hK hπ hT (hE _) (hn θ) (hd θ) hδ] at h1
          exact ⟨.inr θ, h1.symm⟩
      · rintro ⟨⟨a, δ, hδ⟩ | η, rfl⟩
        · obtain ⟨ε, h1, h2⟩ := exists_partner_ne_of_annulus _ hN hR hC hπ hT (hE a) hδ
          obtain ⟨θ, h3, -⟩ := (hP _ _).2 (.inl ⟨a, δ, ε, rfl, rfl, h1.symm, h2⟩)
          exact ⟨θ, h3⟩
        · obtain ⟨θ, h3, -⟩ := (hP _ _).2 (hq η)
          exact ⟨θ, h3⟩
    have hf : ∀ a, Finite {δ : (Φ a).GaussFamilyDirection | IsAnnulusDirection π T ((Φ a).dw δ)} := fun a => finite_setOf_dw_mem (Φ a) hN finite_setOf_An
    have hH : Nat.card H = ∑ a, {δ : (Φ a).GaussFamilyDirection | IsAnnulusDirection π T ((Φ a).dw δ)}.ncard + Nat.card X.H := by
      rw [← Nat.card_range_of_injective hi, hr, Nat.card_range_of_injective hF, Nat.card_sum, Nat.card_sigma]
      simp only [Nat.card_coe_set_eq]
    rw [eu_eq_sum_genus_add_card_h, eu_eq_sum_genus_add_card_h]
    change ∑ v : Σ a, (Φ a).V, (2 * (gen k ((Φ v.1).F v.2).F : ℤ) - 2) + Nat.card H = ∑ a : X.V, (2 * (gen K (X.C a).F : ℤ) - 2) + Nat.card X.H
    rw [hH, Fintype.sum_sigma, ← Finset.sum_congr rfl fun a _ => (hK K k O π hπ T B _ (Φ a) hT (hE a)).2.2, Finset.sum_add_distrib]
    push_cast
    ring
end ProPGrothendieck.NodalCurveReduction
