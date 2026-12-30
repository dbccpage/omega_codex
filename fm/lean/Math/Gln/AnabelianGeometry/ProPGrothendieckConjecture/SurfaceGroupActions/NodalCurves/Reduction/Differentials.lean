import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Reduction.DirectionPoints
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Sections.GenusNodes
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.FunctionFields.LogarithmicResidue

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical

private theorem bs_of_linearIndependent_of_mem {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {Y : NodalCurve k} {h : ℕ}
    (e : ∃ ω : Fin h → Y.Fn, NodalCurve.FormTupleCondition ω) (ω : Fin h → Y.Fn) (h1 : LinearIndependent k ω) (h2 : ∀ j, ω j ∈ Y.W) :
    NodalCurve.FormTupleCondition ω := by
  have := (gen_dim Y).1
  have h3 : Submodule.span k (Set.range ω) = dualisingSectionSubmodule Y := Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact h2 j))
    (by rw [finrank_span_eq_card h1, Fintype.card_fin, (finrank_sections_eq_iff_exists_basis Y h).mpr e])
  exact ⟨h1, congrArg _ h3⟩

private theorem neg_one_le_ordw_and_nonneg_off_nodes {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {X : NodalCurve k} {f : X.Fn} (hf : f ∈ X.W)
    (z : X.Pt) : -1 ≤ formOrder₂ z.2 (f z.1) ∧ (z ∉ Set.range X.nd → 0 ≤ formOrder₂ z.2 (f z.1)) := by
  have h := (gen_mem _ _).mp ((gen_lo X f).mp hf.1 z.1) z.2
  refine ⟨by split_ifs at h <;> omega, fun hz => ?_⟩
  rwa [if_neg (by rw [mem_componentNodes]; exact hz)] at h

theorem reductionDifferentialsStatement_of_reductionNodes : FunctionAndNormValues₂ → RegionValuesAndResidues → CharacterMultisetStatement → ReductionCountFormula → DualisingSheafSections → LatticesReduceFullDimension → LogarithmicFormsReduce → ReductionNodesStatement → ReductionDifferentialsStatement := by
  intro hN hR hC _ hG hL hF hD K _ _ _ k _ _ _ O π hπ T B h X Φ H _ nd hi ι hv hT hX hP
  obtain ⟨d1, d2⟩ := hD K k O π hπ T B h X Φ H nd hi ι hv hT hX hP
  have hE := hX.2.2.2.2.1
  have hB := hX.2.2.2.2.2
  obtain ⟨ω, b1, b2⟩ := ((hG K X).2.2.2.2 hX.1 h).mp hX.2.2.1
  have : Nonempty T.I := ⟨T.o⟩
  obtain ⟨ω', c1, c2, c3, c4⟩ := hL K k O π hπ X.V T.I X.C T.c T.ρ T.ρ Φ h ω
    (fun j => ⟨(hT.ne j).1, (hT.ne j).1⟩) b1
  have b3 : NodalCurve.FormTupleCondition (X := X) ω' := ⟨c1, (congrArg _ c2).trans b2⟩
  have hW : ∀ j, ω' j ∈ X.W := fun j => b3.2 ▸ Submodule.subset_span ⟨j, rfl⟩
  have hf := fun j a => hF K k O π hπ T B (X.C a) (Φ a) hT (hE a) (ω' j a) (fun P => by
    have h1 := neg_one_le_ordw_and_nonneg_off_nodes (hW j) ⟨a, P⟩
    split_ifs with hO
    · refine h1.2 ?_
      rintro ⟨η, hη⟩
      have h2 := hB η
      rw [hη] at h2
      obtain ⟨b, hb, e⟩ := h2
      exact hO.2 (((xp_eq_some_iff_mem_and_ev_eq P b).mp e).2 ▸ hb)
    · exact h1.1) (c3 j a)
  refine ⟨ω', b3, bs_of_linearIndependent_of_mem (((hG k _).2.2.2.2 d1 h).mp (d2.trans hX.2.2.1)) _ c4 fun j => ⟨?_, fun η => ?_⟩,
    fun j => ⟨c3 j, fun z hz => (hf j z.1).1 z.2 hz⟩⟩
  · rintro ⟨⟨a, v⟩, Q⟩
    right
    obtain ⟨f1, -, f3⟩ := (hf j a).2 ⟨v, Q⟩
    change 0 ≤ formOrder₂ Q ((Φ a).r v ((Φ a).fm (ω' j a) v)) + _
    dsimp only at f1
    split_ifs with hz
    · omega
    have hq : ∀ w, ¬ VertexPlaceRelation Φ ⟨⟨a, v⟩, Q⟩ w := fun w hw => by
      obtain ⟨η, h1, -⟩ := (hP _ _).mpr hw
      exact hz ⟨η, h1⟩
    have hA : ¬ IsAnnulusDirection π T ((Φ a).dw ⟨v, Q⟩) := fun hA => by
      obtain ⟨ε, h1, h2⟩ := exists_partner_ne_of_annulus (Φ a) hN hR hC hπ hT (hE a) hA
      exact hq _ (Or.inl ⟨a, ⟨v, Q⟩, ε, rfl, rfl, h1.symm, h2⟩)
    obtain ⟨x, hx⟩ := ((hR K k O π hπ T B hT).2 _).2.1 hA
    obtain ⟨P, rfl, hs⟩ := exists_place_specialises_of_mem_region (Φ a) hN hC hπ hT (hE a) ⟨v, Q⟩ hx.2.1
    have h0 : 0 ≤ formOrder₂ P (ω' j a) := (neg_one_le_ordw_and_nonneg_off_nodes (hW j) ⟨a, P⟩).2 (by
      rintro ⟨η, hη⟩
      obtain ⟨ε, hε⟩ := exists_direction_of_place (Φ _) hR hC hπ hT (hE _) (X.nd (X.ι η)).2
      exact hq _ (Or.inr ⟨⟨a, P⟩, _, ⟨η, hη, rfl⟩, ⟨⟨v, Q⟩, rfl, hs⟩, ⟨ε, rfl, hε⟩⟩))
    have h1 := (f3 P hx hs).2
    rw [resF_eq_zero_of_ordw_nonneg P h0, hπ.zero] at h1
    rw [add_zero]
    exact (gen_res_zero Q f1).mp h1.symm
  · have key : ∀ z w, VertexPlaceRelation Φ z w → placeResidue w.2 ((Φ w.1.1).r w.1.2 ((Φ w.1.1).fm (ω' j w.1.1) w.1.2)) =
        -placeResidue z.2 ((Φ z.1.1).r z.1.2 ((Φ z.1.1).fm (ω' j z.1.1) z.1.2)) := by
      have hn : ∀ (θ : X.H) (δ : (Φ (X.nd θ).1).GaussFamilyDirection), (Φ _).SpecializesToDirection (X.nd θ).2 δ → NodalCurve.re (X := X) (ω' j) θ ∈ O ∧
          π (NodalCurve.re (X := X) (ω' j) θ) = placeResidue δ.2 ((Φ _).r δ.1 ((Φ _).fm (ω' j _) δ.1)) := fun θ δ hδ => by
        obtain ⟨b, hb, e⟩ := hB θ
        exact ((hf j _).2 δ).2.2 _ (e ▸ (region_one_end_and_centre_of_mem hR hπ hT hb (e ▸ hδ.1)).2) hδ
      rintro z w (⟨a, δ, ε, rfl, rfl, h1, h2⟩ | ⟨P, Q, ⟨θ, rfl, rfl⟩, ⟨δ, rfl, hδ⟩, ⟨ε, rfl, hε⟩⟩)
      · exact ((hf j a).2 δ).2.1 ε h1 h2
      · refine (hn _ ε hε).2.symm.trans ?_
        rw [(hW j).2, hπ.neg (hn θ δ hδ).1, (hn θ δ hδ).2]
    exact key _ _ ((hP _ _).mp ⟨η, rfl, rfl⟩)
end ProPGrothendieck.NodalCurveReduction
