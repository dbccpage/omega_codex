import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.GaussValuation.ResidueMap

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical
section
variable {K k : Type} [Field K] [CharZero K] [IsAlgClosed K] [Field k] [CharZero k] [IsAlgClosed k]
  {O : ValuationSubring K} {π : K → k} {T : DiscTree₂ K} {B : Finset K}

theorem region_ends_eq_of_ne_of_ne (hs : ∀ j l, rd π T j none = rd π T l none → j = l) {j₁ j₂ j₃ : T.I} {ξ₁ ξ₂ ξ₃ : Option k}
    (h₂ : rd π T j₁ ξ₁ = rd π T j₂ ξ₂) (h₃ : rd π T j₁ ξ₁ = rd π T j₃ ξ₃) (a : (j₁, ξ₁) ≠ (j₂, ξ₂))
    (b : (j₁, ξ₁) ≠ (j₃, ξ₃)) : (j₂, ξ₂) = (j₃, ξ₃) := by
  rcases ends_of_region_of_rd_eq hs h₂ with e | ⟨-, e⟩
  · exact absurd e a
  rcases ends_of_region_of_rd_eq hs h₃ with f | ⟨-, f⟩
  · exact absurd f b
  rcases ends_of_region_of_rd_eq hs (h₂.symm.trans h₃) with g | ⟨-, g⟩
  · exact g
  rcases e with ⟨e₁, e₂, -⟩ | ⟨e₁, e₂, -⟩ <;> rcases f with ⟨f₁, f₂, -⟩ | ⟨f₁, f₂, -⟩ <;>
    rcases g with ⟨g₁, g₂, -⟩ | ⟨g₁, g₂, -⟩ <;> simp_all

theorem region_one_end_and_centre_of_mem (hR : RegionValuesAndResidues) (hπ : IsResidueMap₂ O π) (hT : IsTreeOfFinset O π T B) {b : K} (hb : b ∈ B) {w : Option (T.I × k)}
    (hw : In O π T w (some b)) : ¬ IsAnnulusDirection π T w ∧ Ce O π T B w (some b) := by
  have hn : ¬ IsAnnulusDirection π T w := fun ⟨j, _, e⟩ => hT.lv b hb j (e ▸ hw)
  obtain ⟨x, hx⟩ := ((hR K k O π hπ T B hT).2 w).2.1 hn
  have e := hx.2.2.2 b hb hw
  subst e
  exact ⟨hn, hx⟩

variable {M : CoordinatisedFunctionField K} (Φ : Fa O π M T.c T.ρ)

theorem direction_end_eq_of_not_annulus (hT : IsTreeOfFinset O π T B) {δ ε : Φ.GaussFamilyDirection} (h : Φ.dw δ = Φ.dw ε) (hn : ¬ IsAnnulusDirection π T (Φ.dw δ)) :
    Φ.en δ = Φ.en ε := by
  rcases ends_of_region_of_rd_eq hT.sb h with e | ⟨a, -⟩
  · exact e
  · exact absurd a hn

theorem partner_eq_self_of_not_annulus (hK : ReductionCountFormula) (hπ : IsResidueMap₂ O π) (hT : IsTreeOfFinset O π T B) (hE : CoordinatisedFunctionField.IsEtaleOutside M B) {δ ε : Φ.GaussFamilyDirection}
    (hn : ¬ IsAnnulusDirection π T (Φ.dw δ)) (h : Φ.AreEdgeDirections δ ε) : ε = δ :=
  ((hK K k O π hπ T B M Φ hT hE).1 δ ε (direction_end_eq_of_not_annulus Φ hT h.1 hn) h).symm

theorem annulus_of_partner_ne (hK : ReductionCountFormula) (hπ : IsResidueMap₂ O π) (hT : IsTreeOfFinset O π T B) (hE : CoordinatisedFunctionField.IsEtaleOutside M B) {δ ε : Φ.GaussFamilyDirection}
    (hne : δ ≠ ε) (h : Φ.AreEdgeDirections δ ε) : IsAnnulusDirection π T (Φ.dw δ) :=
  by_contra fun hn => hne (partner_eq_self_of_not_annulus Φ hK hπ hT hE hn h).symm

theorem direction_partner_unique (hK : ReductionCountFormula) (hπ : IsResidueMap₂ O π) (hT : IsTreeOfFinset O π T B) (hE : CoordinatisedFunctionField.IsEtaleOutside M B) {δ ε ε' : Φ.GaussFamilyDirection}
    (h₁ : ε ≠ δ) (h₂ : Φ.AreEdgeDirections δ ε) (h₁' : ε' ≠ δ) (h₂' : Φ.AreEdgeDirections δ ε') : ε = ε' := by
  have c1 := (hK K k O π hπ T B M Φ hT hE).1
  have a : Φ.en δ ≠ Φ.en ε := fun e => h₁ (c1 δ ε e h₂).symm
  have b : Φ.en δ ≠ Φ.en ε' := fun e => h₁' (c1 δ ε' e h₂').symm
  exact c1 ε ε' (region_ends_eq_of_ne_of_ne hT.sb h₂.1 h₂'.1 a b) (h₂.symm.trans h₂')

theorem exists_place_specialises_of_mem_region (hN : FunctionAndNormValues₂) (hC : CharacterMultisetStatement) (hπ : IsResidueMap₂ O π) (hT : IsTreeOfFinset O π T B) (hE : CoordinatisedFunctionField.IsEtaleOutside M B) (δ : Φ.GaussFamilyDirection)
    {x : Option K} (hx : In O π T (Φ.dw δ) x) : ∃ P : M.FunctionFieldPlace, CoordinatisedFunctionField.xp P = x ∧ Φ.SpecializesToDirection P δ := by
  by_contra hne
  push Not at hne
  have h3 := ((hC K k O π hπ T B M Φ hT hE).2.2 δ).2 x hx
  have h0 : (∑ᶠ (P : M.FunctionFieldPlace) (_ : CoordinatisedFunctionField.xp P = x ∧ Φ.SpecializesToDirection P δ), CoordinatisedFunctionField.e P) = 0 :=
    finsum_eq_zero_of_forall_eq_zero fun P => by rw [finsum_eq_if, if_neg fun h => hne P h.1 h.2]
  have hS : {ε : Φ.GaussFamilyDirection | Φ.en ε = Φ.en δ ∧ Φ.AreEdgeDirections ε δ}.Finite :=
    (finite_dw_fibre Φ hN (Φ.dw δ)).subset fun ε h => dw_eq_of_en_eq Φ h.1
  have he : ∀ ε : Φ.GaussFamilyDirection, 1 ≤ CoordinatisedFunctionField.e ε.2 := fun ε => ((hN k (Φ.F ε.1)).1 ε.2).2.1
  have h1 : CoordinatisedFunctionField.e δ.2 ≤ ∑ᶠ (ε : Φ.GaussFamilyDirection) (_ : Φ.en ε = Φ.en δ ∧ Φ.AreEdgeDirections ε δ), CoordinatisedFunctionField.e ε.2 := by
    change CoordinatisedFunctionField.e δ.2 ≤ ∑ᶠ ε ∈ {ε : Φ.GaussFamilyDirection | Φ.en ε = Φ.en δ ∧ Φ.AreEdgeDirections ε δ}, CoordinatisedFunctionField.e ε.2
    rw [finsum_mem_eq_finite_toFinset_sum _ hS]
    exact Finset.single_le_sum (f := fun ε : Φ.GaussFamilyDirection => CoordinatisedFunctionField.e ε.2) (fun ε _ => le_trans zero_le_one (he ε))
      (hS.mem_toFinset.2 ⟨rfl, ed_refl Φ δ⟩)
  have := he δ
  omega

theorem exists_partner_ne_of_annulus (hN : FunctionAndNormValues₂) (hR : RegionValuesAndResidues) (hC : CharacterMultisetStatement) (hπ : IsResidueMap₂ O π) (hT : IsTreeOfFinset O π T B) (hE : CoordinatisedFunctionField.IsEtaleOutside M B)
    {δ : Φ.GaussFamilyDirection} (hA : IsAnnulusDirection π T (Φ.dw δ)) : ∃ ε, ε ≠ δ ∧ Φ.AreEdgeDirections δ ε := by
  obtain ⟨j, hj, hw⟩ := hA
  have hr : rd π T (T.pa j) (some (π ((T.c j - T.c (T.pa j)) / T.ρ (T.pa j)))) = rd π T j none := by
    simp [rd, hj]
  have key : ∃ j' ξ', rd π T j' ξ' = Φ.dw δ ∧ Φ.en δ ≠ (j', ξ') := by
    by_cases h : Φ.en δ = (j, none)
    · exact ⟨_, _, hr.trans hw.symm, by rw [h]; simp⟩
    · exact ⟨j, none, hw.symm, h⟩
  obtain ⟨j', ξ', hr', hne⟩ := key
  have hREG := hR K k O π hπ T B hT
  obtain ⟨x, hx⟩ := (hREG.2 (Φ.dw δ)).1
  obtain ⟨P, hP, hPδ⟩ := exists_place_specialises_of_mem_region Φ hN hC hπ hT hE δ hx
  obtain ⟨ε, he, hPε⟩ := (hC K k O π hπ T B M Φ hT hE).2.1 P j' ξ' (by rw [hr', hP]; exact hx)
  refine ⟨ε, fun e => ?_, Fa.SpecializesToDirection.edge_of₂ hREG.1 hPδ hPε⟩
  subst e
  exact hne he

theorem exists_direction_of_place (hR : RegionValuesAndResidues) (hC : CharacterMultisetStatement) (hπ : IsResidueMap₂ O π) (hT : IsTreeOfFinset O π T B) (hE : CoordinatisedFunctionField.IsEtaleOutside M B) (P : M.FunctionFieldPlace) :
    ∃ δ : Φ.GaussFamilyDirection, Φ.SpecializesToDirection P δ := by
  obtain ⟨w, hw, -⟩ := (hR K k O π hπ T B hT).1 (CoordinatisedFunctionField.xp P)
  obtain ⟨j, ξ, hj⟩ := exists_rd_eq (π := π) (T := T) w
  obtain ⟨δ, -, h⟩ := (hC K k O π hπ T B M Φ hT hE).2.1 P j ξ (hj ▸ hw)
  exact ⟨δ, h⟩

theorem specialisation_unique_of_not_annulus (hR : RegionValuesAndResidues) (hK : ReductionCountFormula) (hπ : IsResidueMap₂ O π) (hT : IsTreeOfFinset O π T B) (hE : CoordinatisedFunctionField.IsEtaleOutside M B) {P : M.FunctionFieldPlace}
    {δ ε : Φ.GaussFamilyDirection} (hn : ¬ IsAnnulusDirection π T (Φ.dw δ)) (h : Φ.SpecializesToDirection P δ) (h' : Φ.SpecializesToDirection P ε) : δ = ε :=
  (partner_eq_self_of_not_annulus Φ hK hπ hT hE hn (Fa.SpecializesToDirection.edge_of₂ (hR K k O π hπ T B hT).1 h h')).symm

theorem place_eq_of_specialises_of_xp_mem (hR : RegionValuesAndResidues) (hK : ReductionCountFormula) (hπ : IsResidueMap₂ O π) (hT : IsTreeOfFinset O π T B) (hE : CoordinatisedFunctionField.IsEtaleOutside M B) {P Q : M.FunctionFieldPlace}
    {δ : Φ.GaussFamilyDirection} (hP : ∃ b ∈ B, CoordinatisedFunctionField.xp P = some b) (hQ : ∃ b ∈ B, CoordinatisedFunctionField.xp Q = some b) (h : Φ.SpecializesToDirection P δ)
    (h' : Φ.SpecializesToDirection Q δ) : P = Q := by
  obtain ⟨b, hb, eP⟩ := hP
  obtain ⟨b', hb', eQ⟩ := hQ
  have i1 : In O π T (Φ.dw δ) (some b) := eP ▸ h.1
  have i2 : In O π T (Φ.dw δ) (some b') := eQ ▸ h'.1
  have e := hT.one _ b hb b' hb' i1 i2
  subst e
  exact (hK K k O π hπ T B M Φ hT hE).2.1 δ P Q (eP ▸ (region_one_end_and_centre_of_mem hR hπ hT hb i1).2) (eQ.trans eP.symm) h h'

theorem not_annulus_of_specialises_of_xp_mem (hR : RegionValuesAndResidues) (hπ : IsResidueMap₂ O π) (hT : IsTreeOfFinset O π T B) {P : M.FunctionFieldPlace} {δ : Φ.GaussFamilyDirection}
    (hP : ∃ b ∈ B, CoordinatisedFunctionField.xp P = some b) (h : Φ.SpecializesToDirection P δ) : ¬ IsAnnulusDirection π T (Φ.dw δ) := by
  obtain ⟨b, hb, eP⟩ := hP
  exact (region_one_end_and_centre_of_mem hR hπ hT hb (eP ▸ h.1)).1

end

section
variable {K k : Type} [Field K] [CharZero K] [IsAlgClosed K] [Field k] [CharZero k] [IsAlgClosed k]
  {O : ValuationSubring K} {π : K → k} {T : DiscTree₂ K} {B : Finset K} {X : NodalCurve K} (Φ : ∀ a, Fa O π (X.C a) T.c T.ρ)

theorem directionPoint_sigma_injective {a a' : X.V} {δ : (Φ a).GaussFamilyDirection} {δ' : (Φ a').GaussFamilyDirection}
    (h : (⟨⟨a, δ.1⟩, δ.2⟩ : Σ v : Σ a, (Φ a).V, ((Φ v.1).F v.2).FunctionFieldPlace) = ⟨⟨a', δ'.1⟩, δ'.2⟩) :
    (⟨a, δ⟩ : Σ a, (Φ a).GaussFamilyDirection) = ⟨a', δ'⟩ := by
  obtain ⟨v, P⟩ := δ
  obtain ⟨v', P'⟩ := δ'
  simp only [Sigma.mk.injEq] at h
  obtain ⟨⟨rfl, h1⟩, h2⟩ := h
  cases h1
  cases h2
  rfl

theorem directionPoint_injective {a : X.V} {δ δ' : (Φ a).GaussFamilyDirection}
    (h : (⟨⟨a, δ.1⟩, δ.2⟩ : Σ v : Σ a, (Φ a).V, ((Φ v.1).F v.2).FunctionFieldPlace) = ⟨⟨a, δ'.1⟩, δ'.2⟩) : δ = δ' :=
  eq_of_heq (Sigma.mk.inj (directionPoint_sigma_injective Φ h)).2

theorem pq_symm {z w : Σ v : Σ a, (Φ a).V, ((Φ v.1).F v.2).FunctionFieldPlace} (h : VertexPlaceRelation Φ z w) : VertexPlaceRelation Φ w z := by
  rcases h with ⟨a, δ, ε, h1, h2, hne, he⟩ | ⟨P, Q, ⟨η, hP, hQ⟩, h1, h2⟩
  · exact .inl ⟨a, ε, δ, h2, h1, Ne.symm hne, he.symm⟩
  · exact .inr ⟨Q, P, ⟨X.ι η, hQ, by rw [(X.inv η).1]; exact hP⟩, h2, h1⟩

variable {g : ℕ} (hR : RegionValuesAndResidues) (hK : ReductionCountFormula) (hπ : IsResidueMap₂ O π) (hT : IsTreeOfFinset O π T B) (hX : X.IsAdmissibleNodalCurve B g)
include hR hK hπ hT hX

theorem pq_irrefl (z : Σ v : Σ a, (Φ a).V, ((Φ v.1).F v.2).FunctionFieldPlace) : ¬ VertexPlaceRelation Φ z z := by
  rintro (⟨a, δ, ε, h1, h2, hne, -⟩ | ⟨⟨a, P⟩, ⟨a', Q⟩, ⟨η, hP, hQ⟩, ⟨δ, h1, hδ⟩, ⟨ε, h2, hε⟩⟩)
  · exact hne (directionPoint_injective Φ (h1.symm.trans h2))
  · obtain ⟨e1, e2⟩ := Sigma.mk.inj (directionPoint_sigma_injective Φ (h1.symm.trans h2))
    dsimp only at e1
    subst e1
    cases e2
    have nP := hX.2.2.2.2.2 η
    have nQ := hX.2.2.2.2.2 (X.ι η)
    rw [hP] at nP
    rw [hQ] at nQ
    have e := place_eq_of_specialises_of_xp_mem (Φ a) hR hK hπ hT (hX.2.2.2.2.1 a) nP nQ hδ hε
    subst e
    exact (X.inv η).2 (X.inj (hQ.trans hP.symm))

theorem pq_right_unique {z w w' : Σ v : Σ a, (Φ a).V, ((Φ v.1).F v.2).FunctionFieldPlace} (h : VertexPlaceRelation Φ z w) (h' : VertexPlaceRelation Φ z w') : w = w' := by
  rcases h with ⟨a, δ, ε, h1, h2, hne, he⟩ | ⟨⟨a, P⟩, ⟨b, Q⟩, ⟨η, hP, hQ⟩, ⟨δ, h1, hδ⟩, ⟨ε, h2, hε⟩⟩ <;>
  rcases h' with ⟨a', δ', ε', h1', h2', hne', he'⟩ | ⟨⟨a', P'⟩, ⟨b', Q'⟩, ⟨η', hP', hQ'⟩, ⟨δ', h1', hδ'⟩, ⟨ε', h2', hε'⟩⟩
  · obtain ⟨e1, e2⟩ := Sigma.mk.inj (directionPoint_sigma_injective Φ (h1.symm.trans h1'))
    try dsimp only at e1
    subst e1
    cases e2
    rw [h2, h2', direction_partner_unique (Φ a) hK hπ hT (hX.2.2.2.2.1 a) (Ne.symm hne) he (Ne.symm hne') he']
  · exfalso
    obtain ⟨e1, e2⟩ := Sigma.mk.inj (directionPoint_sigma_injective Φ (h1.symm.trans h1'))
    try dsimp only at e1
    subst e1
    cases e2
    have nP := hX.2.2.2.2.2 η'
    rw [hP'] at nP
    exact not_annulus_of_specialises_of_xp_mem (Φ a) hR hπ hT nP hδ' (annulus_of_partner_ne (Φ a) hK hπ hT (hX.2.2.2.2.1 a) hne he)
  · exfalso
    obtain ⟨e1, e2⟩ := Sigma.mk.inj (directionPoint_sigma_injective Φ (h1.symm.trans h1'))
    try dsimp only at e1
    subst e1
    cases e2
    have nP := hX.2.2.2.2.2 η
    rw [hP] at nP
    exact not_annulus_of_specialises_of_xp_mem (Φ a) hR hπ hT nP hδ (annulus_of_partner_ne (Φ a) hK hπ hT (hX.2.2.2.2.1 a) hne' he')
  · obtain ⟨e1, e2⟩ := Sigma.mk.inj (directionPoint_sigma_injective Φ (h1.symm.trans h1'))
    try dsimp only at e1
    subst e1
    cases e2
    have nP := hX.2.2.2.2.2 η
    rw [hP] at nP
    have nP' := hX.2.2.2.2.2 η'
    rw [hP'] at nP'
    have e := place_eq_of_specialises_of_xp_mem (Φ a) hR hK hπ hT (hX.2.2.2.2.1 a) nP nP' hδ hδ'
    subst e
    have e := X.inj (hP.trans hP'.symm)
    subst e
    rw [hQ] at hQ'
    obtain ⟨e3, e4⟩ := Sigma.mk.inj hQ'
    try dsimp only at e3
    subst e3
    cases e4
    have nQ := hX.2.2.2.2.2 (X.ι η)
    rw [hQ] at nQ
    have e := specialisation_unique_of_not_annulus (Φ b) hR hK hπ hT (hX.2.2.2.2.1 b) (not_annulus_of_specialises_of_xp_mem (Φ b) hR hπ hT nQ hε) hε hε'
    subst e
    rw [h2, h2']

theorem finite_setOf_exists_pq (hN : FunctionAndNormValues₂) : {z : Σ v : Σ a, (Φ a).V, ((Φ v.1).F v.2).FunctionFieldPlace | ∃ w, VertexPlaceRelation Φ z w}.Finite := by
  have hREG := hR K k O π hπ T B hT
  have hLf : ({w | IsAnnulusDirection π T w} ∪ ⋃ b ∈ (B : Set K), {w | In O π T w (some b)} : Set (Option (T.I × k))).Finite :=
    finite_setOf_An.union (B.finite_toSet.biUnion fun b _ =>
      Set.Subsingleton.finite fun w₁ h₁ w₂ h₂ => (hREG.1 (some b)).unique h₁ h₂)
  refine (Set.finite_iUnion fun a : X.V => (finite_setOf_dw_mem (Φ a) hN hLf).image
    fun δ => (⟨⟨a, δ.1⟩, δ.2⟩ : Σ v : Σ a, (Φ a).V, ((Φ v.1).F v.2).FunctionFieldPlace)).subset ?_
  rintro z ⟨w, ⟨a, δ, ε, h1, -, hne, he⟩ | ⟨⟨a, P⟩, Q, ⟨η, hP, -⟩, ⟨δ, h1, hδ⟩, -⟩⟩
  · exact Set.mem_iUnion.2 ⟨a, δ, Or.inl (annulus_of_partner_ne (Φ a) hK hπ hT (hX.2.2.2.2.1 a) hne he), h1.symm⟩
  · have nP := hX.2.2.2.2.2 η
    rw [hP] at nP
    obtain ⟨b, hb, eb⟩ := nP
    exact Set.mem_iUnion.2 ⟨a, δ, Or.inr (Set.mem_biUnion (Finset.mem_coe.2 hb) (eb ▸ hδ.1)), h1.symm⟩

end
end ProPGrothendieck.NodalCurveReduction
