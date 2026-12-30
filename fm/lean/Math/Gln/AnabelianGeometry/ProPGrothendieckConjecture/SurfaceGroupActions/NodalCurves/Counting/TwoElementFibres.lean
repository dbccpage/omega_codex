import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Counting.GenusFormulas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.GaussValuation.ResidueMap

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical
theorem cnt_count {α C : Type} {S : Set α} (hS : S.Finite) (c : α → C) (h2 : ∀ a ∈ S, ∃ b ∈ S, b ≠ a ∧ c b = c a)
    (hN : S.ncard ≤ 2 * (c '' S).ncard) {a b d : α} (ha : a ∈ S) (hb : b ∈ S) (hd : d ∈ S) (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d)
    (e1 : c b = c a) (e2 : c d = c a) : False := by
  lift S to Finset α using hS
  rw [← Finset.coe_image, Set.ncard_coe_finset, Set.ncard_coe_finset, Finset.card_eq_sum_card_image c S, mul_comm,
    ← smul_eq_mul, ← Finset.sum_const] at hN
  refine absurd hN (not_le.2 (Finset.sum_lt_sum ?_ ⟨c a, Finset.mem_image_of_mem c ha, ?_⟩))
  · intro y hy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨v, hv, h1, h3⟩ := h2 u hu
    exact Finset.one_lt_card.2 ⟨v, Finset.mem_filter.2 ⟨hv, h3⟩, u, Finset.mem_filter.2 ⟨hu, rfl⟩, h1⟩
  · exact Finset.two_lt_card_iff.2 ⟨a, b, d, Finset.mem_filter.2 ⟨ha, rfl⟩, Finset.mem_filter.2 ⟨hb, e1⟩,
      Finset.mem_filter.2 ⟨hd, e2⟩, ab, ad, bd⟩
variable {K k : Type} [Field K] [CharZero K] [IsAlgClosed K] [Field k] [CharZero k] [IsAlgClosed k] {O : ValuationSubring K} {π : K → k}
  {T : DiscTree₂ K} {B : Finset K} {M : CoordinatisedFunctionField K} (Φ : Fa O π M T.c T.ρ) (hπ : IsResidueMap₂ O π) (hT : IsTreeOfFinset O π T B) (hE : CoordinatisedFunctionField.IsEtaleOutside M B)
include hπ hT hE
theorem cnt_pt (hN : FunctionAndNormValues₂) (hC : CharacterMultisetStatement) (δ : Φ.GaussFamilyDirection) {x : Option K} (hx : In O π T (Φ.dw δ) x) : ∃ P : M.FunctionFieldPlace, CoordinatisedFunctionField.xp P = x ∧ Φ.SpecializesToDirection P δ := by
  by_contra hn
  have h := ((hC K k O π hπ T B M Φ hT hE).2.2 δ).2 x hx
  have hf : {ε : Φ.GaussFamilyDirection | Φ.en ε = Φ.en δ ∧ Φ.AreEdgeDirections ε δ}.Finite := (finite_dw_fibre Φ hN (Φ.dw δ)).subset fun ε h => h.2.1
  have h0 : ∑ᶠ (P : M.FunctionFieldPlace) (_ : CoordinatisedFunctionField.xp P = x ∧ Φ.SpecializesToDirection P δ), CoordinatisedFunctionField.e P = 0 :=
    finsum_eq_zero_of_forall_eq_zero fun P => by rw [finsum_eq_if, if_neg fun h => hn ⟨P, h⟩]
  have h1 := finsum_mem_eq_finite_toFinset_sum (fun ε : Φ.GaussFamilyDirection => CoordinatisedFunctionField.e ε.2) hf
  have h2 : 0 < ∑ ε ∈ hf.toFinset, CoordinatisedFunctionField.e ε.2 :=
    Finset.sum_pos (fun ε _ => lt_of_lt_of_le one_pos ((hN k _).1 ε.2).2.1) ⟨δ, hf.mem_toFinset.2 ⟨rfl, ed_refl Φ δ⟩⟩
  rw [h0] at h
  rw [← h1] at h2
  exact h2.ne h
theorem cnt_dir (hC : CharacterMultisetStatement) (P : M.FunctionFieldPlace) {w : Option (T.I × k)} (hx : In O π T w (CoordinatisedFunctionField.xp P)) : ∃ δ : Φ.GaussFamilyDirection, Φ.dw δ = w ∧ Φ.SpecializesToDirection P δ := by
  obtain ⟨j, ξ, rfl⟩ := exists_rd_eq (π := π) w
  obtain ⟨δ, h1, h2⟩ := (hC K k O π hπ T B M Φ hT hE).2.1 P j ξ hx
  exact ⟨δ, dw_eq_rd_of_en_eq Φ h1, h2⟩
theorem exists_other_end_of_isAnnulusDirection (hN : FunctionAndNormValues₂) (hR : RegionValuesAndResidues) (hC : CharacterMultisetStatement) (δ : Φ.GaussFamilyDirection) (hA : IsAnnulusDirection π T (Φ.dw δ)) : ∃ ε : Φ.GaussFamilyDirection, Φ.en ε ≠ Φ.en δ ∧ Φ.AreEdgeDirections ε δ := by
  have R := hR K k O π hπ T B hT
  obtain ⟨x, hx⟩ := (R.2 (Φ.dw δ)).1
  obtain ⟨P, rfl, hP⟩ := cnt_pt Φ hπ hT hE hN hC δ hx
  obtain ⟨j, hj, e⟩ := hA
  have e' : rd π T j none = rd π T (T.pa j) (some (π ((T.c j - T.c (T.pa j)) / T.ρ (T.pa j)))) := by simp [rd, hj]
  obtain ⟨a, a1, a2⟩ := (hC K k O π hπ T B M Φ hT hE).2.1 P j none (e ▸ hx)
  obtain ⟨b, b1, b2⟩ := (hC K k O π hπ T B M Φ hT hE).2.1 P _ _ (e' ▸ e ▸ hx)
  by_cases h : Φ.en a = Φ.en δ
  · refine ⟨b, ?_, b2.edge_of₂ R.1 hP⟩
    rw [← h, a1, b1]; simp
  · exact ⟨a, h, a2.edge_of₂ R.1 hP⟩
omit hE in
theorem cnt_set (hR : RegionValuesAndResidues) (ha : CNa) {w₀ : Option (T.I × k)} {x₀ : Option K} (h₀ : Ce O π T B w₀ x₀) :
    ∃ (L : Set (Option (T.I × k))) (x : Option (T.I × k) → Option K), w₀ ∈ L ∧ x w₀ = x₀ ∧ L.Finite ∧ (∀ w ∈ L, Ce O π T B w (x w)) ∧ none ∈ L ∧
      (∀ b ∈ B, ∀ w, In O π T w (some b) → w ∈ L) ∧ ∀ δ : Φ.GaussFamilyDirection, CoordinatisedFunctionField.e δ.2 ≠ 1 → Φ.dw δ ∈ L ∨ IsAnnulusDirection π T (Φ.dw δ) := by
  have R := hR K k O π hπ T B hT
  have f1 : {w | ∃ b ∈ B, In O π T w (some b)}.Finite :=
    (B.finite_toSet.biUnion fun b _ => (Set.Subsingleton.finite (s := {w | In O π T w (some b)})
      fun _ h _ h' => (R.1 _).unique h h')).subset fun w ⟨b, hb, h⟩ => Set.mem_biUnion hb h
  have f2 : {δ : Φ.GaussFamilyDirection | CoordinatisedFunctionField.e δ.2 ≠ 1}.Finite := by
    refine (Set.finite_iUnion fun v : Φ.V => (ha k (Φ.F v)).1.image (Sigma.mk v)).subset ?_
    rintro ⟨v, P⟩ h
    exact Set.mem_iUnion.2 ⟨v, P, h, rfl⟩
  refine ⟨(insert none (insert w₀ ({w | ∃ b ∈ B, In O π T w (some b)} ∪ Φ.dw '' {δ : Φ.GaussFamilyDirection | CoordinatisedFunctionField.e δ.2 ≠ 1}))) ∩ {w | ¬ IsAnnulusDirection π T w},
    fun w => if w = w₀ then x₀ else Classical.epsilon (Ce O π T B w), ⟨by simp, h₀.1⟩, by simp,
    (((f1.union (f2.image _)).insert _).insert _).inter_of_left _, ?_, ⟨by simp, ?_⟩, ?_, ?_⟩
  · intro w hw
    by_cases h : w = w₀
    · simpa [h] using h₀
    · simp only [if_neg h]
      exact Classical.epsilon_spec ((R.2 w).2.1 hw.2)
  · rintro ⟨j, hj, e⟩
    simp [rd, hj] at e
  · intro b hb w h
    refine ⟨.inr (.inr (.inl ⟨b, hb, h⟩)), ?_⟩
    rintro ⟨j, -, rfl⟩
    exact hT.lv b hb j h
  · intro δ h
    by_cases hA : IsAnnulusDirection π T (Φ.dw δ)
    · exact .inr hA
    · exact .inl ⟨.inr (.inr (.inr ⟨δ, h, rfl⟩)), hA⟩
theorem cnt_three (hN : FunctionAndNormValues₂) (hR : RegionValuesAndResidues) (hC : CharacterMultisetStatement) (hc : CNc) (he : CNe) {L : Set (Option (T.I × k))} {x : Option (T.I × k) → Option K}
    (hL : L.Finite) (h1 : ∀ w ∈ L, Ce O π T B w (x w)) (h2 : none ∈ L) (h3 : ∀ b ∈ B, ∀ w, In O π T w (some b) → w ∈ L)
    (h4 : ∀ δ : Φ.GaussFamilyDirection, CoordinatisedFunctionField.e δ.2 ≠ 1 → Φ.dw δ ∈ L ∨ IsAnnulusDirection π T (Φ.dw δ)) {δ : Φ.GaussFamilyDirection} (hδ : Φ.dw δ ∈ L ∨ IsAnnulusDirection π T (Φ.dw δ)) {b d : Φ.GaussFamilyDirection ⊕ M.FunctionFieldPlace}
    (hb : Sum.elim (fun ε => Φ.AreEdgeDirections ε δ) (fun P => CoordinatisedFunctionField.xp P ∈ x '' L ∧ Φ.SpecializesToDirection P δ) b)
    (hd : Sum.elim (fun ε => Φ.AreEdgeDirections ε δ) (fun P => CoordinatisedFunctionField.xp P ∈ x '' L ∧ Φ.SpecializesToDirection P δ) d)
    (ab : Sum.inl δ ≠ b) (ad : Sum.inl δ ≠ d) (bd : b ≠ d) : False := by
  have R := hR K k O π hπ T B hT
  set Z : Set Φ.GaussFamilyDirection := {δ : Φ.GaussFamilyDirection | Φ.dw δ ∈ L ∨ IsAnnulusDirection π T (Φ.dw δ)} with hZ
  set Q : Set M.FunctionFieldPlace := {P : M.FunctionFieldPlace | CoordinatisedFunctionField.xp P ∈ x '' L} with hQ
  have fZ : Z.Finite := finite_setOf_dw_mem Φ hN (hL.union finite_setOf_An)
  have fQ : Q.Finite := ((hL.image x).biUnion fun y _ => ((hN K M).2 y).1).subset fun P h => Set.mem_biUnion h rfl
  let c : Φ.GaussFamilyDirection ⊕ M.FunctionFieldPlace → Set Φ.GaussFamilyDirection := Sum.elim (fun δ => {ε | Φ.AreEdgeDirections ε δ}) fun P => {ε | Φ.SpecializesToDirection P ε}
  have cs : ∀ P ε, Φ.SpecializesToDirection P ε → c (.inr P) = c (.inl ε) := fun P ε h =>
    Set.ext fun ζ => ⟨fun a => Fa.SpecializesToDirection.edge_of₂ R.1 a h, fun a => h.ed (Fa.AreEdgeDirections.symm a)⟩
  have key : ∀ b, Sum.elim (fun ε => Φ.AreEdgeDirections ε δ) (fun P => CoordinatisedFunctionField.xp P ∈ x '' L ∧ Φ.SpecializesToDirection P δ) b →
      b ∈ (Sum.inl '' Z ∪ Sum.inr '' Q : Set (Φ.GaussFamilyDirection ⊕ M.FunctionFieldPlace)) ∧ c b = c (.inl δ) := by
    rintro (ε | P) h
    · exact ⟨.inl ⟨ε, by have := h.1; simp only [hZ, Set.mem_ofPred_eq]; rwa [this], rfl⟩, ed_class_eq_iff.2 h⟩
    · exact ⟨.inr ⟨P, h.1, rfl⟩, cs P δ h.2⟩
  refine cnt_count ((fZ.image _).union (fQ.image _)) c ?_ ?_ (.inl ⟨δ, hδ, rfl⟩) (key b hb).1 (key d hd).1 ab ad bd (key b hb).2 (key d hd).2
  · rintro _ (⟨ε, hε, rfl⟩ | ⟨P, ⟨w, hw, hP⟩, rfl⟩)
    · rcases hε with hε | hε
      · obtain ⟨P, p1, p2⟩ := cnt_pt Φ hπ hT hE hN hC ε (h1 _ hε).2.1
        exact ⟨.inr P, .inr ⟨P, ⟨_, hε, p1.symm⟩, rfl⟩, by simp, cs P ε p2⟩
      · obtain ⟨ζ, p1, p2⟩ := exists_other_end_of_isAnnulusDirection Φ hπ hT hE hN hR hC ε hε
        exact ⟨.inl ζ, .inl ⟨ζ, .inr (p2.1 ▸ hε), rfl⟩, fun e => p1 (by rw [Sum.inl_injective e]), ed_class_eq_iff.2 p2⟩
    · obtain ⟨ε, p1, p2⟩ := cnt_dir Φ hπ hT hE hC P (hP ▸ (h1 w hw).2.1)
      exact ⟨.inl ε, .inl ⟨ε, .inl (p1 ▸ hw), rfl⟩, by simp, (cs P ε p2).symm⟩
  · have i1 := hc K k O π hπ T B M Φ hT hE Z fZ
    have i2 := he K k O π hπ T B M Φ hT hE L x hL h1 h2 h3 h4
    have i3 := Set.ncard_union_le (Sum.inl '' Z : Set (Φ.GaussFamilyDirection ⊕ M.FunctionFieldPlace)) (Sum.inr '' Q)
    rw [Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_image_of_injective _ Sum.inr_injective] at i3
    have i4 : ((fun δ => {ε | Φ.AreEdgeDirections ε δ}) '' Z).ncard ≤ (c '' (Sum.inl '' Z ∪ Sum.inr '' Q)).ncard :=
      Set.ncard_le_ncard (by rintro _ ⟨ε, h, rfl⟩; exact ⟨.inl ε, .inl ⟨ε, h, rfl⟩, rfl⟩) (((fZ.image _).union (fQ.image _)).image _)
    have i5 : ∑ v, (2 * (gen k (Φ.F v).F : ℤ) - 2) = -2 * ∑ v, (1 - (gen k (Φ.F v).F : ℤ)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [← hZ, ← hQ, i5] at i2
    omega
omit hπ hT hE in
theorem cnt_of : FunctionAndNormValues₂ → GaussValueGroupApproximation → RegionValuesAndResidues → CharacterMultisetStatement → CNa → CNc → CNe → ReductionCountFormula := by
  intro hN _ hR hC ha hc he K _ _ _ k _ _ _ O π hπ T B M Φ hT hE
  have R := hR K k O π hπ T B hT
  have nA : ¬ IsAnnulusDirection π T (none : Option (T.I × k)) := by
    rintro ⟨j, hj, e⟩
    simp [rd, hj] at e
  obtain ⟨x₀, hx₀⟩ := (R.2 none).2.1 nA
  have c1 : ∀ δ ε, Φ.en δ = Φ.en ε → Φ.AreEdgeDirections δ ε → δ = ε := by
    intro δ ε e h
    by_contra hn
    by_cases hA : IsAnnulusDirection π T (Φ.dw δ)
    · obtain ⟨L, x, -, -, hL, h1, h2, h3, h4⟩ := cnt_set Φ hπ hT hR ha hx₀
      obtain ⟨ζ, p1, p2⟩ := exists_other_end_of_isAnnulusDirection Φ hπ hT hE hN hR hC δ hA
      exact cnt_three Φ hπ hT hE hN hR hC hc he hL h1 h2 h3 h4 (.inr hA) (b := .inl ε) (d := .inl ζ) h.symm p2 (by simpa using hn)
        (fun e' => p1 (by rw [Sum.inl_injective e'])) fun e' => p1 (by rw [e, Sum.inl_injective e'])
    · obtain ⟨y, hy⟩ := (R.2 _).2.1 hA
      obtain ⟨L, x, l1, l2, hL, h1, h2, h3, h4⟩ := cnt_set Φ hπ hT hR ha hy
      obtain ⟨P, p1, p2⟩ := cnt_pt Φ hπ hT hE hN hC δ hy.2.1
      exact cnt_three Φ hπ hT hE hN hR hC hc he hL h1 h2 h3 h4 (.inl l1) (b := .inl ε) (d := .inr P) h.symm
        ⟨⟨_, l1, l2.trans p1.symm⟩, p2⟩ (by simpa using hn) (by simp) (by simp)
  have c2 : ∀ δ P Q, Ce O π T B (Φ.dw δ) (CoordinatisedFunctionField.xp P) → CoordinatisedFunctionField.xp Q = CoordinatisedFunctionField.xp P → Φ.SpecializesToDirection P δ → Φ.SpecializesToDirection Q δ → P = Q := by
    intro δ P Q hy e p q
    by_contra hn
    obtain ⟨L, x, l1, l2, hL, h1, h2, h3, h4⟩ := cnt_set Φ hπ hT hR ha hy
    exact cnt_three Φ hπ hT hE hN hR hC hc he hL h1 h2 h3 h4 (.inl l1) (b := .inr P) (d := .inr Q)
      ⟨⟨_, l1, l2⟩, p⟩ ⟨⟨_, l1, l2.trans e.symm⟩, q⟩ (by simp) (by simp) (by simpa using hn)
  refine ⟨c1, c2, ?_⟩
  obtain ⟨L, x, -, -, hL, h1, h2, h3, h4⟩ := cnt_set Φ hπ hT hR ha hx₀
  have i2 := he K k O π hπ T B M Φ hT hE L x hL h1 h2 h3 h4
  have i1 : {δ : Φ.GaussFamilyDirection | Φ.dw δ ∈ L ∨ IsAnnulusDirection π T (Φ.dw δ)}.ncard = {δ : Φ.GaussFamilyDirection | Φ.dw δ ∈ L}.ncard + {δ : Φ.GaussFamilyDirection | IsAnnulusDirection π T (Φ.dw δ)}.ncard :=
    Set.ncard_union_eq (Set.disjoint_left.2 fun δ h h' => (h1 _ h).1 h') (finite_setOf_dw_mem Φ hN hL) (finite_setOf_dw_mem Φ hN finite_setOf_An)
  choose g g1 g2 using fun (δ : Φ.GaussFamilyDirection) (h : δ ∈ {δ : Φ.GaussFamilyDirection | Φ.dw δ ∈ L}) => cnt_pt Φ hπ hT hE hN hC δ (h1 _ h).2.1
  have i3 : {δ : Φ.GaussFamilyDirection | Φ.dw δ ∈ L}.ncard = {P : M.FunctionFieldPlace | CoordinatisedFunctionField.xp P ∈ x '' L}.ncard := by
    refine Set.ncard_congr g (fun δ h => ⟨_, h, (g1 δ h).symm⟩) (fun δ ε h h' e => ?_) ?_
    · have E : Φ.AreEdgeDirections δ ε := (g2 δ h).edge_of₂ R.1 (e ▸ g2 ε h')
      exact c1 δ ε ((ends_of_region_of_rd_eq hT.sb E.1).resolve_right fun a => (h1 _ h).1 a.1) E
    · rintro P ⟨w, hw, hP⟩
      obtain ⟨ε, rfl, p2⟩ := cnt_dir Φ hπ hT hE hC P (hP ▸ (h1 w hw).2.1)
      exact ⟨ε, hw, (c2 ε P _ (hP ▸ h1 _ hw) ((g1 ε hw).trans hP) p2 (g2 ε hw)).symm⟩
  rw [i1, i3] at i2
  push_cast at i2
  omega
end ProPGrothendieck.NodalCurveReduction
