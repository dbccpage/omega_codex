import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.ChowForm.GenericDensity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.FunctionFields.LogarithmicResidue

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical

section
variable {D : Type} [Field D] {h n : ℕ} (γ : Fin n → Ix h → D)

theorem e2_pb (G : MvPolynomial (Fin n ⊕ Fin n) D) (α β : Ix h → D) :
    e2 (pb γ G) α β = e2 G (fun l => sy (γ l) α) (fun l => sy (γ l) β) := by
  unfold e2 pb
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp]
    congr 1
    cases i <;> simp [sy]

theorem sy_cb_eq_sum_mul_sy (e : Fin n → D) (α : Ix h → D) : sy (cb γ e) α = ∑ l, e l * sy (γ l) α := by
  simp only [sy, cb, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem exists_sy_cb_eq_of_linearIndependent (hγ : LinearIndependent D γ) : ∃ δ : Fin n → Ix h → D, ∀ A l, sy (γ l) (cb δ A) = A l := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Fintype.linearCombination D γ)
    (LinearMap.ker_eq_bot.mpr hγ.fintypeLinearCombination_injective)
  have h1 : ∀ l, g (γ l) = Pi.single l 1 := fun l => by
    have := LinearMap.congr_fun hg (Pi.single l 1)
    simpa using this
  let δ : Fin n → Ix h → D := fun m => Sum.elim (fun i => -g (Pi.single (.inr i) 1) m) fun i => g (Pi.single (.inl i) 1) m
  have h2 : ∀ l m, sy (δ m) (γ l) = -(Pi.single l 1 : Fin n → D) m := fun l m => by
    rw [← h1]
    conv_rhs => rw [pi_eq_sum_univ' (γ l)]
    simp only [map_sum, map_add, Pi.add_apply, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_sum_type, sy, δ,
      Sum.elim_inl, Sum.elim_inr, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  refine ⟨δ, fun A l => ?_⟩
  have h3 : ∀ u v : Ix h → D, sy u v = -sy v u := fun u v => by
    simp only [sy, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h3, sy_cb_eq_sum_mul_sy]
  simp [h2, Pi.single_apply]

theorem isWeightedHomogeneous_aeval₂ {σ τ M : Type} [AddCommMonoid M] {w : σ → M} {w' : τ → M} {m : M} {G : MvPolynomial σ D}
    (hG : G.IsWeightedHomogeneous w m) (f : σ → MvPolynomial τ D) (hf : ∀ i, (f i).IsWeightedHomogeneous w' (w i)) :
    (MvPolynomial.aeval f G).IsWeightedHomogeneous w' m := by
  rw [G.as_sum, map_sum]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun d hd => ?_
  rw [MvPolynomial.aeval_monomial, ← hG (MvPolynomial.mem_support_iff.mp hd), Finsupp.weight_apply]
  exact (MvPolynomial.IsWeightedHomogeneous.prod _ _ _ fun i _ => (hf i).pow _).C_mul _

theorem bi_pb_of_linearIndependent [Infinite D] (hγ : LinearIndependent D γ) {r : ℕ} {G : MvPolynomial (Fin n ⊕ Fin n) D} (hG : IsSymmetricBihomogeneous r G) :
    IsSymmetricBihomogeneous r (pb γ G) := by
  obtain ⟨δ, hδ⟩ := exists_sy_cb_eq_of_linearIndependent γ hγ
  refine ⟨fun h0 => hG.1 (MvPolynomial.funext fun x => ?_), isWeightedHomogeneous_aeval₂ hG.2.1 _ fun i => ?_, ?_⟩
  · have := e2_pb γ G (cb δ (x ∘ Sum.inl)) (cb δ (x ∘ Sum.inr))
    simp only [hδ, h0, e2, map_zero] at this
    rw [map_zero, this]
    congr 2
    funext s
    cases s <;> rfl
  · have hX := fun s (c : D) => (MvPolynomial.isWeightedHomogeneous_X D
      (Sum.elim (fun _ : Ix h => ((1, 0) : ℕ × ℕ)) fun _ : Ix h => (0, 1)) s).C_mul c
    cases i <;> simp only [Sum.elim_inl, Sum.elim_inr, sy, Function.comp]
    · exact MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i _ => (hX (.inl (.inr i)) _).sub (hX (.inl (.inl i)) _)
    · exact MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i _ => (hX (.inr (.inr i)) _).sub (hX (.inr (.inl i)) _)
  · conv_rhs => rw [← hG.2.2]
    unfold pb
    rw [MvPolynomial.aeval_rename, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    congr 2
    funext s
    cases s <;> simp [sy]

theorem bi_smul_of_ne_zero {J : Type} {r : ℕ} {G : MvPolynomial (J ⊕ J) D} (hG : IsSymmetricBihomogeneous r G) {c : D} (hc : c ≠ 0) : IsSymmetricBihomogeneous r (c • G) :=
  ⟨smul_ne_zero hc hG.1, by rw [MvPolynomial.smul_eq_C_mul]; exact hG.2.1.C_mul _, by rw [map_smul, hG.2.2]⟩

theorem bi_map {E J : Type} [Field E] (j : D →+* E) {r : ℕ} {G : MvPolynomial (J ⊕ J) D} (hG : IsSymmetricBihomogeneous r G) : IsSymmetricBihomogeneous r (G.map j) :=
  ⟨fun h0 => hG.1 (MvPolynomial.map_injective j j.injective (by rw [h0, map_zero])),
    fun d hd => hG.2.1 fun h0 => hd (by rw [MvPolynomial.coeff_map, h0, map_zero]),
    by rw [← MvPolynomial.map_rename, hG.2.2]⟩

theorem e2_map_comp {E J : Type} [Field E] (j : D →+* E) (G : MvPolynomial (J ⊕ J) D) (a b : J → D) :
    e2 (G.map j) (j ∘ a) (j ∘ b) = j (e2 G a b) := by
  unfold e2
  rw [MvPolynomial.map_eval, Sum.comp_elim]
end

section
variable {C₀ C J : Type} [Field C₀] [Infinite C₀] [Field C] (j : C₀ →+* C) {h : ℕ} {γ : Fin h → Ix h → C}
  (e : J → Fin h → C₀) {L : J → J → Prop} {F₀ : MvPolynomial (Fin h ⊕ Fin h) C₀}

theorem cf_smul_pb_map (hγ : LinearIndependent C γ) (H1 : IsSymmetricBihomogeneous (2 * h - 2) F₀)
    (H2 : ∀ z a b, ∑ l, e z l * a l = 0 → ∑ l, e z l * b l = 0 → e2 F₀ a b = 0)
    (H3 : ∀ a (z : Fin (2 * h - 2) → J), z.Injective → (∀ i, ∑ l, e (z i) l * a l = 0) →
      (∀ i, ∃ w, L (z i) w ∧ ∑ l, e w l * a l ≠ 0) → ∃ c, ∀ b, e2 F₀ a b = c * ∏ i, ∑ l, e (z i) l * b l)
    {c : C} (hc : c ≠ 0) : IsChowFormOf (c • pb γ (F₀.map j)) (fun z => cb γ fun l => j (e z l)) Eq L := by
  have : Infinite C := Infinite.of_injective j j.injective
  have hs : ∀ α β, e2 (c • pb γ (F₀.map j)) α β = c * e2 (F₀.map j) (fun l => sy (γ l) α) (fun l => sy (γ l) β) :=
    fun α β => by rw [← e2_pb]; exact MvPolynomial.smul_eval _ _ _
  refine ⟨⟨bi_smul_of_ne_zero (bi_pb_of_linearIndependent γ hγ (bi_map j H1)) hc, ?_⟩, fun α z hz hi hw => ?_⟩
  · rintro _ ⟨z, rfl⟩ α β hα hβ
    rw [sy_cb_eq_sum_mul_sy] at hα hβ
    rw [hs, eq_zero_on_subspace_of_rational_points j (I := Unit) (fun _ => e z) (isPolynomialAlongLines_e2_left _ _) (fun a ha => ?_) _ fun _ => hα, mul_zero]
    refine eq_zero_on_subspace_of_rational_points j (I := Unit) (fun _ => e z) (isPolynomialAlongLines_e2_right _ _) (fun b hb => ?_) _ fun _ => hβ
    rw [e2_map_comp, H2 z a b (ha ()) (hb ()), map_zero]
  · simp only [sy_cb_eq_sum_mul_sy] at hz hw
    choose w hL hw using hw
    have key : ∀ (B B' : Fin h → C) (u : C), ∏ i, ∑ l, j (e (z i) l) * B l = u * ∏ i, ∑ l, j (e (z i) l) * B' l →
        e2 (F₀.map j) (fun l => sy (γ l) α) B = u * e2 (F₀.map j) (fun l => sy (γ l) α) B' := by
      intro B B' u hu
      have := eq_zero_on_subspace_of_rational_points j (fun i => e (z i))
        (isPolynomialAlongLines_mul (isPolynomialAlongLines_sub (isPolynomialAlongLines_e2_left (F₀.map j) B) (isPolynomialAlongLines_mul (isPolynomialAlongLines_const u) (isPolynomialAlongLines_e2_left (F₀.map j) B')))
          (isPolynomialAlongLines_prod fun i => isPolynomialAlongLines_linear fun l => j (e (w (z i)) l))) (fun a ha => ?_) _ hz
      · exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (Finset.prod_ne_zero_iff.mpr fun i _ => hw _))
      refine mul_eq_zero.mpr (or_iff_not_imp_right.mpr fun hn => ?_)
      obtain ⟨c', hc'⟩ := H3 a z (fun i i' => hi i i') ha fun i => ⟨w (z i), hL _, fun h0 =>
        Finset.prod_ne_zero_iff.mp hn i (Finset.mem_univ _) (by simpa using congrArg j h0)⟩
      have h4 : ∀ B, e2 (F₀.map j) (j ∘ a) B = j c' * ∏ i, ∑ l, j (e (z i) l) * B l := fun B =>
        sub_eq_zero.mp (eq_zero_of_rational_points j (isPolynomialAlongLines_sub (isPolynomialAlongLines_e2_right (F₀.map j) (j ∘ a)) (isPolynomialAlongLines_mul (isPolynomialAlongLines_const (j c'))
          (isPolynomialAlongLines_prod fun i => isPolynomialAlongLines_linear fun l => j (e (z i) l)))) (fun b => by rw [e2_map_comp, hc']; simp) B)
      rw [h4, h4, hu]
      ring
    unfold VectorTupleCondition
    simp only [Function.comp, sy_cb_eq_sum_mul_sy, hs]
    by_cases h0 : ∃ B' : Fin h → C, ∏ i, ∑ l, j (e (z i) l) * B' l ≠ 0
    · obtain ⟨B', h0⟩ := h0
      refine ⟨c * e2 (F₀.map j) (fun l => sy (γ l) α) B' / ∏ i, ∑ l, j (e (z i) l) * B' l, fun β => ?_⟩
      rw [key _ B' _ (div_mul_cancel₀ _ h0).symm]
      ring
    · push Not at h0
      exact ⟨0, fun β => by rw [key _ 0 0 (by rw [h0, zero_mul])]; ring⟩

theorem eq_smul_of_both_forms (hU : FormUniquenessStatement) (hγ : LinearIndependent C γ)
    (H4 : VectorSetCondition {α : Ix h → C₀ | ∃ z : Fin (2 * h - 2) → J, z.Injective ∧ (∀ i, ∑ l, e (z i) l * α (.inr l) = 0) ∧
      ∀ w, ∃ w', L w w' ∧ ∑ l, e w' l * α (.inr l) ≠ 0}) {F F' : MvPolynomial (Ix h ⊕ Ix h) C}
    (hF : IsChowFormOf F (fun z => cb γ fun l => j (e z l)) Eq L) (hF' : IsChowFormOf F' (fun z => cb γ fun l => j (e z l)) Eq L) :
    ∃ c : C, c ≠ 0 ∧ F = c • F' := by
  have : Infinite C := Infinite.of_injective j j.injective
  refine hU C _ _ F F' hF.1.1 hF'.1.1 fun α β β' => ?_
  obtain ⟨δ, hδ⟩ := exists_sy_cb_eq_of_linearIndependent γ hγ
  let g : (Ix h → C) → Ix h → C := fun u => α + (1 : C) • cb δ fun l => u (.inr l) - sy (γ l) α
  have hg : ∀ u l, sy (γ l) (g u) = u (.inr l) := fun u l => by rw [sy_add_smul_right, hδ]; ring
  have := eq_zero_of_vanishing_on_generic_set j H4 (isPolynomialAlongLines_comp (isPolynomialAlongLines_sub (isPolynomialAlongLines_mul (isPolynomialAlongLines_e2_left F β) (isPolynomialAlongLines_e2_left F' β')) (isPolynomialAlongLines_mul (isPolynomialAlongLines_e2_left F β') (isPolynomialAlongLines_e2_left F' β)))
    g fun x v => ⟨cb δ fun l => v (.inr l), fun t => ?_⟩) ?_ (Sum.elim 0 fun l => sy (γ l) α)
  · simpa [g, cb, sub_eq_zero] using this
  · simp only [g, cb, add_assoc, Finset.smul_sum, ← Finset.sum_add_distrib, smul_smul, ← add_smul]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by congr 1; simp; ring
  · rintro a ⟨z, hi, hz, hw⟩
    have h1 : ∀ w, sy (cb γ fun l => j (e w l)) (g (j ∘ a)) = j (∑ l, e w l * a (.inr l)) := fun w => by
      simp [sy_cb_eq_sum_mul_sy, hg]
    have h2 : ∀ G, IsChowFormOf G (fun z => cb γ fun l => j (e z l)) Eq L → VectorTupleCondition G (g (j ∘ a)) _ := fun G hG =>
      hG.2 _ z (fun i => by rw [h1, hz, map_zero]) (fun i i' h => hi h) fun w => by
        obtain ⟨w', h3, h4⟩ := hw w
        exact ⟨w', h3, by rw [h1]; exact (map_ne_zero j).mpr h4⟩
    obtain ⟨c, hc⟩ := h2 F hF
    obtain ⟨c', hc'⟩ := h2 F' hF'
    simp only [hc, hc']
    ring
end

section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {X : NodalCurve k} {B : Finset k} {h : ℕ}

theorem not_node_and_order_one_zero (hA : X.IsAdmissibleNodalCurve B h) {z : X.Pt} (hz : CoordinatisedFunctionField.LiesOutside z.2 B) : z ∉ Set.range X.nd ∧ formOrder₂ z.2 (1 : (X.C z.1).F) = 0 := by
  constructor
  · rintro ⟨η, rfl⟩
    obtain ⟨b, hb, h1⟩ := hA.2.2.2.2.2 η
    exact hz.2 (((xp_eq_some_iff_mem_and_ev_eq _ _).mp h1).2 ▸ hb)
  · rw [ordw_one_of_xp_eq_some ((xp_eq_some_iff_mem_and_ev_eq _ _).mpr ⟨hz.1, rfl⟩), hA.2.2.2.2.1 _ _ hz, sub_self]

theorem lo_eq_ord_of_ne_zero (hA : X.IsAdmissibleNodalCurve B h) {z : X.Pt} (hz : CoordinatisedFunctionField.LiesOutside z.2 B) {f : X.Fn} (hf : f z.1 ≠ 0) : NodalCurve.lo f z = ord z.2 (f z.1) := by
  rw [NodalCurve.lo, if_neg (not_node_and_order_one_zero hA hz).1, ordw_eq_ord_add_ordw_one _ hf, (not_node_and_order_one_zero hA hz).2, add_zero, add_zero]

theorem mem_place_of_mem_W (hA : X.IsAdmissibleNodalCurve B h) {z : X.Pt} (hz : CoordinatisedFunctionField.LiesOutside z.2 B) {f : X.Fn} (hf : f ∈ X.W) : f z.1 ∈ z.2.1 := by
  rw [mem_place_iff_ord_nonneg₂, or_iff_not_imp_left]
  intro h0
  rw [← lo_eq_ord_of_ne_zero hA hz h0]
  exact (hf.1 z).resolve_left h0

theorem zr_iff_ev_eq_zero (hA : X.IsAdmissibleNodalCurve B h) {z : X.Pt} (hz : CoordinatisedFunctionField.LiesOutside z.2 B) {f : X.Fn} (hf : f ∈ X.W) : NodalCurve.NodalVanishesAt f z ↔ NodalCurve.ev f z = 0 := by
  rw [NodalCurve.ev, place_ev_eq_zero_iff _ (mem_place_of_mem_W hA hz hf), valuation_lt_one_iff_ord_pos₂, NodalCurve.NodalVanishesAt]
  exact or_congr_right' fun h0 => by rw [lo_eq_ord_of_ne_zero hA hz h0]

omit [CharZero k] [IsAlgClosed k] in
theorem basis_combination_mem {ω : Fin h → X.Fn} (hω : NodalCurve.FormTupleCondition ω) (a : Fin h → k) : (∀ l, ω l ∈ X.W) ∧ ∑ l, a l • ω l ∈ X.W := by
  rw [← hω.2]
  exact ⟨fun l => Submodule.subset_span ⟨l, rfl⟩,
    Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)⟩

theorem ev_sum_smul_basis (hA : X.IsAdmissibleNodalCurve B h) {ω : Fin h → X.Fn} (hω : NodalCurve.FormTupleCondition ω) {z : X.Pt} (hz : CoordinatisedFunctionField.LiesOutside z.2 B) (a : Fin h → k) :
    NodalCurve.ev (∑ l, a l • ω l) z = ∑ l, NodalCurve.ev (ω l) z * a l := by
  have h1 := fun l => mem_place_of_mem_W hA hz ((basis_combination_mem hω a).1 l)
  simp only [NodalCurve.ev, Finset.sum_apply, Pi.smul_apply]
  rw [place_ev_sum₂ _ _ fun l _ => smul_mem_place _ _ (h1 l)]
  exact Finset.sum_congr rfl fun l _ => by rw [place_ev_smul _ _ (h1 l), mul_comm]

theorem finite_setOf_not_of (X : NodalCurve k) (B : Finset k) : {z : X.Pt | ¬ CoordinatisedFunctionField.LiesOutside z.2 B}.Finite := by
  refine (Set.finite_iUnion fun v : X.V => ((Finset.insertNone B).finite_toSet.biUnion fun x _ =>
    finite_places_over_point (M := X.C v) x).image (Sigma.mk v)).subset ?_
  rintro ⟨v, P⟩ hz
  simp only [Set.mem_iUnion]
  refine ⟨v, P, ?_, rfl⟩
  simp only [Set.mem_iUnion]
  refine ⟨_, ?_, rfl⟩
  rw [Finset.mem_coe, Finset.mem_insertNone]
  intro a ha
  obtain ⟨h1, h2⟩ := (xp_eq_some_iff_mem_and_ev_eq _ _).mp ha
  by_contra h3
  exact hz ⟨h1, h2 ▸ h3⟩

theorem card_eq_and_lo_eq_of_gf (hS : GraphSumStatement) (hG : DualisingSheafSections) (hA : X.IsAdmissibleNodalCurve B h) (hq : X.G.IsConnectedWithoutBridges) (h2 : 2 ≤ h) {f : X.Fn} {n : ℕ} {z : Fin n → X.Pt}
    (hf : NodalCurve.HasSimpleOrdinaryZeros f z) : n = 2 * h - 2 ∧ ∀ w : X.Pt, f w.1 ≠ 0 ∧ NodalCurve.lo f w = if w ∈ Set.range z then 1 else 0 := by
  have hb := ((hS X.G).2 hA.1 hq (by rw [hA.2.2.1]; omega)).2 hA.2.1
  have hl : ∀ v, X.G.GraphVertexCondition v := fun v => by
    rw [(hS X.G).1]
    have := hA.2.1 v
    simpa only [GenusWeightedGraph.dp, GenusWeightedGraph.dg, hb, not_false_iff, and_true] using this
  have h1 : ∀ w : X.Pt, f w.1 ≠ 0 ∧ NodalCurve.lo f w = if w ∈ Set.range z then 1 else 0 := fun w => by
    obtain ⟨h3, h4⟩ := hf.2.2 w (hl _)
    refine ⟨h3, ?_⟩
    rw [NodalCurve.lo, h4]
    by_cases h5 : w ∈ Set.range z
    · obtain ⟨i, rfl⟩ := h5
      rw [if_neg (hf.2.1 i).2.1, if_pos ⟨i, rfl⟩, if_pos ⟨i, rfl⟩, add_zero]
    · rw [if_neg h5, if_neg h5]
      by_cases h6 : w ∈ Set.range X.nd
      · rw [if_pos h6, if_pos (h6.imp fun η h => ⟨h, hb η⟩)]; rfl
      · rw [if_neg h6, if_neg fun h => h6 (h.imp fun η h => h.1)]; rfl
  refine ⟨?_, h1⟩
  have h3 : ∀ v : X.V, X.G.dg v = ∑ i, if (z i).1 = v then (1 : ℤ) else 0 := fun v => by
    have := infinite_places₂ (M := X.C v)
    obtain ⟨P⟩ : Nonempty (X.C v).FunctionFieldPlace := inferInstance
    rw [← (hG k X).2.2.2.1 f v (h1 ⟨v, P⟩).1]
    have h4 : ∀ P, NodalCurve.lo f ⟨v, P⟩ = ∑ i, if z i = ⟨v, P⟩ then (1 : ℤ) else 0 := fun P => by
      rw [(h1 _).2]
      split_ifs with h5
      · obtain ⟨i, hi⟩ := h5
        simp [← hi, hf.1.eq_iff]
      · exact (Finset.sum_eq_zero fun i _ => if_neg fun h => h5 ⟨i, h⟩).symm
    simp only [h4]
    rw [finsum_sum_comm]
    · refine Finset.sum_congr rfl fun i _ => ?_
      generalize z i = w
      obtain ⟨u, Q⟩ := w
      by_cases h5 : u = v
      · subst h5
        rw [finsum_eq_single _ Q]
        · simp
        · exact fun P hP => if_neg fun h => hP (sigma_mk_injective (β := fun v => (X.C v).FunctionFieldPlace) h).symm
      · simp [h5]
    · intro i _
      refine ((Set.finite_singleton (z i)).preimage (f := Sigma.mk v) sigma_mk_injective.injOn).subset fun P hP => ?_
      by_contra h5
      exact hP (if_neg fun h => h5 h.symm)
  have h4 : X.G.eu = n := by
    change ∑ v : X.V, X.G.dg v = n
    simp only [h3]
    rw [Finset.sum_comm]
    simp
  have := hA.2.2.1
  omega
end

theorem chu_of_pencilStatement_unq : FunctionAndNormValues₂ → GraphSumStatement → DualisingSheafSections → ReductionCombinedStatement → PencilStatement → FormUniquenessStatement → ChowFormUnique := by
  intro _ hS hG hL hP hU C₀ C _ _ _ _ j X B h ω γ y F₀ F hA hq h2 hω hγ hy hC
  have hy' : (fun z : {z : X.Pt // CoordinatisedFunctionField.LiesOutside z.2 B} => y z) = fun z => cb γ fun l => j (NodalCurve.ev (ω l) z.1) :=
    funext fun z => hy z.1 z.2
  have hW := fun a => (basis_combination_mem hω a).2
  have hz : ∀ (z : {z : X.Pt // CoordinatisedFunctionField.LiesOutside z.2 B}) (a : Fin h → C₀), NodalCurve.NodalVanishesAt (∑ l, a l • ω l) z.1 ↔ ∑ l, NodalCurve.ev (ω l) z.1 * a l = 0 :=
    fun z a => by rw [zr_iff_ev_eq_zero hA z.2 (hW a), ev_sum_smul_basis hA hω z.2]
  have hcf : ∀ c : C, c ≠ 0 → DoubledVariablePolynomialCondition X B y (c • pb γ (F₀.map j)) := fun c hc => by
    unfold DoubledVariablePolynomialCondition
    rw [hy']
    refine cf_smul_pb_map j (fun (z : {z : X.Pt // CoordinatisedFunctionField.LiesOutside z.2 B}) l => NodalCurve.ev (ω l) z.1) hγ hC.1
      (fun z a b ha hb => (hC.2.1 a b).mpr ⟨z.1, (hz z a).mpr ha, (hz z b).mpr hb⟩) (fun a z hi h0 hw => ?_) hc
    have hi' : (fun i => (z i).1).Injective := Subtype.val_injective.comp hi
    have h3 := hL C₀ X _ (fun i => (z i).1) _ (hW a) hA.1 hA.2.1 (by rw [hA.2.2.1]; omega) (by omega) hi' fun i => by
      obtain ⟨w, h4, h5⟩ := hw i
      refine ⟨fun h6 => h5 ((hz w a).mp (Or.inl ?_)), (hz _ a).mpr (h0 i), (not_node_and_order_one_zero hA (z i).2).1⟩
      rw [← h4]
      exact h6
    obtain ⟨c', -, hc'⟩ := hC.2.2 a _ hi' (fun w => ⟨h3 w, by rintro ⟨i, rfl⟩; exact (hz _ a).mpr (h0 i)⟩) fun i =>
      ⟨(not_node_and_order_one_zero hA (z i).2).1, by rw [NodalCurve.lo, if_neg (not_node_and_order_one_zero hA (z i).2).1, add_zero]; exact (not_node_and_order_one_zero hA (z i).2).2⟩
    exact ⟨c', fun b => by rw [hc']; simp only [ev_sum_smul_basis hA hω (z _).2]⟩
  refine ⟨fun hF => ?_, by rintro ⟨c, hc, rfl⟩; exact hcf c hc⟩
  have hF' := hcf 1 one_ne_zero
  rw [one_smul] at hF'
  unfold DoubledVariablePolynomialCondition at hF hF'
  rw [hy'] at hF hF'
  refine eq_smul_of_both_forms j (fun (z : {z : X.Pt // CoordinatisedFunctionField.LiesOutside z.2 B}) l => NodalCurve.ev (ω l) z.1) hU hγ ?_ hF hF'
  obtain ⟨N, h0, hN⟩ := hP C₀ X h ω hA.1 hq h2 hω (fun l => Pi.single (.inl l) 1) _
    ((Pi.linearIndependent_single_one (Ix h) C₀).comp Sum.inl Sum.inl_injective) (finite_setOf_not_of X B)
  refine ⟨N, h0, fun b hb => ?_⟩
  obtain ⟨N', h0', hN'⟩ := hN b hb
  refine ⟨N', h0', fun a ha => (hN' a ha).mono fun t => ?_⟩
  generalize a + t • b = α
  rintro ⟨n, z, hf, hs⟩
  have e : ∀ l, sy (Pi.single (.inl l) 1 : Ix h → C₀) α = α (.inr l) := fun l => by simp [sy, Pi.single_apply]
  simp only [e] at hf
  obtain ⟨rfl, h1⟩ := card_eq_and_lo_eq_of_gf hS hG hA hq h2 hf
  refine ⟨fun i => ⟨z i, not_not.mp (hs i)⟩, fun i i' h => hf.1 (congrArg Subtype.val h), fun i => (hz _ _).mp (Or.inr ?_), fun w => ?_⟩
  · rw [(h1 _).2, if_pos ⟨i, rfl⟩]
    exact one_pos
  · have := infinite_places₂ (M := X.C w.1.1)
    obtain ⟨P, hP⟩ := (((finite_setOf_not_of X B).union (Set.finite_range z)).preimage (f := Sigma.mk w.1.1)
      sigma_mk_injective.injOn).infinite_compl.nonempty
    refine ⟨⟨⟨_, P⟩, not_not.mp fun h => hP (Or.inl h)⟩, rfl, fun h => ?_⟩
    have h4 := ((hz _ _).mpr h).resolve_left (h1 _).1
    rw [(h1 _).2, if_neg fun h => hP (Or.inr h)] at h4
    exact lt_irrefl _ h4

end ProPGrothendieck.NodalCurveReduction
