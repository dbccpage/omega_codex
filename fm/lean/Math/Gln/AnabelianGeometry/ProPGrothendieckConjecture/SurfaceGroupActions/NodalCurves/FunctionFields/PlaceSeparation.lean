import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.FunctionFields.LogarithmicResidue

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : CoordinatisedFunctionField k}

theorem aff_poles (f : M.F) : {P : M.FunctionFieldPlace | f ∉ P.1}.Finite :=
  (ord_finite (k := k) f).subset fun P hP => by
    intro h
    exact hP ((mem_iff_ord P f).mpr (le_of_eq (Eq.symm h)))

theorem second_order_ode_solutions_mem_span_pair (a b c : M.F) (hn : ¬ (a = 0 ∧ b = 0 ∧ c = 0)) : ∃ u v : M.F, ∀ f : M.F,
    a * f + b * dx k M.F f + c * dx k M.F (dx k M.F f) = 0 → f ∈ Submodule.span k ({u, v} : Set M.F) := by
  set D := dx k M.F with hD
  by_cases h0 : ∃ u : M.F, u ≠ 0 ∧ a * u + b * D u + c * D (D u) = 0
  swap
  · refine ⟨0, 0, fun f hf => ?_⟩
    have : f = 0 := by_contra fun h => h0 ⟨f, h, hf⟩
    rw [this]; exact zero_mem _
  obtain ⟨u, hu, eu⟩ := h0
  have red : ∀ f : M.F, a * f + b * D f + c * D (D f) = 0 →
      (b * u + 2 * c * D u) * D (f / u) + c * u * D (D (f / u)) = 0 := by
    intro f hf
    obtain ⟨g, rfl⟩ : ∃ g, f = u * g := ⟨f / u, by field_simp⟩
    rw [mul_div_cancel_left₀ _ hu]
    simp only [Derivation.leibniz, map_add, smul_eq_mul] at hf
    linear_combination hf - g * eu
  by_cases h1 : ∃ v : M.F, D (v / u) ≠ 0 ∧ a * v + b * D v + c * D (D v) = 0
  swap
  · refine ⟨u, u, fun f hf => ?_⟩
    have : D (f / u) = 0 := by_contra fun h => h1 ⟨f, h, hf⟩
    obtain ⟨s, hs⟩ := exists_const_of_dx_eq_zero this
    refine Submodule.mem_span_pair.mpr ⟨s, 0, ?_⟩
    rw [zero_smul, add_zero, Algebra.smul_def, ← hs]; field_simp
  obtain ⟨v, hv, ev⟩ := h1
  have rv := red v ev
  have hc : c ≠ 0 := by
    rintro rfl
    simp only [mul_zero, zero_mul, add_zero, mul_eq_zero, hu, hv, or_false] at rv
    subst rv
    simp only [zero_mul, add_zero, mul_eq_zero, hu, or_false] at eu
    exact hn ⟨eu, rfl, rfl⟩
  refine ⟨u, v, fun f hf => ?_⟩
  have rf := red f hf
  have : D (D (f / u) / D (v / u)) = 0 := by
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    apply mul_eq_zero_of_right
    apply mul_left_cancel₀ (mul_ne_zero hc hu)
    linear_combination D (v / u) * rf - D (f / u) * rv
  obtain ⟨s, hs⟩ := exists_const_of_dx_eq_zero this
  have : D (f / u - s • (v / u)) = 0 := by
    rw [map_sub, Derivation.map_smul, Algebra.smul_def, ← hs]; field_simp; ring
  obtain ⟨t, ht⟩ := exists_const_of_dx_eq_zero this
  refine Submodule.mem_span_pair.mpr ⟨t, s, ?_⟩
  rw [Algebra.smul_def, ← ht, Algebra.smul_def, Algebra.smul_def]; field_simp; ring

theorem aff_rows {J : Type} (f : J → M.F) (h3 : 3 ≤ Module.finrank k (Submodule.span k (Set.range f))) :
    LinearIndependent M.F fun (e : Fin 3) (i : J) => (dx k M.F)^[e] (f i) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hn
  obtain ⟨u, v, h⟩ := second_order_ode_solutions_mem_span_pair (k := k) (g 0) (g 1) (g 2) (by
    rintro ⟨h0, h1, h2⟩
    apply hn
    intro i
    fin_cases i <;> assumption)
  have le : Submodule.span k (Set.range f) ≤ Submodule.span k (({u, v} : Finset M.F) : Set M.F) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have := congrFun hg i
    simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    simpa using h (f i) this
  have h1 := Submodule.finrank_mono le
  have h2 := finrank_span_finset_le_card (R := k) ({u, v} : Finset M.F)
  have h4 : ({u, v} : Finset M.F).card ≤ 2 := Finset.card_le_two
  unfold Set.finrank at h2
  omega

theorem aff_ind {I J : Type} [Fintype I] [Fintype J] (r : I → J → M.F) (hr : LinearIndependent M.F r) :
    {P : M.FunctionFieldPlace | ¬ LinearIndependent k fun e i => CoordinatisedFunctionField.ev P (r e i)}.Finite := by
  obtain ⟨G, hG⟩ := (Fintype.linearCombination M.F r).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.mpr fun g hg => funext (Fintype.linearIndependent_iff.mp hr g
      (by rwa [Fintype.linearCombination_apply] at hg)))
  have key : ∀ e e', ∑ i, r e i * G (Pi.single i 1) e' = if e' = e then 1 else 0 := by
    intro e e'
    have h1 := congrFun (LinearMap.congr_fun hG (Pi.single e 1)) e'
    simp only [LinearMap.comp_apply, Fintype.linearCombination_apply_single, one_smul, LinearMap.id_apply] at h1
    rw [← Pi.single_apply, ← h1]
    conv_rhs => rw [pi_eq_sum_univ' (r e), map_sum]
    simp [Finset.sum_apply]
  refine ((Set.finite_iUnion fun e => Set.finite_iUnion fun i => aff_poles (r e i)).union
    (Set.finite_iUnion fun e => Set.finite_iUnion fun i => aff_poles (G (Pi.single i 1) e))).subset fun P hP => ?_
  by_contra hn
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists, not_not] at hn
  apply hP
  rw [Fintype.linearIndependent_iff]
  intro g hg e'
  have k2 : ∀ e, ∑ i, CoordinatisedFunctionField.ev P (r e i) * CoordinatisedFunctionField.ev P (G (Pi.single i 1) e') = if e' = e then 1 else 0 := by
    intro e
    have := congrArg (CoordinatisedFunctionField.ev P) (key e e')
    rw [place_ev_sum₂ P _ fun i _ => P.1.mul_mem _ _ (hn.1 e i) (hn.2 e' i)] at this
    simp only [place_ev_mul₂ P (hn.1 _ _) (hn.2 _ _)] at this
    rw [this]
    split_ifs
    · exact place_ev_one P
    · exact place_ev_zero₂ P
  have : g e' = ∑ e, g e * ∑ i, CoordinatisedFunctionField.ev P (r e i) * CoordinatisedFunctionField.ev P (G (Pi.single i 1) e') := by
    simp [k2]
  rw [this]
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  have := congrFun hg i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
  rw [← Finset.sum_mul, this, zero_mul]

theorem aff_ord (A : Set M.F) (hA : ∀ a ∈ A, dx k M.F a ∈ A) (P Q : M.FunctionFieldPlace) (hP : formOrder₂ P (1 : M.F) = 0) (hQ : formOrder₂ Q (1 : M.F) = 0)
    (h : ∀ a ∈ A, CoordinatisedFunctionField.ev P a = CoordinatisedFunctionField.ev Q a) (n : ℕ) : ∀ a ∈ A, a ≠ 0 → ord P a = n → ord Q a = n := by
  induction n with
  | zero =>
    intro a ha h0 h1
    have := (place_ev_ne_zero_iff P a).mpr ⟨h0, by simpa using h1⟩
    rw [h a ha, place_ev_ne_zero_iff] at this
    simpa using this.2
  | succ n ih =>
    intro a ha h0 h1
    have p0 : ord P a ≠ 0 := by omega
    have q0 : ord Q a ≠ 0 := by
      intro q0
      have := (place_ev_ne_zero_iff Q a).mpr ⟨h0, q0⟩
      rw [← h a ha, place_ev_ne_zero_iff] at this
      exact p0 this.2
    obtain ⟨d0, dp⟩ := ordw_dx_eq_ord_sub_one P p0
    have dq := (ordw_dx_eq_ord_sub_one Q q0).2
    rw [ordw_eq_ord_add_ordw_one _ d0] at dp dq
    have := ih _ (hA a ha) d0 (by omega)
    omega

theorem aff_sep (A : Set M.F) (hA : ∀ a ∈ A, dx k M.F a ∈ A) (hF : ∀ t : M.F, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ t * b = a)
    (P Q : M.FunctionFieldPlace) (hP : formOrder₂ P (1 : M.F) = 0) (hQ : formOrder₂ Q (1 : M.F) = 0) (hm : ∀ a ∈ A, a ∈ P.1)
    (h : ∀ a ∈ A, CoordinatisedFunctionField.ev P a = CoordinatisedFunctionField.ev Q a) : P = Q := by
  have e : ∀ a ∈ A, a ≠ 0 → ord P a = ord Q a := by
    intro a ha h0
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le ((mem_iff_ord P a).mp (hm a ha))
    rw [aff_ord A hA P Q hP hQ h n a ha h0 hn, hn]
  apply Subtype.ext
  ext t
  by_cases h0 : t = 0
  · simp [h0]
  obtain ⟨a, ha, b, hb, b0, rfl⟩ := hF t
  have e1 := e _ ha (mul_ne_zero h0 b0)
  rw [ord_mul _ h0 b0, ord_mul _ h0 b0, e b hb b0] at e1
  rw [mem_iff_ord, mem_iff_ord]
  omega

end ProPGrothendieck.NodalCurveReduction
