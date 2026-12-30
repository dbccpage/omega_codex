import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Ultraproducts.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.FunctionFields.LogarithmicResidue
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.RiemannRoch

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical
section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : CoordinatisedFunctionField k}
theorem finite_support_poleOrder (a : M.F) : (Function.support fun P : M.FunctionFieldPlace => max 0 (-ord P a)).Finite :=
  (ord_finite a).subset fun P h h0 => h (by simp only at h0; simp [h0])

theorem neg_ord_le_poleDegree_place (P : M.FunctionFieldPlace) (a : M.F) : -ord P a ≤ M.pd a :=
  (le_max_right _ _).trans (single_le_finsum (f := fun P : M.FunctionFieldPlace => max 0 (-ord P a)) P (finite_support_poleOrder a) fun _ => le_max_left _ _)

theorem exists_uniformizer_poleDegree_le (P R : M.FunctionFieldPlace) (h : P ≠ R) : ∃ t : M.F, ord P t = 1 ∧ ord R t < 0 ∧ M.pd t ≤ 2 * gen k M.F + 1 := by
  let D : ℤ → Dv k M.F := fun m => Finsupp.single R (2 * gen k M.F + 1 : ℤ) - Finsupp.single P m
  have hd : ∀ m : ℤ, deg (D m) = 2 * gen k M.F + 1 - m := fun m => by simp only [D, deg_sub, deg_single]
  have h1 := (riemann_roch_of_large_deg (D := D 1) (by rw [hd]; omega)).2
  have h2 := (riemann_roch_of_large_deg (D := D 2) (by rw [hd]; omega)).2
  have : ¬ RiemannRochSubspace₄ (D 1) ≤ RiemannRochSubspace₄ (D 2) := fun l => by
    have := riemannRochSpace_finiteDimensional (D 2)
    have := Submodule.finrank_mono l
    rw [← dim_eq_finrank_riemannRochSpace, ← dim_eq_finrank_riemannRochSpace] at this
    rw [hd] at h1 h2
    omega
  obtain ⟨t, ht, ht2⟩ := SetLike.not_le_iff_exists.mp this
  rw [mem_riemannRochSpace_iff₆] at ht ht2
  push Not at ht2
  obtain ⟨t0, V, hV⟩ := ht2
  replace ht := ht.resolve_left t0
  have hP : ord P t = 1 := by
    have := ht V
    by_cases e : P = V
    · subst e
      simp [D, h.symm] at this hV
      omega
    · simp [D, Finsupp.single_apply, e] at this hV
      omega
  have ho : ∀ V, V ≠ R → 0 ≤ ord V t := fun V e => by
    by_cases e2 : P = V
    · rw [← e2, hP]; omega
    · simpa [D, Finsupp.single_apply, e.symm, e2] using ht V
  refine ⟨t, hP, ?_, ?_⟩
  · by_contra H
    obtain ⟨c, rfl⟩ := const_of_regular (k := k) (f := t) fun V => by
      by_cases e : V = R
      · rw [e]; omega
      · exact ho V e
    rw [ord_const] at hP
    omega
  · rw [CoordinatisedFunctionField.pd, finsum_eq_single _ R fun V e => by simpa using ho V e]
    have := ht R
    simp [D, h] at this
    omega

theorem pd_x_eq_deg (n : FunctionAndNormValues₂) (M : CoordinatisedFunctionField k) : M.pd M.x = M.deg := by
  rw [← ((n k M).2 none).2.1, CoordinatisedFunctionField.pd]
  refine finsum_congr fun P => ?_
  rw [finsum_eq_if]
  split_ifs with h
  · have := one_le_ramificationIndex P
    rw [e_none h] at this ⊢
    omega
  · rw [xp_eq_none_iff_x_not_mem, not_not, mem_iff_ord] at h
    omega

theorem pd_inv_x_sub_const_eq_deg (n : FunctionAndNormValues₂) (M : CoordinatisedFunctionField k) (c : k) : M.pd (M.x - M.κ c)⁻¹ = M.deg := by
  rw [← ((n k M).2 (some c)).2.1, CoordinatisedFunctionField.pd]
  refine finsum_congr fun P => ?_
  rw [finsum_eq_if, ord_inv]
  split_ifs with h
  · have := one_le_ramificationIndex P
    rw [e_some h] at this ⊢
    omega
  · rw [xp_eq_some_iff_mem_and_ev_eq, ← valuation_sub_const_lt_one_iff_ev, valuation_lt_one_iff_ord_pos₂, not_or] at h
    omega

theorem eq_ord_of_normalized_valuation (Q : M.FunctionFieldPlace) (o : M.F → ℤ) (hm : ∀ a b, a ≠ 0 → b ≠ 0 → o (a * b) = o a + o b) (hQ : ∀ a, a ∈ Q.1 ↔ 0 ≤ o a)
    (t : M.F) (t0 : t ≠ 0) (ht : o t = 1) (a : M.F) (a0 : a ≠ 0) : o a = ord Q a := by
  let φ : M.Fˣ →* Multiplicative ℤ := MonoidHom.mk' (fun u => Multiplicative.ofAdd (o u)) fun u v => by
    rw [Units.val_mul, hm _ _ u.ne_zero v.ne_zero, ofAdd_add]
  have hz : ∀ (a : M.F), a ≠ 0 → ∀ m : ℤ, o (a ^ m) = m * o a := fun a a0 m => by
    have := congrArg Multiplicative.toAdd (map_zpow φ (Units.mk0 a a0) m)
    simpa [φ] using this
  obtain ⟨s, s0, hs⟩ := exists_ord_eq Q 1
  have H : ∀ a : M.F, a ≠ 0 → o a = ord Q a * o s := fun a a0 => by
    have z := zpow_ne_zero (-ord Q a) s0
    have e : ord Q (a * s ^ (-ord Q a)) = 0 := by rw [ord_mul Q a0 z, ord_zpow, hs]; ring
    have h1 := (hQ _).mp ((mem_iff_ord Q _).mpr e.ge)
    have h2 := (hQ ((a * s ^ (-ord Q a)) ^ (-1 : ℤ))).mp ((mem_iff_ord Q _).mpr (by rw [ord_zpow, e]; simp))
    rw [hz _ (mul_ne_zero a0 z)] at h2
    rw [hm _ _ a0 z, hz _ s0] at h1 h2
    linarith
  have h1 : o s = 1 := Int.eq_one_of_mul_eq_one_left ((hQ s).mp ((mem_iff_ord Q s).mpr (by omega))) ((H t t0).symm.trans ht)
  rw [H a a0, h1, mul_one]
end

section
variable {I C K : Type} [Field C] [CharZero C] [IsAlgClosed C] [Field K] [CharZero K] [IsAlgClosed K] {𝒰 : Ultrafilter I}
  {κ : (I → C) →+* K} {M : I → CoordinatisedFunctionField C} {L : CoordinatisedFunctionField K} {f : L.F → ∀ i, (M i).F}
omit [CharZero C] [IsAlgClosed C] [CharZero K] [IsAlgClosed K] in
theorem boundedDegreeUltraproduct_eventually_inv (h : IsBoundedDegreeUltraproduct 𝒰 κ M L f) (a : L.F) : ∀ᶠ i in 𝒰, f a⁻¹ i = (f a i)⁻¹ := by
  by_cases a0 : a = 0
  · filter_upwards [h.hom a a] with i o
    rw [o.2.2.mpr a0, inv_zero, a0, inv_zero, ← a0, o.2.2.mpr a0]
  filter_upwards [h.hom a a⁻¹, h.cs 1] with i o c
  have := o.2.1
  rw [mul_inv_cancel₀ a0] at this
  have e := c.1
  simp only [map_one, Pi.one_apply] at e
  exact eq_inv_of_mul_eq_one_right (this.symm.trans e)

omit [CharZero K] [IsAlgClosed K] in
theorem exists_eventually_uniformizer_with_pole (h : IsBoundedDegreeUltraproduct 𝒰 κ M L f) {n : ℕ} (hn : ∀ i, gen C (M i).F ≤ n) (P R : ∀ i, (M i).FunctionFieldPlace) (e : ∀ᶠ i in 𝒰, P i ≠ R i) :
    ∃ t, ∀ᶠ i in 𝒰, ord (P i) (f t i) = 1 ∧ ord (R i) (f t i) < 0 := by
  have : ∀ i, ∃ t : (M i).F, P i ≠ R i → ord (P i) t = 1 ∧ ord (R i) t < 0 ∧ (M i).pd t ≤ 2 * n + 1 := fun i => by
    by_cases e : P i = R i
    · exact ⟨0, fun o => (o e).elim⟩
    · obtain ⟨t, h1, h2, h3⟩ := exists_uniformizer_poleDegree_le _ _ e
      have := hn i
      exact ⟨t, fun _ => ⟨h1, h2, by omega⟩⟩
  choose t ht using this
  obtain ⟨b, hb⟩ := h.sf t _ (e.mono fun i o => (ht i o).2.2)
  refine ⟨b, ?_⟩
  filter_upwards [e, hb] with i o o2
  rw [o2]
  exact ⟨(ht i o).1, (ht i o).2.1⟩

theorem exists_ultralimit_place (hk : UltraproductFieldCondition 𝒰 κ) (h : IsBoundedDegreeUltraproduct 𝒰 κ M L f) {n : ℕ} (hn : ∀ i, gen C (M i).F ≤ n) (P : ∀ i, (M i).FunctionFieldPlace) :
    ∃ Q : L.FunctionFieldPlace, ∀ a, ∀ᶠ i in 𝒰, ord (P i) (f a i) = ord Q a := by
  have : ∀ a, ∃ o : ℤ, ∀ᶠ i in 𝒰, ord (P i) (f a i) = o := fun a => by
    obtain ⟨m, hm⟩ := h.bd a
    obtain ⟨m', hm'⟩ := h.bd a⁻¹
    have : ∀ᶠ i in 𝒰, ∃ o : Set.Icc (-m) m', ord (P i) (f a i) = o := by
      filter_upwards [hm, hm', boundedDegreeUltraproduct_eventually_inv h a] with i h1 h2 h3
      have h4 := neg_ord_le_poleDegree_place (P i) (f a i)
      have h5 := neg_ord_le_poleDegree_place (P i) (f a⁻¹ i)
      rw [h3] at h2 h5
      rw [ord_inv] at h5
      exact ⟨⟨ord (P i) (f a i), by omega, by omega⟩, rfl⟩
    obtain ⟨o, ho⟩ := Ultrafilter.eventually_exists_iff.mp this
    exact ⟨o, ho⟩
  choose o ho using this
  have hm : ∀ a b, a ≠ 0 → b ≠ 0 → o (a * b) = o a + o b := fun a b a0 b0 => by
    obtain ⟨i, ⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := ((((ho a).and (ho b)).and ((ho (a * b)).and (h.hom a b))).and (h.hom b b)).exists
    rw [← h1, ← h2, ← h3, h4.2.1, ord_mul _ (mt h4.2.2.mp a0) (mt h5.2.2.mp b0)]
  have hc : ∀ c, o (L.κ c) = 0 := fun c => by
    obtain ⟨c, rfl⟩ := hk.1 c
    obtain ⟨i, h1, h2⟩ := ((ho (L.κ (κ c))).and (h.cs c)).exists
    rw [← h1, h2.1, ord_const]
  have hop : ∀ a b, 0 ≤ o a → 0 ≤ o b → 0 ≤ o (a + b) ∧ 0 ≤ o (a * b) := fun a b ha hb => by
    obtain ⟨i, ⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := ((((ho a).and (ho b)).and ((ho (a * b)).and (h.hom a b))).and (ho (a + b))).exists
    rw [← h1, ← mem_iff_ord] at ha
    rw [← h2, ← mem_iff_ord] at hb
    rw [← h3, ← h5, h4.1, h4.2.1, ← mem_iff_ord, ← mem_iff_ord]
    exact ⟨add_mem ha hb, mul_mem ha hb⟩
  have hi : ∀ a, o a⁻¹ = -o a := fun a => by
    obtain ⟨i, ⟨h1, h2⟩, h3⟩ := (((ho a).and (ho a⁻¹)).and (boundedDegreeUltraproduct_eventually_inv h a)).exists
    rw [← h1, ← h2, h3, ord_inv]
  let V : ValuationSubring L.F :=
    { carrier := {a | 0 ≤ o a}
      mul_mem' := fun a b => (hop _ _ a b).2
      add_mem' := fun a b => (hop _ _ a b).1
      one_mem' := by simpa using (hc 1).ge
      zero_mem' := by simpa using (hc 0).ge
      neg_mem' := fun {a} ha => by simpa using (hop _ _ (hc (-1)).ge ha).2
      mem_or_inv_mem' := fun a => by
        simp only [Set.mem_ofPred_eq, hi]
        omega }
  have hV : ∀ a, a ∈ V ↔ 0 ≤ o a := fun a => Iff.rfl
  have := fun i => infinite_places₂ (M := M i)
  choose R hR using fun i => exists_ne (P i)
  obtain ⟨t, ht⟩ := exists_eventually_uniformizer_with_pole h hn P R (.of_forall fun i => (hR i).symm)
  have h1 : o t = 1 := by
    obtain ⟨i, h1, h2⟩ := (ht.and (ho t)).exists
    rw [← h2, h1.1]
  have h0 : o 0 = 0 := by simpa using hc 0
  obtain ⟨Q, hQ⟩ : ∃ Q : L.FunctionFieldPlace, ∀ a, a ∈ Q.1 ↔ 0 ≤ o a := by
    refine ⟨⟨V, fun c => (hc c).ge, fun e => ?_⟩, hV⟩
    have : t⁻¹ ∈ V := e ▸ ValuationSubring.mem_top _
    rw [hV, hi] at this
    omega
  refine ⟨Q, fun a => ?_⟩
  · by_cases a0 : a = 0
    · rw [a0, ord_zero, ← h0]; exact ho 0
    · rw [← eq_ord_of_normalized_valuation (M := L) Q o hm hQ t (fun e => by rw [e] at h1; omega) h1 a a0]
      exact ho a

theorem eventually_place_eq_of_same_limit (h : IsBoundedDegreeUltraproduct 𝒰 κ M L f) {n : ℕ} (hn : ∀ i, gen C (M i).F ≤ n) (P R : ∀ i, (M i).FunctionFieldPlace) (Q : L.FunctionFieldPlace)
    (hP : ∀ a, ∀ᶠ i in 𝒰, ord (P i) (f a i) = ord Q a) (hR : ∀ a, ∀ᶠ i in 𝒰, ord (R i) (f a i) = ord Q a) : ∀ᶠ i in 𝒰, P i = R i := by
  by_contra H
  obtain ⟨t, ht⟩ := exists_eventually_uniformizer_with_pole h hn P R (Ultrafilter.eventually_not.mpr H)
  obtain ⟨i, h1, h2, h3⟩ := (ht.and ((hP t).and (hR t))).exists
  omega

theorem eventually_poleDegree_le_and_pole_is_limit (hk : UltraproductFieldCondition 𝒰 κ) (h : IsBoundedDegreeUltraproduct 𝒰 κ M L f) {n : ℕ} (hn : ∀ i, gen C (M i).F ≤ n) (u : L.F) (hu : ∀ᶠ i in 𝒰, L.pd u ≤ (M i).pd (f u i)) :
    (∀ᶠ i in 𝒰, (M i).pd (f u i) ≤ L.pd u) ∧
      ∀ Q : L.FunctionFieldPlace, ord Q u < 0 → ∃ P : ∀ i, (M i).FunctionFieldPlace, ∀ a, ∀ᶠ i in 𝒰, ord (P i) (f a i) = ord Q a := by
  have := fun i => infinite_places₂ (M := M i)
  let G : L.FunctionFieldPlace → Prop := fun Q => ∃ P : ∀ i, (M i).FunctionFieldPlace, ∀ a, ∀ᶠ i in 𝒰, ord (P i) (f a i) = ord Q a
  have : ∀ Q, ∃ P : ∀ i, (M i).FunctionFieldPlace, G Q → ∀ a, ∀ᶠ i in 𝒰, ord (P i) (f a i) = ord Q a := fun Q => by
    by_cases g : G Q
    · exact g.imp fun _ o _ => o
    · exact ⟨fun _ => Classical.arbitrary _, fun o => (g o).elim⟩
  choose q hq using this
  set T := (finite_support_poleOrder u).toFinset with hT
  have mT : ∀ Q, Q ∈ T ↔ ord Q u < 0 := fun Q => by simp [hT]
  have eT : L.pd u = ∑ Q ∈ T, max 0 (-ord Q u) := finsum_eq_sum _ (finite_support_poleOrder u)
  have h1 : ∀ᶠ i in 𝒰, ∀ P : (M i).FunctionFieldPlace, ord P (f u i) < 0 → P ∈ (T.filter G).image (q · i) := by
    by_contra H
    have H2 := Ultrafilter.eventually_not.mpr H
    have : ∀ i, ∃ P : (M i).FunctionFieldPlace, (¬ ∀ P : (M i).FunctionFieldPlace, ord P (f u i) < 0 → P ∈ (T.filter G).image (q · i)) →
        ord P (f u i) < 0 ∧ P ∉ (T.filter G).image (q · i) := fun i => by
      by_cases g : ∀ P : (M i).FunctionFieldPlace, ord P (f u i) < 0 → P ∈ (T.filter G).image (q · i)
      · exact ⟨Classical.arbitrary _, fun o => (o g).elim⟩
      · push Not at g
        exact g.imp fun _ o _ => o
    choose P hP using this
    obtain ⟨Q, hQ⟩ := exists_ultralimit_place hk h hn P
    obtain ⟨i, h1, h2, h3⟩ := (H2.and ((hQ u).and (eventually_place_eq_of_same_limit h hn _ _ Q (hq Q ⟨P, hQ⟩) hQ))).exists
    exact (hP i h1).2 (Finset.mem_image.mpr ⟨Q, Finset.mem_filter.mpr ⟨(mT Q).mpr (h2 ▸ (hP i h1).1), P, hQ⟩, h3⟩)
  have h2 : ∀ᶠ i in 𝒰, (M i).pd (f u i) ≤ ∑ Q ∈ T.filter G, max 0 (-ord Q u) := by
    filter_upwards [h1, (eventually_all_finset (T.filter G)).mpr fun Q m => hq Q (Finset.mem_filter.mp m).2 u] with i a b
    rw [CoordinatisedFunctionField.pd, finsum_eq_sum_of_support_subset (s := (T.filter G).image (q · i)) _ fun P m => a P (by simpa using m)]
    refine (Finset.sum_image_le_of_nonneg fun _ _ => le_max_left _ _).trans (Finset.sum_le_sum fun Q m => ?_)
    rw [b Q m]
  refine ⟨h2.mono fun i o => o.trans (eT ▸ Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => le_max_left _ _),
    fun Q hQ => by_contra fun g => ?_⟩
  obtain ⟨i, a, b⟩ := (hu.and h2).exists
  have := Finset.sum_lt_sum_of_subset (f := fun Q : L.FunctionFieldPlace => max 0 (-ord Q u)) (Finset.filter_subset G T) ((mT Q).mpr hQ)
    (fun m => g (Finset.mem_filter.mp m).2) (by omega) fun _ _ _ => le_max_left _ _
  omega
end

theorem ulb_of_nrm : FunctionAndNormValues₂ → ULb := by
  intro N C _ _ _ K _ _ _ I 𝒰 κ hk M n L f hM h
  have hn := fun i => (hM i).2
  have hx := eventually_poleDegree_le_and_pole_is_limit hk h hn L.x (by
    filter_upwards [h.cs 0] with i o
    rw [o.2.1, pd_x_eq_deg N, pd_x_eq_deg N]
    exact_mod_cast o.2.2)
  have : ∀ Q : L.FunctionFieldPlace, ∃ P : ∀ i, (M i).FunctionFieldPlace, ∀ a, ∀ᶠ i in 𝒰, ord (P i) (f a i) = ord Q a := fun Q => by
    by_cases m : L.x ∈ Q.1
    · obtain ⟨c, hc⟩ := hk.1 (CoordinatisedFunctionField.ev Q L.x)
      refine (eventually_poleDegree_le_and_pole_is_limit hk h hn (L.x - L.κ (κ c))⁻¹ ?_).2 Q ?_
      · filter_upwards [h.cs c, boundedDegreeUltraproduct_eventually_inv h (L.x - L.κ (κ c)), h.hom (L.x - L.κ (κ c)) (L.κ (κ c))] with i o a b
        have e := b.1
        rw [sub_add_cancel, o.1, o.2.1, ← sub_eq_iff_eq_add] at e
        rw [a, ← e, pd_inv_x_sub_const_eq_deg N, pd_inv_x_sub_const_eq_deg N]
        exact_mod_cast o.2.2
      · have := ((valuation_lt_one_iff_ord_pos₂ Q _).mp (valuation_sub_ev_lt_one Q m)).resolve_left (x_sub_const_ne_zero _)
        rw [ord_inv, hc]
        omega
    · exact hx.2 Q (by rwa [mem_iff_ord, not_le] at m)
  choose q hq using this
  refine ⟨q, ?_, fun P => ?_, fun a Q => hq Q a⟩
  · filter_upwards [h.cs 0, hx.1] with i o a
    rw [o.2.1, pd_x_eq_deg N, pd_x_eq_deg N] at a
    exact le_antisymm (by exact_mod_cast a) o.2.2
  · obtain ⟨Q, hQ⟩ := exists_ultralimit_place hk h hn P
    refine ⟨Q, eventually_place_eq_of_same_limit h hn _ _ Q (hq Q) hQ, fun Q' e => Subtype.ext (SetLike.ext fun a => ?_)⟩
    obtain ⟨i, h1, h2, h3⟩ := (e.and ((hQ a).and (hq Q' a))).exists
    rw [mem_iff_ord, mem_iff_ord, ← h2, ← h3, h1]
end ProPGrothendieck.NodalCurveReduction
