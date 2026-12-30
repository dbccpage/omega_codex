import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.FunctionFields.OverconvergentSectionsCriterion

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical

section
variable {I C K : Type} [NormedField C] [IsUltrametricDist C] [Field K] {𝒰 : Ultrafilter I} {κ : (I → C) →+* K} {O : ValuationSubring K}
  {X : I → NodalCurve C} {B : I → Finset C} {Y : NodalCurve K} {B' : Finset K} {f : Y.Fn → ∀ i, (X i).Fn} {q : Y.Pt → ∀ i, (X i).Pt}
  (hk : UltraproductFieldCondition 𝒰 κ) (hO : ∀ a, κ a ∈ O ↔ Fn 𝒰 a) (hu : IsUltraproductCurve 𝒰 κ X B Y B' f q)
  {e : I → C} (h0 : ∀ i, e i ≠ 0) (he : ∀ δ > (0 : ℝ), ∀ᶠ i in 𝒰, ‖e i‖ < δ) {P : Y.Pt} {r : I → C} {u : Y.Fn}

omit [IsUltrametricDist C] in
include hk hO hu h0 he in
theorem overspill_mem_disc (a : I → C) (h : ∀ᶠ i in 𝒰, ‖(a i - NodalCurve.ev (X i).x (q P i)) / (e i * r i)‖ ≤ 1) :
    sm O ((κ a - NodalCurve.ev Y.x P) / κ r) := by
  rw [← ultralimit_eval_coord hk hu, ← map_sub, ← uk_map_div hk, sm_map_iff_eventually_norm_lt hk hO]
  intro δ hδ
  filter_upwards [h, he δ hδ] with i a1 a2
  have : (a i - NodalCurve.ev (X i).x (q P i)) / r i = e i * ((a i - NodalCurve.ev (X i).x (q P i)) / (e i * r i)) := by
    rw [← mul_div_assoc, mul_div_mul_left _ _ (h0 i)]
  show ‖(a i - NodalCurve.ev (X i).x (q P i)) / r i‖ < δ
  rw [this, norm_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) a1) a2

omit [IsUltrametricDist C] in
include hk hO hu in
theorem eventually_norm_ev_lt_one_of_sm {Q : Y.Pt} (h : sm O (NodalCurve.ev u Q)) : ∀ᶠ i in 𝒰, ‖NodalCurve.ev (f u i) (q Q i)‖ < 1 := by
  rw [← (hu.od u Q).1, sm_map_iff_eventually_norm_lt hk hO] at h
  exact h 1 one_pos

omit [IsUltrametricDist C] in
include hk hO hu in
theorem eventually_norm_ev_sub_one_lt_one_of_sm {Q : Y.Pt} (h : sm O (NodalCurve.ev u Q - 1)) : ∀ᶠ i in 𝒰, ‖NodalCurve.ev (f u i) (q Q i) - 1‖ < 1 := by
  rw [← (hu.od u Q).1, ← map_one κ, ← map_sub, sm_map_iff_eventually_norm_lt hk hO] at h
  exact h 1 one_pos

include hk hO hu h0 he in
theorem memDiscSheet_of_eventually_memDiscSheet (hS : isDiscSheet (sm O) (sm O) B' P (κ r) u) {Q : Y.Pt}
    (h : ∀ᶠ i in 𝒰, memDiscSheet (‖·‖ ≤ 1) (‖·‖ < 1) (q P i) (e i * r i) (f u i) (q Q i)) : memDiscSheet (sm O) (sm O) P (κ r) u Q := by
  obtain ⟨i, ⟨a1, a2⟩, a3⟩ := ((h.and (hu.cp Q P)).and (ul_eventually_x_mem_iff hu Q)).exists
  have b1 := a2.1 a1.1
  have b2 := a3.1 a1.2.1
  have b3 := overspill_mem_disc hk hO hu h0 he (fun i => NodalCurve.ev (X i).x (q Q i)) (h.mono fun i hi => hi.2.2.1)
  rw [ultralimit_eval_coord hk hu] at b3
  refine ⟨b1, b2, b3, (hS.2.2.2.2 Q b1 b2 b3).2.resolve_left fun hh => ?_⟩
  obtain ⟨i, c1, c2⟩ := (h.and (eventually_norm_ev_lt_one_of_sm hk hO hu hh)).exists
  have c3 : ‖NodalCurve.ev (f u i) (q Q i) - 1‖ < 1 := c1.2.2.2
  have c4 := IsUltrametricDist.norm_add_le_max (NodalCurve.ev (f u i) (q Q i)) (-(NodalCurve.ev (f u i) (q Q i) - 1))
  rw [norm_neg, neg_sub, add_sub_cancel, norm_one] at c4
  exact absurd (max_lt c2 c3) (not_lt.2 c4)

omit [IsUltrametricDist C] in
include hk hO hu in
theorem eventually_memDiscSheet_of_norm_le_one {Q : Y.Pt} (h : memDiscSheet (sm O) (sm O) P (κ r) u Q) :
    ∀ᶠ i in 𝒰, ‖(NodalCurve.ev (X i).x (q Q i) - NodalCurve.ev (X i).x (q P i)) / (e i * r i)‖ ≤ 1 →
      memDiscSheet (‖·‖ ≤ 1) (‖·‖ < 1) (q P i) (e i * r i) (f u i) (q Q i) := by
  filter_upwards [hu.cp Q P, ul_eventually_x_mem_iff hu Q, eventually_norm_ev_sub_one_lt_one_of_sm hk hO hu h.2.2.2] with i a1 a2 a3 a4
  exact ⟨a1.2 h.1, a2.2 h.2.1, a4, a3⟩

include hk hO hu h0 he in
theorem overspill_eventually_discSheet (hS : isDiscSheet (sm O) (sm O) B' P (κ r) u) :
    ∀ᶠ i in 𝒰, isDiscSheet (‖·‖ ≤ 1) (‖·‖ < 1) (B i) (q P i) (e i * r i) (f u i) := by
  refine Eventually.and ?_ (Eventually.and ?_ (Eventually.and ?_ (Eventually.and ?_ ?_)))
  · exact (Ultrafilter.eventually_not.2 fun hh => hS.1 ((hk.2 r).2 hh)).mono fun i hi => mul_ne_zero (h0 i) hi
  · exact (eventually_memDiscSheet_of_norm_le_one hk hO hu hS.2.1).mono fun i hi => hi (by simp)
  · refine ultrafilter_eventually_forall_of_forall_section 𝒰 (fun _ => ⟨0⟩) _ fun a => Ultrafilter.eventually_imp.2 fun h => ?_
    obtain ⟨a1, Q, a2, a3⟩ := hS.2.2.1 _ (overspill_mem_disc hk hO hu h0 he a h)
    rw [← ultralimit_eval_coord hk hu, uk_map_eq_iff_eventually_eq hk] at a3
    filter_upwards [h, a3, eventually_memDiscSheet_of_norm_le_one (e := e) hk hO hu a2, Ultrafilter.eventually_not.2 fun hh => a1 ((hu.bb a).2 hh)] with i b1 b2 b3 b4
    exact ⟨b4, q Q i, b3 (by rw [b2]; exact b1), b2⟩
  · refine ul_eventually_forall_point_pair hu _ fun Q R => Ultrafilter.eventually_imp.2 fun h1 => Ultrafilter.eventually_imp.2 fun h2 =>
      Ultrafilter.eventually_imp.2 fun h3 => (ul_eventually_point_eq_iff hu Q R).2 ?_
    refine hS.2.2.2.1 Q R (memDiscSheet_of_eventually_memDiscSheet hk hO hu h0 he hS h1) (memDiscSheet_of_eventually_memDiscSheet hk hO hu h0 he hS h2) ?_
    rw [← ultralimit_eval_coord hk hu, ← ultralimit_eval_coord hk hu, uk_map_eq_iff_eventually_eq hk]
    exact h3
  · refine ul_eventually_forall_point hu _ fun Q => Ultrafilter.eventually_imp.2 fun h1 => Ultrafilter.eventually_imp.2 fun h2 =>
      Ultrafilter.eventually_imp.2 fun h3 => ?_
    obtain ⟨i, ⟨⟨a1, a1'⟩, a2⟩, a3⟩ := (((h1.and h2).and (hu.cp Q P)).and (ul_eventually_x_mem_iff hu Q)).exists
    have b3 := overspill_mem_disc hk hO hu h0 he (fun i => NodalCurve.ev (X i).x (q Q i)) h3
    rw [ultralimit_eval_coord hk hu] at b3
    obtain ⟨c1, c2⟩ := hS.2.2.2.2 Q (a2.1 a1) (a3.1 a1') b3
    refine Eventually.and ((hu.od u Q).2.mono fun i hi => hi.1.2 c1) ?_
    exact Ultrafilter.eventually_or.2 (c2.imp (eventually_norm_ev_lt_one_of_sm hk hO hu) (eventually_norm_ev_sub_one_lt_one_of_sm hk hO hu))

omit [IsUltrametricDist C] in
include hk hO he in
theorem eventually_norm_mul_le_of_valuation_eq {a b : I → C} (h : O.valuation (κ a) = O.valuation (κ b)) : ∀ᶠ i in 𝒰, ‖e i‖ * ‖b i‖ ≤ ‖a i‖ := by
  by_contra hh
  have h1 := (Ultrafilter.eventually_not.2 hh).mono fun i hi => not_le.1 hi
  have h2 : ∀ᶠ i in 𝒰, b i ≠ 0 := h1.mono fun i hi hb => by
    rw [hb, norm_zero, mul_zero] at hi
    exact absurd hi (not_lt.2 (norm_nonneg _))
  have h3 : κ b ≠ 0 := fun hb => Ultrafilter.eventually_not.1 h2 ((hk.2 b).1 hb)
  have h4 : sm O (κ (a / b)) := (sm_map_iff_eventually_norm_lt hk hO _).2 fun δ hδ => by
    filter_upwards [h1, h2, he δ hδ] with i a1 a2 a3
    rw [Pi.div_apply, norm_div]
    exact ((div_lt_iff₀ (norm_pos_iff.2 a2)).2 a1).trans a3
  rw [uk_map_div hk, sm, map_div₀, h, div_self ((map_ne_zero _).2 h3)] at h4
  exact lt_irrefl _ h4

include hk hO hu h0 he in
theorem overspill_exists_sheets (g : Y.Fn) {n : ℕ} (U : Fin n → Y.Sk (sm O) (sm O) B') (r : Fin n → I → C) (hr : ∀ l, κ (r l) = (U l).ρ) :
    ∀ᶠ i in 𝒰, ∃ S : Fin n → NodalSheet (X i) (B i), (∀ l, (S l).P = q (U l).P i ∧ (S l).ρ = e i * r l i) ∧
      (NodalCurve.SectionFamilyCondition U g (fun x y => O.valuation x = O.valuation y) → NodalCurve.SectionFamilyCondition S (f g i) fun a b => ‖e i‖ ^ 3 * ‖b‖ ≤ ‖a‖) := by
  have hS : ∀ l, isDiscSheet (sm O) (sm O) B' (U l).P (κ (r l)) (U l).u := fun l => by
    rw [hr]; exact (sh_iff_isDiscSheet _ _ _ _ _ _).1 (U l).ok
  have up : ∀ l Q, (∀ᶠ i in 𝒰, memDiscSheet (‖·‖ ≤ 1) (‖·‖ < 1) (q (U l).P i) (e i * r l i) (f (U l).u i) (q Q i)) → Q ∈ (U l).U := fun l Q h => by
    have := memDiscSheet_of_eventually_memDiscSheet hk hO hu h0 he (hS l) h
    rw [hr] at this
    exact (mem_image_u_iff_memDiscSheet _ _ _ _ _ _).2 this
  have key : ∀ᶠ i in 𝒰, NodalCurve.SectionFamilyCondition U g (fun x y => O.valuation x = O.valuation y) →
      (∀ z, NodalCurve.NodalVanishesAt (f g i) z ↔ ∃ j, z = q (U j).P i) ∧
      (∀ j z, memDiscSheet (‖·‖ ≤ 1) (‖·‖ < 1) (q (U j).P i) (e i * r j i) (f (U j).u i) z →
        ‖e i‖ ^ 3 * ‖NodalCurve.ev (X i).x z - NodalCurve.ev (X i).x (q (U j).P i)‖ ≤ ‖(e i * r j i) ^ 2 * NodalCurve.ev (f g i) z‖) ∧
      ∀ j l, j ≠ l → ∀ z, memDiscSheet (‖·‖ ≤ 1) (‖·‖ < 1) (q (U j).P i) (e i * r j i) (f (U j).u i) z →
        ¬ memDiscSheet (‖·‖ ≤ 1) (‖·‖ < 1) (q (U l).P i) (e i * r l i) (f (U l).u i) z := by
    refine eventually_imp_distrib_left.2 fun hA => Eventually.and ?_ (Eventually.and ?_ ?_)
    · refine ul_eventually_forall_point hu _ fun Q => ?_
      have : ∀ᶠ i in 𝒰, ∀ j, (q Q i = q (U j).P i ↔ Q = (U j).P) := eventually_all.2 fun j => by
        by_cases h : Q = (U j).P
        · exact Eventually.of_forall fun i => iff_of_true (by rw [h]) h
        · exact (Ultrafilter.eventually_not.2 fun hh => h ((ul_eventually_point_eq_iff hu _ _).1 hh)).mono fun i hi => iff_of_false hi h
      filter_upwards [this, (hu.od g Q).2] with i a1 a2
      rw [a2.2, hA.1]
      exact exists_congr fun j => (a1 j).symm
    · refine eventually_all.2 fun j => ul_eventually_forall_point hu _ fun Q => Ultrafilter.eventually_imp.2 fun h => ?_
      have h1 : O.valuation _ = O.valuation _ := hA.2.1 j Q (up j Q h)
      rw [← hr, ← ultralimit_eval_coord hk hu, ← ultralimit_eval_coord hk hu, ← (hu.od g Q).1, ← map_pow, ← map_mul κ, ← map_sub κ] at h1
      filter_upwards [eventually_norm_mul_le_of_valuation_eq hk hO he h1] with i hi
      rw [mul_pow, mul_assoc, norm_mul, norm_pow, pow_succ, mul_assoc]
      exact mul_le_mul_of_nonneg_left hi (by positivity)
    · refine eventually_all.2 fun j => eventually_all.2 fun l => eventually_imp_distrib_left.2 fun hjl =>
        ul_eventually_forall_point hu _ fun Q => Ultrafilter.eventually_imp.2 fun h => Ultrafilter.eventually_not.2 fun h' => ?_
      exact Set.disjoint_left.1 (hA.2.2 hjl) (up j Q h) (up l Q h')
  filter_upwards [key, eventually_all.2 fun l => overspill_eventually_discSheet hk hO hu h0 he (hS l)] with i a1 a2
  refine ⟨fun l => ⟨q (U l).P i, e i * r l i, f (U l).u i, (sh_iff_isDiscSheet _ _ _ _ _ _).2 (a2 l)⟩, fun l => ⟨rfl, rfl⟩, fun hA => ?_⟩
  obtain ⟨b1, b2, b3⟩ := a1 hA
  exact ⟨b1, fun j z hz => b2 j z ((mem_image_u_iff_memDiscSheet _ _ _ _ _ _).1 hz), fun j l hjl => Set.disjoint_left.2 fun z h h' =>
    b3 j l hjl z ((mem_image_u_iff_memDiscSheet _ _ _ _ _ _).1 h) ((mem_image_u_iff_memDiscSheet _ _ _ _ _ _).1 h')⟩
end

theorem overValuationSubring : ReductionSecondAuxiliaryStatement := by
  intro I C K _ _ _ 𝒰 κ O ν X B Y B' f q g hk hO hν hu
  refine ⟨ul_exists_eventually_nt_norm_le hk hO hν hu g, fun n U r hr => ?_⟩
  obtain ⟨t, t0, t1⟩ := NormedField.exists_norm_lt_one C
  have t2 : t ≠ 0 := norm_pos_iff.1 t0
  obtain ⟨N, hN⟩ := ultrafilter_exists_eventually_of_forall_tendsto 𝒰 ν hν (fun N i => ∃ S : Fin n → NodalSheet (X i) (B i), (∀ l, (S l).P = q (U l).P i ∧ (S l).ρ = t ^ N * r l i) ∧
      (NodalCurve.SectionFamilyCondition U g (fun x y => O.valuation x = O.valuation y) → NodalCurve.SectionFamilyCondition S (f g i) fun a b => ‖t ^ N‖ ^ 3 * ‖b‖ ≤ ‖a‖)) fun m hm =>
    overspill_exists_sheets hk hO hu (e := fun i => t ^ m i) (fun i => pow_ne_zero _ t2) (fun δ hδ => by
      simp only [norm_pow]
      exact ((tendsto_pow_atTop_nhds_zero_of_lt_one t0.le t1).comp hm).eventually (gt_mem_nhds hδ)) g U r hr
  exact ⟨t ^ N, pow_ne_zero _ t2, ‖t ^ N‖ ^ 3, pow_pos (norm_pos_iff.2 (pow_ne_zero _ t2)) _, hN⟩
end ProPGrothendieck.NodalCurveReduction
