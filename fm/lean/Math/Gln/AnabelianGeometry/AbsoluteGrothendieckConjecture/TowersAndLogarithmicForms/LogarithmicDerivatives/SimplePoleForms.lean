import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.LogarithmicDerivatives.ValuesAtPlaces

namespace AbsoluteGrothendieck.CrossedProductTowers.LogarithmicDerivatives
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Polynomial
noncomputable section
variable {k : Type} [NormedField k] [CharZero k] [IsAlgClosed k] {M : Type} [Field M] [Algebra (RatFunc k) M]
  [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]

open Classical in
def tau (m : ℕ) (α : k) : k[X] := if ‖α‖ ≤ 1 then 0 else C α⁻¹ * ∑ j ∈ Finset.range (m + 1), (C α⁻¹ * X) ^ j
def TT (m : ℕ) (α : k) : RatFunc k := (RatFunc.X - RatFunc.C α)⁻¹ + algebraMap k[X] (RatFunc k) (tau m α)

theorem co_tau_deg (m : ℕ) (α : k) : (tau m α).natDegree ≤ m := by
  unfold tau
  split_ifs
  · simp
  · refine (natDegree_C_mul_le _ _).trans (natDegree_sum_le_of_forall_le _ _ fun j hj => ?_)
    refine natDegree_pow_le.trans ?_
    have h1 : (C α⁻¹ * X : k[X]).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans natDegree_X_le
    have := Finset.mem_range.1 hj
    nlinarith

theorem co_TT_far (m : ℕ) {α β : k} (h : β ≠ α) :
    TT m β ∈ cutFin (X - C α) (irreducible_X_sub_C α).prime := by
  refine add_mem ?_ (cutFin_algebraMap _ _)
  have := div_mem_cutFin_of_not_dvd (irreducible_X_sub_C α).prime (S := 1) (C := X - C β) (by
    rw [dvd_iff_isRoot]
    simpa [sub_eq_zero] using h.symm)
  rwa [map_one, one_div, ← X_sub_C_eq_algebraMap_polynomial] at this

variable {n : ℕ} (b : Module.Basis (Fin n) (RatFunc k) M) (m : ℕ)
def om (Q : Place k M) : M := ∑ i, (RatFunc.C (vl Q (b i)) * TT m (al Q)) • b.traceDual i

theorem co_tr_sum (c : Fin n → RatFunc k) (i : Fin n) :
    Algebra.trace (RatFunc k) M (b i * ∑ j, c j • b.traceDual j) = c i := by
  simp [Finset.mul_sum, map_sum, Module.Basis.trace_mul_traceDual]

theorem co_expand (g : M) : g = ∑ j, Algebra.trace (RatFunc k) M (b j * g) • b.traceDual j := by
  conv_lhs => rw [← b.traceDual.sum_repr g]
  simp [Algebra.traceForm_apply, mul_comm]

variable {b} (hb : ∀ e : M, e ∈ RegularOffInfinity k M ↔ ∀ i, ∃ q : k[X], b.repr e i = algebraMap k[X] (RatFunc k) q)
include hb

theorem co_bInt (i : Fin n) : b i ∈ RegularOffInfinity k M := (hb _).2 fun j => by
  by_cases h : i = j
  · exact ⟨1, by simp [h]⟩
  · exact ⟨0, by simp [h]⟩

theorem co_reg {g : M} {α : k}
    (h : ∀ i, Algebra.trace (RatFunc k) M (b i * g) ∈ cutFin (X - C α) (irreducible_X_sub_C α).prime)
    {Q : Place k M} (hQ : LiesOver Q (X - C α)) : 0 ≤ formOrder₂ Q g := by
  by_contra hn
  obtain ⟨e, he, hd⟩ := (trB g α).1 ⟨Q, hQ, not_le.1 hn⟩
  choose q hq using (hb e).1 he
  refine (cutFin_mem_iff (irreducible_X_sub_C α).prime _).1 ?_ hd
  rw [← b.sum_repr e, Finset.sum_mul, map_sum]
  refine sum_mem fun i _ => ?_
  rw [smul_mul_assoc, map_smul, hq, smul_eq_mul]
  exact mul_mem (cutFin_algebraMap _ _) (h i)

theorem co_loc {f : M} (hf : f ≠ 0) {α : k} (B : Finset (Place k M)) (hB : ∀ Q ∈ B, ¬ LiesOverInfty Q)
    (hB2 : ∀ Q, LiesOver Q (X - C α) → ord Q f ≠ 0 → Q ∈ B) (i : Fin n) :
    Algebra.trace (RatFunc k) M (b i * (dx k M f / f - ∑ Q ∈ B, (ord Q f : k) • om b m Q)) ∈
      cutFin (X - C α) (irreducible_X_sub_C α).prime := by
  classical
  have h1 := (cutFin_mem_iff (irreducible_X_sub_C α).prime _).2 ((trA (b i) f hf).1 α (fun Q => vl Q (b i))
    fun Q hQ => congruentToConstant_vl Q (co_bInt hb i Q (not_liesOverInfty_of_liesOver hQ)))
  have h2 : ∑ᶠ Q ∈ {Q : Place k M | LiesOver Q (X - C α)}, (ord Q f : k) * vl Q (b i) =
      ∑ Q ∈ B.filter (fun Q => LiesOver Q (X - C α)), (ord Q f : k) * vl Q (b i) := by
    refine finsum_mem_eq_sum_of_inter_support_eq _ ?_
    ext Q
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Function.mem_support, Finset.coe_filter]
    refine ⟨fun h => ⟨⟨hB2 Q h.1 fun h0 => h.2 (by simp [h0]), h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
  rw [h2, Finset.sum_filter, map_sum, Finset.sum_div] at h1
  have h3 : ∀ Q, Algebra.trace (RatFunc k) M (b i * (ord Q f : k) • om b m Q) =
      RatFunc.C ((ord Q f : k) * vl Q (b i)) * TT m (al Q) := fun Q => by
    rw [mul_smul_comm, LinearMap.map_smul_of_tower, om, co_tr_sum, map_mul, mul_assoc, RatFunc.smul_eq_C_mul]
  rw [mul_sub, map_sub, Finset.mul_sum, map_sum, ← mul_div_assoc]
  simp only [h3]
  have h4 := add_mem h1 (sum_mem (t := B) (f := fun Q => RatFunc.C (if LiesOver Q (X - C α) then
      (ord Q f : k) * vl Q (b i) else 0) / (RatFunc.X - RatFunc.C α) -
      RatFunc.C ((ord Q f : k) * vl Q (b i)) * TT m (al Q)) fun Q hQ => ?_)
  · rwa [Finset.sum_sub_distrib, sub_add_sub_cancel] at h4
  have hC : ∀ c : k, RatFunc.C c ∈ cutFin (X - C α) (irreducible_X_sub_C α).prime := fun c =>
    RatFunc.algebraMap_C (K := k) c ▸ cutFin_algebraMap _ _
  split_ifs with h
  · rw [al_eq_of_liesOver_X_sub_C h, TT, mul_add, div_eq_mul_inv, sub_add_cancel_left]
    exact neg_mem (mul_mem (hC _) (cutFin_algebraMap _ _))
  · rw [map_zero, zero_div, zero_sub]
    exact neg_mem (mul_mem (hC _) (co_TT_far m fun h0 => h (h0 ▸ liesOver_X_sub_C_al_of_not_liesOverInfty (hB Q hQ))))

theorem ordw_om_nonneg_of_al_ne {Q P : Place k M} (hP : ¬ LiesOverInfty P) (h : al Q ≠ al P) : 0 ≤ formOrder₂ P (om b m Q) := by
  refine co_reg hb (fun i => ?_) (liesOver_X_sub_C_al_of_not_liesOverInfty hP)
  rw [om, co_tr_sum]
  exact mul_mem (RatFunc.algebraMap_C (K := k) _ ▸ cutFin_algebraMap _ _) (co_TT_far m h)

omit hb in
theorem co_ge_add (P : Place k M) {a c : M} {r : ℤ} (hr : r ≤ 0) (ha : r ≤ formOrder₂ P a) (hc : r ≤ formOrder₂ P c) :
    r ≤ formOrder₂ P (a + c) := by
  rcases le_ordw_add_or_add_eq_zero P (Or.inr ha) (Or.inr hc) with h | h
  · rwa [h, ordw_zero_eq_zero]
  · exact h

omit hb in
theorem co_ge_smul (P : Place k M) {a : M} {r : ℤ} (hr : r ≤ 0) (c : k) (ha : r ≤ formOrder₂ P a) : r ≤ formOrder₂ P (c • a) := by
  by_cases hc : c = 0
  · rwa [hc, zero_smul, ordw_zero_eq_zero]
  obtain ⟨t, ht⟩ := exists_isUnif_thm P
  rwa [ordw_eq_ord_div_dx_uniformizer P ht, smul_div_assoc, ord_smul P hc, ← ordw_eq_ord_div_dx_uniformizer P ht]

open Classical in
theorem ordw_om_ge_neg_one_and_resF_om_eq_ite {Q P : Place k M} (hQ : ¬ LiesOverInfty Q) (hP : ¬ LiesOverInfty P) :
    -1 ≤ formOrder₂ P (om b m Q) ∧ (P ≠ Q → 0 ≤ formOrder₂ P (om b m Q)) ∧ placeResidue P (om b m Q) = if P = Q then 1 else 0 := by
  classical
  have hres : ∀ g : M, 0 ≤ formOrder₂ P g → placeResidue P g = 0 := fun g h =>
    dlog_resF_eq_zero_of_isRegularAt P ((regular_iff P g).2 h)
  by_cases h : al Q = al P
  swap
  · have h1 := ordw_om_nonneg_of_al_ne m hb hP h
    refine ⟨by omega, fun _ => h1, ?_⟩
    rw [hres _ h1, if_neg fun h0 => h (congrArg al h0.symm)]
  let Z := (finite_liesOver_thm (F := M) (monic_X_sub_C (al Q)) (irreducible_X_sub_C _)).toFinset
  have hZ : ∀ R, R ∈ Z ↔ LiesOver R (X - C (al Q)) := fun R => Set.Finite.mem_toFinset _
  obtain ⟨t, ht, -⟩ := strong_approximation_off_infinity Z (fun _ => 0) (fun R => if R = Q then 1 else 0) fun R hR => not_liesOverInfty_of_liesOver ((hZ R).1 hR)
  simp only [sub_zero] at ht
  have hPZ : P ∈ Z := (hZ P).2 (h ▸ liesOver_X_sub_C_al_of_not_liesOverInfty hP)
  have ht0 := (ht P hPZ).1
  have h1 := co_reg hb (co_loc m hb ht0 (α := al Q) {Q} (by simpa using hQ) fun R hR h0 => by
    rw [(ht R ((hZ R).2 hR)).2] at h0
    simpa using h0) ((hZ P).1 hPZ)
  rw [Finset.sum_singleton, (ht Q ((hZ Q).2 (liesOver_X_sub_C_al_of_not_liesOverInfty hQ))).2, if_pos rfl, Int.cast_one, one_smul] at h1
  have h2 : om b m Q = dx k M t / t + (-1 : k) • (dx k M t / t - om b m Q) := by
    rw [neg_one_smul]; ring
  have h3 := co_ge_smul P le_rfl (-1) h1
  refine ⟨?_, fun hne => ?_, ?_⟩
  · rw [h2]
    refine co_ge_add P (by omega) ?_ (by omega)
    rcases dlog_eq_zero_or_neg_one_le_formOrder P ht0 with h4 | h4
    · rw [h4, ordw_zero_eq_zero]; omega
    · exact h4
  · rw [h2]
    refine co_ge_add P le_rfl ?_ h3
    have h5 : ord P t = 0 := by rw [(ht P hPZ).2, if_neg hne]
    by_cases h6 : dx k M t = 0
    · rw [h6, zero_div, ordw_zero_eq_zero]
    rw [div_eq_mul_inv, mul_comm, ordw_mul_eq_ord_add_ordw P (inv_ne_zero ht0) h6, ord_inv, h5, neg_zero, zero_add]
    exact ordw_dx_nonneg_of_mem P ((mem_iff_ord P t).2 h5.ge)
  · have h7 := res_mul_logDeriv_eq_ord_mul P (e := 1) ht0 (c := 1) (by rw [map_one, sub_self, map_zero]; exact zero_lt_one)
    rw [one_mul, mul_one, (ht P hPZ).2] at h7
    rw [h2, resF_add_eq, hres _ h3, add_zero, h7]
    split_ifs <;> simp

end
end AbsoluteGrothendieck.CrossedProductTowers.LogarithmicDerivatives
