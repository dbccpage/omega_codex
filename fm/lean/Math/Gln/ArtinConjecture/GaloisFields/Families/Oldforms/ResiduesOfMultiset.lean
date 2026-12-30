import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.HypothesisImplications
set_option autoImplicit false
open Polynomial
noncomputable section
namespace ArtinGaloisProofs.OldFormDetection

variable {L : Type} [NormedField L] [IsUltrametricDist L]

def ClosedUnitBallSubring₁₁ (L : Type) [NormedField L] [IsUltrametricDist L] : Subring L where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    show ‖a * b‖ ≤ 1
    rw [norm_mul]
    exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' {a b} ha hb := (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

def OpenUnitBallIdeal₃ (L : Type) [NormedField L] [IsUltrametricDist L] : Ideal (ClosedUnitBallSubring₁₁ L) where
  carrier := {x | ‖(x : L)‖ < 1}
  add_mem' {a b} ha hb := (IsUltrametricDist.norm_add_le_max (a : L) b).trans_lt (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' c x hx := by
    show ‖((c * x : ClosedUnitBallSubring₁₁ L) : L)‖ < 1
    rw [Subring.coe_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) c.2).trans_lt hx

instance : (OpenUnitBallIdeal₃ L).IsPrime where
  ne_top' := by
    rw [Ne, Ideal.eq_top_iff_one]
    show ¬ ‖((1 : ClosedUnitBallSubring₁₁ L) : L)‖ < 1
    simp
  mem_or_mem' {a b} h := by
    change ‖((a * b : ClosedUnitBallSubring₁₁ L) : L)‖ < 1 at h
    show ‖(a : L)‖ < 1 ∨ ‖(b : L)‖ < 1
    by_contra hc
    push Not at hc
    rw [Subring.coe_mul, norm_mul, le_antisymm a.2 hc.1, le_antisymm b.2 hc.2, one_mul] at h
    exact lt_irrefl _ h

def PP {R : Type} [CommRing R] (s : Multiset R) : R[X] := (s.map fun a => 1 - C a * X).prod

theorem multisetPolynomial_map₂ {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (s : Multiset R) :
    (PP s).map f = PP (s.map f) := by
  rw [PP, PP, Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
  simp [Function.comp_def]

theorem coeff_PP_eq_neg_one_pow_mul_esymm {R : Type} [CommRing R] (s : Multiset R) :
    ∀ k, (PP s).coeff k = (-1) ^ k * s.esymm k := by
  induction s using Multiset.induction_on with
  | empty =>
    intro k
    rcases k with _ | k <;> simp [PP, Multiset.esymm, Polynomial.coeff_one, Multiset.powersetCard_zero_right]
  | cons a s ih =>
    intro k
    have h : PP (a ::ₘ s) = (1 - C a * X) * PP s := by simp [PP]
    rw [h, sub_mul, one_mul, coeff_sub, mul_assoc, coeff_C_mul]
    rcases k with _ | k
    · simp [ih, Multiset.esymm]
    · rw [coeff_X_mul, ih, ih]
      simp [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_map, Function.comp_def,
        Multiset.sum_map_mul_left, pow_succ]
      ring

theorem PP_replicate_one_add_replicate_neg_one {R : Type} [CommRing R] (b : ℕ) :
    PP (Multiset.replicate (b + 1) (1 : R) + Multiset.replicate b (-1)) = (1 - X) ^ (b + 1) * (1 + X) ^ b := by
  simp [PP, pow_succ]
  ring

theorem esymm_inj {R : Type} [CommRing R] [IsDomain R] {s t : Multiset R} (hc : s.card = t.card)
    (h : ∀ k, s.esymm k = t.esymm k) : s = t := by
  rw [← Polynomial.roots_multiset_prod_X_sub_C s, ← Polynomial.roots_multiset_prod_X_sub_C t,
    Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm, hc]
  simp only [h]

theorem PP_injective_of_card_eq {R : Type} [CommRing R] [IsDomain R] {s t : Multiset R} (hc : s.card = t.card)
    (h : PP s = PP t) : s = t :=
  esymm_inj hc fun k => by
    have e := congrArg (fun P : R[X] => P.coeff k) h
    simp only [coeff_PP_eq_neg_one_pow_mul_esymm] at e
    exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) e

theorem int_of_esymm {s : Multiset L} (h : ∀ k, ‖s.esymm k‖ ≤ 1) {α : L} (hα : α ∈ s) : ‖α‖ ≤ 1 := by
  by_contra hlt
  push Not at hlt
  have e0 : ((s.map fun t => X - C t).prod).eval α = 0 := by
    rw [Polynomial.eval_multiset_prod, Multiset.map_map]
    exact Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨α, hα, by simp⟩)
  rw [Multiset.prod_X_sub_X_eq_sum_esymm, Polynomial.eval_finset_sum, Finset.sum_range_succ'] at e0
  simp only [eval_mul, eval_pow, eval_neg, eval_one, eval_C, eval_X] at e0
  simp only [pow_zero, Multiset.esymm, Multiset.powersetCard_zero_left, Multiset.map_singleton, Multiset.prod_zero,
    Multiset.sum_singleton, one_mul, Nat.sub_zero] at e0
  have hn : s.card ≠ 0 := fun e => by simp [Multiset.card_eq_zero.1 e] at hα
  have key : ∀ i ∈ Finset.range s.card, ‖(-1 : L) ^ (i + 1) * (s.esymm (i + 1) * α ^ (s.card - (i + 1)))‖ ≤
      ‖α‖ ^ (s.card - 1) := by
    intro i _
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (by positivity) (h _)).trans (pow_le_pow_right₀ hlt.le (by omega))
  have hsum := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) key
  have hlt' : ‖α‖ ^ (s.card - 1) < ‖α‖ ^ s.card := pow_lt_pow_right₀ hlt (by omega)
  have := congrArg norm (eq_neg_of_add_eq_zero_left e0)
  simp only [Multiset.esymm, norm_neg, norm_pow] at this hsum
  linarith

def Cong (b : ℕ) (s : Multiset L) : Prop :=
  ∀ k, ‖(PP s).coeff k - ((1 - X) ^ (b + 1) * (1 + X) ^ b : L[X]).coeff k‖ < 1

def Split (b : ℕ) (s : Multiset L) : Prop :=
  ∃ t u : Multiset L, s = t + u ∧ t.card = b + 1 ∧ u.card = b ∧
    (∀ a ∈ t, ‖a - 1‖ < 1) ∧ ∀ a ∈ u, ‖a + 1‖ < 1

theorem res_eq {a c : ClosedUnitBallSubring₁₁ L} :
    Ideal.Quotient.mk (OpenUnitBallIdeal₃ L) a = Ideal.Quotient.mk (OpenUnitBallIdeal₃ L) c ↔ ‖(a : L) - c‖ < 1 := by
  rw [Ideal.Quotient.eq]
  rfl

theorem cong_res (b : ℕ) (s : Multiset (ClosedUnitBallSubring₁₁ L)) :
    Cong b (s.map (Subring.subtype _)) ↔ PP (s.map (Ideal.Quotient.mk (OpenUnitBallIdeal₃ L))) =
      PP (Multiset.replicate (b + 1) 1 + Multiset.replicate b (-1)) := by
  rw [← multisetPolynomial_map₂, PP_replicate_one_add_replicate_neg_one, Polynomial.ext_iff, Cong, ← multisetPolynomial_map₂]
  refine forall_congr' fun k => ?_
  have e1 : ((1 - X) ^ (b + 1) * (1 + X) ^ b : L[X]).coeff k =
      ((((1 - X) ^ (b + 1) * (1 + X) ^ b : (ClosedUnitBallSubring₁₁ L)[X]).coeff k : ClosedUnitBallSubring₁₁ L) : L) := by
    rw [← show ((1 - X) ^ (b + 1) * (1 + X) ^ b : (ClosedUnitBallSubring₁₁ L)[X]).map (Subring.subtype _) =
      (1 - X) ^ (b + 1) * (1 + X) ^ b by simp, coeff_map]
    rfl
  rw [e1, ← show ((1 - X) ^ (b + 1) * (1 + X) ^ b : (ClosedUnitBallSubring₁₁ L)[X]).map (Ideal.Quotient.mk (OpenUnitBallIdeal₃ L)) =
      (1 - X) ^ (b + 1) * (1 + X) ^ b by simp, coeff_map, coeff_map, coeff_map, res_eq]
  rfl

theorem lift_int {s : Multiset L} (h : ∀ a ∈ s, ‖a‖ ≤ 1) : ∃ s' : Multiset (ClosedUnitBallSubring₁₁ L), s'.map (Subring.subtype _) = s :=
  ⟨s.pmap (fun a (ha : ‖a‖ ≤ 1) => (⟨a, ha⟩ : ClosedUnitBallSubring₁₁ L)) h, (Multiset.map_pmap _ _ _ _).trans ((Multiset.pmap_eq_map _ _ _ _).trans (Multiset.map_id' _))⟩

theorem norm_of_near {a c : L} (hc : ‖c‖ = 1) (h : ‖a - c‖ < 1) : ‖a‖ = 1 := by
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := a - c) (y := c) (by rw [hc]; exact h.ne)
  rwa [sub_add_cancel, hc, max_eq_right h.le] at this

theorem cong_of_split {b : ℕ} {s : Multiset L} (h : Split b s) : Cong b s := by
  obtain ⟨t, u, rfl, ht, hu, h1, h2⟩ := h
  obtain ⟨t', rfl⟩ := lift_int fun a ha => (norm_of_near norm_one (h1 a ha)).le
  obtain ⟨u', rfl⟩ := lift_int fun a ha => (norm_of_near (c := (-1 : L)) (by simp) (by simpa using h2 a ha)).le
  rw [← Multiset.map_add, cong_res, Multiset.map_add]
  congr 2
  · refine Multiset.eq_replicate.2 ⟨by simpa using ht, fun x hx => ?_⟩
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx
    rw [← map_one (Ideal.Quotient.mk (OpenUnitBallIdeal₃ L)), res_eq]
    simpa using h1 _ (Multiset.mem_map_of_mem _ ha)
  · refine Multiset.eq_replicate.2 ⟨by simpa using hu, fun x hx => ?_⟩
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx
    rw [← map_one (Ideal.Quotient.mk (OpenUnitBallIdeal₃ L)), ← map_neg, res_eq]
    simpa using h2 _ (Multiset.mem_map_of_mem _ ha)

theorem split_of_cong {b : ℕ} {s : Multiset L} (hc : s.card = b + 1 + b) (h2 : ‖(2 : L)‖ = 1) (h : Cong b s) :
    Split b s := by
  classical
  have hint : ∀ k, ‖s.esymm k‖ ≤ 1 := by
    intro k
    have e1 : ‖(((1 - X) ^ (b + 1) * (1 + X) ^ b : (ClosedUnitBallSubring₁₁ L)[X]).map (Subring.subtype _)).coeff k‖ ≤ 1 := by
      rw [coeff_map]; exact (((1 - X) ^ (b + 1) * (1 + X) ^ b : (ClosedUnitBallSubring₁₁ L)[X]).coeff k).2
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_one,
      Polynomial.map_X] at e1
    have e2 := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h k).le e1)
    rwa [sub_add_cancel, coeff_PP_eq_neg_one_pow_mul_esymm, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at e2
  obtain ⟨s', rfl⟩ := lift_int fun a ha => int_of_esymm hint ha
  rw [cong_res] at h
  have e := PP_injective_of_card_eq (by simpa [add_assoc, add_comm, add_left_comm] using hc) h
  have hne : (Ideal.Quotient.mk (OpenUnitBallIdeal₃ L)) 1 ≠ Ideal.Quotient.mk (OpenUnitBallIdeal₃ L) (-1) := by
    rw [Ne, res_eq]
    norm_num [h2]
  refine ⟨(s'.filter fun a => Ideal.Quotient.mk (OpenUnitBallIdeal₃ L) a = 1).map (Subring.subtype _),
    (s'.filter fun a => ¬ Ideal.Quotient.mk (OpenUnitBallIdeal₃ L) a = 1).map (Subring.subtype _),
    by rw [← Multiset.map_add, Multiset.filter_add_not], ?_, ?_, ?_, ?_⟩
  · have e3 := congrArg (Multiset.count 1) e
    rw [Multiset.count_map, Multiset.count_add, Multiset.count_replicate_self, Multiset.count_replicate,
      if_neg (by simpa [eq_comm] using hne), add_zero] at e3
    simpa [eq_comm] using e3
  · have e4 := congrArg (Multiset.countP fun x => x = 1) e
    simp only [Multiset.countP_map, Multiset.countP_add] at e4
    simp only [map_one, map_neg] at hne
    have c1 : Multiset.countP (fun x : ClosedUnitBallSubring₁₁ L ⧸ OpenUnitBallIdeal₃ L => x = 1) (Multiset.replicate (b + 1) 1) = b + 1 :=
      (Multiset.countP_eq_card.2 fun x hx => Multiset.eq_of_mem_replicate hx).trans (Multiset.card_replicate _ _)
    have c2 : Multiset.countP (fun x : ClosedUnitBallSubring₁₁ L ⧸ OpenUnitBallIdeal₃ L => x = 1) (Multiset.replicate b (-1)) = 0 :=
      Multiset.countP_eq_zero.2 fun x hx => Multiset.eq_of_mem_replicate hx ▸ Ne.symm hne
    rw [c1, c2] at e4
    have e5 := congrArg Multiset.card (Multiset.filter_add_not (fun a => Ideal.Quotient.mk (OpenUnitBallIdeal₃ L) a = 1) s')
    simp only [Multiset.card_add, Multiset.card_map] at e5 hc ⊢
    omega
  · intro a ha
    obtain ⟨a, haM, rfl⟩ := Multiset.mem_map.1 ha
    have := (Multiset.mem_filter.1 haM).2
    rw [← map_one (Ideal.Quotient.mk (OpenUnitBallIdeal₃ L)), res_eq] at this
    simpa using this
  · intro a ha
    obtain ⟨a, haM, rfl⟩ := Multiset.mem_map.1 ha
    obtain ⟨hm, hx⟩ := Multiset.mem_filter.1 haM
    have := Multiset.mem_map_of_mem (Ideal.Quotient.mk (OpenUnitBallIdeal₃ L)) hm
    rw [e] at this
    rcases Multiset.mem_add.1 this with hh | hh
    · exact absurd (Multiset.eq_of_mem_replicate hh) hx
    · have hh := Multiset.eq_of_mem_replicate hh
      rw [← map_one (Ideal.Quotient.mk (OpenUnitBallIdeal₃ L)), ← map_neg, res_eq] at hh
      simpa using hh

theorem near_inv {a : L} {c : L} (hc : c = 1 ∨ c = -1) (h : ‖a - c‖ < 1) : ‖a⁻¹ - c‖ < 1 := by
  have hcn : ‖c‖ = 1 := by rcases hc with rfl | rfl <;> simp
  have ha := norm_of_near hcn h
  have a0 : a ≠ 0 := fun e => by simp [e] at ha
  have : a⁻¹ - c = a⁻¹ * (-c * (a - c)) := by
    rcases hc with rfl | rfl <;> field_simp <;> ring
  rw [this, norm_mul, norm_mul, norm_inv, ha, norm_neg, hcn, inv_one, one_mul, one_mul]
  exact h

theorem split_inv {b : ℕ} {s : Multiset L} (h : Split b s) : Split b (s.map (·⁻¹)) := by
  obtain ⟨t, u, rfl, ht, hu, h1, h2⟩ := h
  refine ⟨t.map (·⁻¹), u.map (·⁻¹), by simp, by simpa, by simpa, fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨a, haM, rfl⟩ := Multiset.mem_map.1 ha
    exact near_inv (.inl rfl) (h1 a haM)
  · obtain ⟨a, haM, rfl⟩ := Multiset.mem_map.1 ha
    simpa using near_inv (c := (-1 : L)) (.inr rfl) (by simpa using h2 a haM)

theorem split_tuple {b N : ℕ} {s : Multiset L} (hN : N = b + 1 + b) (h : Split b s) :
    ∃ z : Fin N → L, Finset.univ.val.map z = s ∧ ∀ j : Fin N,
      ((j : ℕ) < b + 1 → ‖z j - 1‖ < 1) ∧ (b + 1 ≤ (j : ℕ) → ‖z j + 1‖ < 1) := by
  obtain ⟨t, u, rfl, ht, hu, h1, h2⟩ := h
  have hl : (t.toList ++ u.toList).length = N := by simp [ht, hu, hN]
  refine ⟨fun j => (t.toList ++ u.toList).get (j.cast hl.symm), ?_, fun j => ⟨fun hj => ?_, fun hj => ?_⟩⟩
  · subst hl
    rw [Fin.univ_val_map]
    simp only [List.get_eq_getElem, Fin.val_cast, List.ofFn_getElem]
    rw [← Multiset.coe_add, Multiset.coe_toList, Multiset.coe_toList]
  · have : (j : ℕ) < t.toList.length := by simpa [ht] using hj
    simp only [List.get_eq_getElem, Fin.val_cast, List.getElem_append_left this]
    exact h1 _ (Multiset.mem_toList.1 (List.getElem_mem _))
  · have : t.toList.length ≤ (j : ℕ) := by simpa [ht] using hj
    simp only [List.get_eq_getElem, Fin.val_cast, List.getElem_append_right this]
    exact h2 _ (Multiset.mem_toList.1 (List.getElem_mem _))

theorem split_of_tuple {b N : ℕ} (hN : N = b + 1 + b) (z : Fin N → L)
    (h : ∀ j : Fin N, ((j : ℕ) < b + 1 → ‖z j - 1‖ < 1) ∧ (b + 1 ≤ (j : ℕ) → ‖z j + 1‖ < 1)) :
    Split b (Finset.univ.val.map z) := by
  subst hN
  refine ⟨Finset.univ.val.map fun i : Fin (b + 1) => z (i.castAdd b),
    Finset.univ.val.map fun i : Fin b => z (i.natAdd (b + 1)), ?_, by simp, by simp, ?_, ?_⟩
  · simp only [Fin.univ_val_map, Multiset.coe_add, Multiset.coe_eq_coe]
    rw [← List.ofFn_fin_append]
    apply List.Perm.of_eq
    congr 1
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
  · intro a ha
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 ha
    exact (h _).1 (by simp; omega)
  · intro a ha
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 ha
    exact (h _).2 (by simp)

end ArtinGaloisProofs.OldFormDetection
