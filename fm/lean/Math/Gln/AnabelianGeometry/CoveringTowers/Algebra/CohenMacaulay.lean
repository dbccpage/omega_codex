import Gln.AnabelianGeometry.CoveringTowers.Algebra.Grade
import Gln.AnabelianGeometry.CoveringTowers.Algebra.Height
import Gln.AnabelianGeometry.CoveringTowers.Algebra.Serre

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower

open IsLocalRing

variable {R S ι : Type*} [CommRing R] [CommRing S] [Fintype ι] {x : ι → R} {I : Ideal R}

variable (R) in
structure IsCohenMacaulay : Prop where
  isNoetherianRing : IsNoetherianRing R
  exists_isRegularFamily : ∀ {I : Ideal R} {n : ℕ}, n ≤ I.height →
    ∃ x : Fin n → R, (∀ i, x i ∈ I) ∧ IsRegularFamily R x

theorem Grade.exists_of_isAssociatedPrime [IsNoetherianRing R] {q : Ideal R}
    (hq : IsAssociatedPrime q (R ⧸ I)) : ∃ r, ∀ a, a ∈ q ↔ a * r ∈ I := by
  obtain ⟨-, m, rfl⟩ := isAssociatedPrime_iff.1 hq
  obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  exact ⟨r, fun a => Submodule.mem_colon_singleton.trans (Submodule.Quotient.mk_eq_zero I)⟩

namespace IsCohenMacaulay

variable (R) in
theorem of_isRegularRing [IsRegularRing R] : IsCohenMacaulay R := by
  refine ⟨inferInstance, fun {I n} hn => ?_⟩
  have h₀ : IsRegularFamily R (Empty.elim : Empty → R) := fun _ i => i.elim
  suffices ∃ y : Fin n → R, (∀ i, y i ∈ I) ∧ IsRegularFamily R (Sum.elim Empty.elim y) by
    obtain ⟨y, hI, hy⟩ := this
    exact ⟨y, hI, hy.comp (f := Sum.inr) Sum.inr_injective⟩
  refine Grade.exists_extension h₀ n fun κ _ x hx hκ r hr => ?_
  by_contra hne
  obtain ⟨q, hq, hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing R
    (Submodule.Quotient.mk r : R ⧸ Ideal.span (Set.range x))
    (mt (Submodule.Quotient.mk_eq_zero _).1 hne)
  have := hq.isPrime
  have hIq : I ≤ q := fun a ha =>
    hle (Submodule.mem_colon_singleton.2 ((Submodule.Quotient.mk_eq_zero _).2 (hr a ha)))
  obtain ⟨t, ht⟩ := Grade.exists_of_isAssociatedPrime hq
  let A := Localization.AtPrime q
  have : IsRegularLocalRing A := isRegularRing_iff.1 ‹_› q
  obtain ⟨d, y, hy⟩ := RegularLocal.exists_isRegularSystem A
  have hd : n ≤ d := by
    have := WithBot.coe_le_coe.2 (hn.trans (Ideal.height_mono hIq))
    rw [← IsLocalization.AtPrime.ringKrullDim_eq_height q A, hy.ringKrullDim_eq,
      Fintype.card_fin] at this
    exact_mod_cast this
  have key := Grade.mem_span_of_mul_mem (hx.algebraMap A) hy.isRegularFamily hy.mem
    (lt_of_lt_of_le (by simpa using hκ) hd) (r := algebraMap R A t)
  rw [Set.range_comp' (algebraMap R A) x, ← Ideal.map_span] at key
  have hmax : maximalIdeal A ≤
      ((Ideal.span (Set.range x)).map (algebraMap R A)).colon {algebraMap R A t} := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_le_iff_le_comap]
    intro a ha
    simpa using Ideal.mem_map_of_mem (algebraMap R A) ((ht a).1 ha)
  obtain ⟨s, hs, h⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff q.primeCompl A _ _).1
    (key fun a ha => Submodule.mem_colon_singleton.1 (hmax ha))
  exact hs ((ht s).2 h)

variable (R) in
theorem of_isRegularLocalRing [IsRegularLocalRing R] : IsCohenMacaulay R :=
  have := RegularLocal.isRegularRing R
  of_isRegularRing R

theorem mem_span_of_mul_mem (h : IsCohenMacaulay R) (hx : IsRegularFamily R x)
    (hI : Fintype.card ι < I.height) {r : R} (hr : ∀ a ∈ I, a * r ∈ Ideal.span (Set.range x)) :
    r ∈ Ideal.span (Set.range x) := by
  have := h.isNoetherianRing
  obtain ⟨y, hI, hy⟩ :=
    h.exists_isRegularFamily (n := Fintype.card ι + 1) (Order.add_one_le_of_lt hI)
  exact Grade.mem_span_of_mul_mem hx hy hI (Nat.lt_succ_self _) hr

theorem exists_extension (h : IsCohenMacaulay R) (hx : IsRegularFamily R x) {n : ℕ}
    (hI : (Fintype.card ι + n : ℕ) ≤ I.height) :
    ∃ y : Fin n → R, (∀ i, y i ∈ I) ∧ IsRegularFamily R (Sum.elim x y) :=
  have := h.isNoetherianRing
  Grade.exists_extension hx n fun _ _ _ hy hκ _ =>
    h.mem_span_of_mul_mem hy ((Nat.cast_lt.2 hκ).trans_le hI)

omit [Fintype ι] in
theorem isRegularFamily_of_forall_height (h : IsCohenMacaulay R)
    (hx : ∀ s : Finset ι, s.card ≤ (Ideal.span (x '' s)).height) : IsRegularFamily R x := by
  classical
  refine isRegularFamily_self_iff.2 fun s => s.strongInductionOn fun s ih i hi r hr => ?_
  have hs : IsRegularFamily R (x ∘ (Subtype.val : s → ι)) := by
    refine isRegularFamily_self_iff.2 fun t j hj => ?_
    have hj' : j.1 ∉ t.image Subtype.val := by simpa using hj
    rw [Set.image_comp, ← Finset.coe_image]
    exact ih _ ⟨Finset.image_subset_iff.2 fun k _ => k.2, fun h => hj' (h j.2)⟩ j hj'
  have := h.mem_span_of_mul_mem hs (r := r)
    ((Nat.cast_lt.2 (by simp [hi])).trans_le (hx (insert i s)))
  rw [Grade.range_comp_val, Finset.coe_insert, Set.image_insert_eq] at this
  refine this fun a ha => ?_
  obtain ⟨b, j, hj, rfl⟩ := Ideal.mem_span_insert.1 ha
  rw [add_mul, mul_assoc]
  exact add_mem (Ideal.mul_mem_left _ _ hr) (Ideal.mul_mem_right _ _ hj)

section Local

variable [IsLocalRing R]

theorem height_sup_span_singleton_le (h : IsCohenMacaulay R) (I : Ideal R) {a : R}
    (ha : a ∈ maximalIdeal R) : (I ⊔ Ideal.span {a}).height ≤ I.height + 1 := by
  have := h.isNoetherianRing
  cases hn : I.height with
  | top => simp
  | coe n =>
  by_contra! hlt
  obtain ⟨x, hxI, hx⟩ := h.exists_isRegularFamily hn.ge
  obtain ⟨z, hz, hreg⟩ := Grade.exists_nonZeroDivisor (I := I ⊔ Ideal.span {a})
    (fun s : Finset (Fin n) => Ideal.span (x '' s)) fun s r => by
      rw [← Grade.range_comp_val]
      exact h.mem_span_of_mul_mem (hx.comp Subtype.val_injective)
        ((le_add_right (by simpa using s.card_le_univ)).trans_lt hlt)
  have unmixed r := h.mem_span_of_mul_mem (hx.option hreg) (I := I ⊔ Ideal.span {a})
    (by simpa using hlt) (r := r)
  rw [show Set.range (fun o : Option _ => o.elim z x) = insert z (Set.range x) from
    Option.range_eq _] at unmixed
  simp only [Ideal.mem_span_insert] at unmixed
  specialize hreg .univ
  rw [Finset.coe_univ, Set.image_univ] at hreg
  set J := Ideal.span (Set.range x)
  rw [sup_comm] at hz unmixed
  obtain ⟨c, u, hu, rfl⟩ := Ideal.mem_span_singleton_sup.1 hz
  have mem (r : R) : r ∈ J.colon I ↔ ∀ b ∈ I, b * r ∈ J := by
    simp [Submodule.mem_colon, mul_comm]
  have hc : Ideal.span {c} * J.colon I ≤ J := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
      (maximalIdeal_le_jacobson _) (Ideal.span_singleton_mul_le_iff.2 fun r hr => ?_)
    rw [mem] at hr
    obtain ⟨t, j, hj, e⟩ := unmixed (c * r) fun b hb => by
      obtain ⟨d, v, hv, rfl⟩ := Ideal.mem_span_singleton_sup.1 hb
      exact ⟨d * r, _, hr _ (sub_mem (I.mul_mem_left c hv) (I.mul_mem_left d hu)), by ring⟩
    have ht (b : R) (hb : b ∈ I) : b * t ∈ J := hreg _ <| by
      convert sub_mem (J.mul_mem_left c (hr b hb)) (J.mul_mem_left b hj) using 1
      linear_combination -b * e
    rw [show c * r = j + u * t + a * (c * t) by linear_combination e]
    exact Submodule.add_mem_sup (add_mem hj (ht u hu)) (Ideal.mul_mem_mul ha
      (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self c) ((mem t).2 ht)))
  obtain ⟨w, hw, hwreg⟩ := Grade.exists_nonZeroDivisor (I := I) (fun _ : Unit => J)
    fun _ r hr => hreg r <| by
      convert add_mem (J.mul_mem_left a (Ideal.span_singleton_mul_le_iff.1 hc r ((mem r).2 hr)))
        (hr u hu) using 1
      ring
  have := (add_le_add (hx.card_le_height (I := J) fun i => Ideal.subset_span ⟨i, rfl⟩) le_rfl).trans
    (Height.height_add_one_le (J := J) (Ideal.span_le.2 (Set.range_subset_iff.2 hxI)) hw (hwreg ()))
  rw [hn, Fintype.card_fin] at this
  exact n.not_succ_le_self (by exact_mod_cast this)

omit [Fintype ι] in
theorem height_sup_span_image_le (h : IsCohenMacaulay R) (I : Ideal R)
    (hm : ∀ i, x i ∈ maximalIdeal R) (s : Finset ι) :
    (I ⊔ Ideal.span (x '' s)).height ≤ I.height + s.card := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.coe_insert, Set.image_insert_eq, Ideal.span_insert, ← sup_assoc, sup_right_comm,
      Finset.card_insert_of_notMem hi, Nat.cast_succ, ← add_assoc]
    exact (h.height_sup_span_singleton_le _ (hm i)).trans (add_le_add ih le_rfl)

theorem height_sup_span_le (h : IsCohenMacaulay R) (I : Ideal R) (hm : ∀ i, x i ∈ maximalIdeal R) :
    (I ⊔ Ideal.span (Set.range x)).height ≤ I.height + Fintype.card ι := by
  simpa using h.height_sup_span_image_le I hm .univ

theorem height_map_le [Nontrivial S] (h : IsCohenMacaulay R) (hx : IsRegularFamily R x)
    {f : R →+* S} (hf : Function.Surjective f) (hker : RingHom.ker f = Ideal.span (Set.range x))
    (I : Ideal R) : (I.map f).height ≤ I.height :=
  have := h.isNoetherianRing
  (ENat.add_le_add_iff_right (by simp)).1 <| (hx.height_map hf hker I).trans_le <|
    h.height_sup_span_le I fun i =>
      le_maximalIdeal (RingHom.ker_ne_top f) (hker.ge (Ideal.subset_span ⟨i, rfl⟩))

theorem isRegularFamily_of_height (h : IsCohenMacaulay R) (hm : ∀ i, x i ∈ maximalIdeal R)
    (hx : Fintype.card ι ≤ (Ideal.span (Set.range x)).height) : IsRegularFamily R x := by
  classical
  refine h.isRegularFamily_of_forall_height fun s => (ENat.add_le_add_iff_right (by simp)).1 <|
    le_trans ?_ (h.height_sup_span_image_le _ hm sᶜ)
  rwa [← Nat.cast_add, s.card_add_card_compl, ← Ideal.span_union, Finset.coe_compl,
    Set.image_union_image_compl_eq_range]

end Local

end IsCohenMacaulay

end MainClauses.AnabelianReciprocity.Tower
