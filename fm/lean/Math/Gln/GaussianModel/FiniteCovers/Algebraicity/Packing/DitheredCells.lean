import Gln.GaussianModel.FiniteCovers.Algebraicity.Shtukas.Counting.CellCounting

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Packing
open Shtuka₂ Shtuka₂.Count Real Function

structure Offsets {X : Type} [AddCommGroup X] (q : Setoid X) (B : ℕ) (η : ℝ) (k : ℕ) (K : ℝ) extends Dither q B η k K where
  diff (a a') : q a a' → ∃ e e', a - a' = v e - v e'

open Equiv in
theorem exists_offsets {X ι : Type} [AddCommGroup X] [Fintype ι] {N B : ℕ} [NeZero N] [NeZero B]
    (e : X ≃+ (ι → ZMod N)) {A G : ι → ℕ} (h : ∀ j, N = A j * G j) {η K : ℝ} (hη : Fintype.card ι ≤ η * B)
    (hK : ((∏ j, G j * B ^ 2 : ℕ) : ℝ) ≤ exp K) :
    Nonempty (Offsets (Setoid.ker fun x j => (e x j).val / A j) B η (5 ^ Fintype.card ι) K) := by
  classical
  have this (j) : NeZero (A j) := ⟨fun k => NeZero.ne N (by simp [h j, k])⟩
  have : Finite X := .of_equiv _ e.symm.toEquiv
  have A0 (j) := NeZero.pos (A j)
  have B0 := NeZero.pos B
  let D (j) := A j / B ^ 2 + 1
  let c (f : ι → ℕ) : X := e.symm fun j => f j
  refine ⟨{
    E := ∀ j, ZMod (A j)
    v z := c fun j => (z j).val
    rounding₂ x := c fun j => D j * ((e x j).val / D j)
    turn x b := .subRight fun j => (b * ((e x j).val % D j) : ℕ)
    reading := ?_
    bad x b := ?_
    count := le_trans (Nat.cast_le.2 ?_) hK
    few y := ?_
    diff a a' k := ⟨fun j => (e a j).val, fun j => (e a' j).val, e.injective (funext fun j => by
      have w (a) := congrArg (Nat.cast (R := ZMod N)) (Nat.div_add_mod (e a j).val (A j))
      have k : (e a j).val / A j = (e a' j).val / A j := congrFun k j
      simp only [Nat.cast_add, ZMod.natCast_zmod_val] at w
      simp only [map_sub, c, AddEquiv.apply_symm_apply, Pi.sub_apply, ZMod.val_natCast]
      have := w a
      rw [k] at this
      linear_combination w a' - this)⟩ }⟩
  · let f (x : X) (j) : Fin (G j) := ⟨(e x j).val / A j, Nat.div_lt_of_lt_mul ((ZMod.val_lt _).trans_eq (h j))⟩
    let g (x : X) (j) : Fin (A j) := ⟨(e x j).val % A j, Nat.mod_lt _ (A0 j)⟩
    have := (isChart_pair (f := f) (g := g) (Function.Injective.bijective_of_nat_card_le (fun x y k => ?_) ?_)).isReading_of_isChart 0
    · change IsEquipartitionReading (Setoid.ker f) at this
      convert this using 1
      exact Setoid.ext fun x y => by simp [Setoid.ker_def, f, funext_iff]
    · simp only [Prod.mk.injEq, funext_iff, f, g, Fin.mk.injEq] at k
      exact e.injective (funext fun j => ZMod.val_injective _ (Nat.ext_div_mod (k.1 j) (k.2 j)))
    · simp [Nat.card_congr e.toEquiv, ← Finset.prod_mul_distrib, mul_comm (G _), ← h]
  · let r (j) := b * ((e x j).val % D j)
    have one (j) : ({z : ∀ j, ZMod (A j) | (z j).val < r j}.ncard : ℝ) ≤ (B : ℝ)⁻¹ * Nat.card (∀ j, ZMod (A j)) := by
      refine ncard_le_of_equiv ((piSplitAt j _).trans (.prodComm _ _)) (fun _ => {z : ZMod (A j) | z.val < r j}) (fun _ => ?_)
        fun _ m => m
      have a : {z : ZMod (A j) | z.val < r j}.ncard ≤ r j := by
        simpa using Set.ncard_le_ncard_of_injOn (s := {z : ZMod (A j) | z.val < r j}) (t := Set.Iio (r j)) ZMod.val
          (fun _ m => m) (ZMod.val_injective _).injOn
      have l : B * r j ≤ A j := le_trans (by
        rw [sq, mul_assoc, ← sq]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul b.2.le (Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _)))))
        (Nat.mul_div_le (A j) (B ^ 2))
      rw [Nat.card_zmod, le_inv_mul_iff₀ (by positivity)]
      exact_mod_cast (Nat.mul_le_mul_left _ a).trans l
    refine le_trans (Nat.cast_le.2 ((Set.ncard_le_ncard fun z m => ?_).trans
      (Set.ncard_iUnion_le_of_fintype fun j => {z : ∀ j, ZMod (A j) | (z j).val < r j}))) ?_
    · by_contra k
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at k
      refine m (e.injective (funext fun j => ?_))
      have v : (z j - (r j : ℕ)).val = (z j).val - r j := by
        have := ZMod.val_cast_of_lt ((k j).trans_lt (ZMod.val_lt _))
        rw [ZMod.val_sub (by rw [this]; exact k j), this]
      have w := congrArg (Nat.cast (R := ZMod N)) (Nat.div_add_mod (e x j).val (D j))
      rw [ZMod.natCast_zmod_val] at w
      simp only [map_add, map_nsmul, c, AddEquiv.apply_symm_apply, Pi.add_apply, Pi.smul_apply, subRight_apply,
        Pi.sub_apply]
      rw [v, Nat.cast_sub (k j)]
      simp only [r, nsmul_eq_mul, Nat.cast_mul, Nat.cast_add] at w ⊢
      linear_combination -(b.1 : ZMod N) * w
    · grw [Nat.cast_sum, Finset.sum_le_sum fun j _ => one j]
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, Finset.card_univ]
      gcongr
      rwa [mul_inv_le_iff₀ (by positivity)]
  · refine ((Set.ncard_le_ncard ?_).trans (Set.ncard_image_le (s := Set.univ)
      (f := fun z : ∀ j, Fin (G j * B ^ 2) => c fun j => D j * z j))).trans (by simp [Set.ncard_univ])
    rintro _ ⟨x, rfl⟩
    refine ⟨fun j => ⟨(e x j).val / D j, Nat.div_lt_of_lt_mul ((ZMod.val_lt _).trans_le ((h j).le.trans ?_))⟩, trivial, rfl⟩
    have : A j < B ^ 2 * D j := Nat.lt_mul_div_succ _ (by positivity)
    nlinarith
  · refine ((Set.ncard_le_ncard ?_).trans (Set.ncard_image_le (s := Set.univ) (f := fun z : ι → Fin 5 =>
      Quotient.mk _ (e.symm fun j => ((e y j).val + (z j - 2) * A j : ℤ))))).trans (by simp [Set.ncard_univ])
    rintro _ ⟨_, ⟨a, a', u, u', k, rfl⟩, rfl⟩
    let w (j) : ℤ := (e y j).val + ((e a j).val - (e a' j).val) + ((u j).val - (u' j).val)
    have this (j) : ∃ z : Fin 5, ((e y j).val / A j : ℤ) + (z - 2) = w j / A j := by
      have p : (0 : ℤ) < A j := Nat.cast_pos.2 (A0 j)
      have k : (e a j).val / A j = (e a' j).val / A j := congrFun k j
      have := Nat.div_add_mod (e a j).val (A j)
      have := k ▸ Nat.div_add_mod (e a' j).val (A j)
      have := Nat.mod_lt (e a j).val (A0 j)
      have := Nat.mod_lt (e a' j).val (A0 j)
      have := ZMod.val_lt (u j)
      have := ZMod.val_lt (u' j)
      have l := Int.ediv_le_ediv p (show (e y j).val + -2 * (A j : ℤ) ≤ w j by simp only [w]; omega)
      have r := Int.ediv_le_ediv p (show w j ≤ (e y j).val + 2 * (A j : ℤ) by simp only [w]; omega)
      rw [Int.add_mul_ediv_right _ _ p.ne'] at l r
      generalize ((e y j).val / A j : ℤ) = s at l r
      generalize w j / A j = t at l r
      exact ⟨⟨(t - s + 2).toNat, by omega⟩, by dsimp only; omega⟩
    choose z hz using this
    refine ⟨z, trivial, Quotient.sound (funext fun j => Int.natCast_inj.1 ?_)⟩
    have : e (y + (a - a') + ((c fun j => (u j).val) - c fun j => (u' j).val)) j = (w j : ℤ) := by simp [c, w]
    dsimp only
    rw [this, AddEquiv.apply_symm_apply, val_div (h j), val_div (h j),
      Int.add_mul_ediv_right _ _ (Nat.cast_ne_zero.2 (A0 j).ne'), hz]

variable {X X' : Type} [AddCommGroup X] [AddCommGroup X'] {q : Setoid X} {q' : Setoid X'} {r r' : ℕ}

def IsCell (q : Setoid X) (r : ℕ) : Prop :=
  ∀ (B : ℕ) [NeZero B], Nonempty (Offsets q B (r / B) (5 ^ r) (ent q + 2 * r * log B))

theorem IsCell.isReading_of_isCell (h : IsCell q r) : IsEquipartitionReading q := (h 1).some.reading

def weaken {B k k' : ℕ} {η η' K K' : ℝ} (D : Dither q B η k K) (a : η ≤ η') (b : k ≤ k') (c : K ≤ K') :
    Dither q B η' k' K' :=
  { D with
    bad x n := (D.bad x n).trans (by gcongr)
    count := D.count.trans (by gcongr)
    few y := (D.few y).trans b }

theorem IsCell.mono (h : IsCell q r) (le : r ≤ r') : IsCell q r' := fun B _ =>
  have := log_natCast_nonneg B
  ⟨weaken (h B).some.toDither (by gcongr) (by gcongr) (by gcongr), (h B).some.diff⟩

variable [Finite X] [Finite X']

theorem ent_prod (h : IsEquipartitionReading q) (h' : IsEquipartitionReading q') : ent (q.prod q') = ent q + ent q' := by
  rw [(h.prod h').ent_eq, h.ent_eq, h'.ent_eq, ← Nat.card_congr (Setoid.prodQuotientEquiv q q'), Nat.card_prod, Nat.cast_mul]
  have : Nonempty (Quotient q) := ⟨⟦0⟧⟩
  have : Nonempty (Quotient q') := ⟨⟦0⟧⟩
  exact log_mul (Nat.cast_pos.2 Nat.card_pos).ne' (Nat.cast_pos.2 Nat.card_pos).ne'

theorem isCell_bot : IsCell (⊥ : Setoid X) 0 := fun B _ => by
  refine ⟨⟨Unit, 0, id, fun _ _ => .refl _, isReading_bot, by simp, ?_, fun y => ?_⟩, fun a a' (k : a = a') => by simp [k]⟩
  · simp [exp_log (Nat.cast_pos.2 (Nat.card_pos (α := X)))]
  · refine (Set.ncard_image_le (Set.toFinite _)).trans ((Set.ncard_le_ncard (t := {y}) ?_).trans (by simp))
    rintro _ ⟨a, a', _, _, rfl : a = a', rfl⟩
    simp

theorem IsCell.comap (h : IsCell q r) (φ : X' →+ X) (onto : Surjective φ) : IsCell (q.comap φ) r := fun B _ => by
  classical
  obtain ⟨D⟩ := h B
  choose σ hσ using onto
  let e : X' ≃ X × φ.ker := ⟨fun x => (φ x, ⟨x - σ (φ x), by simp [hσ]⟩), fun z => σ z.1 + z.2, fun _ => by simp,
    fun ⟨x, y, (k : φ y = 0)⟩ => by simp [hσ, k]⟩
  have eq : q.comap φ = (q.prod ⊤).comap e := Setoid.ext fun _ _ => ⟨(⟨·, trivial⟩), (·.1)⟩
  have en : ent (q.comap φ) = ent q := by rw [eq, ent_comap, ent_prod D.reading isReading_top, ent_top, add_zero]
  obtain ⟨κ, hκ⟩ : ∃ κ : X' → φ.ker, ∀ y, φ y = 0 → κ y = y :=
    ⟨fun y => if k : φ y = 0 then ⟨y, k⟩ else 0, fun y k => by simp [k]⟩
  refine ⟨⟨D.E × φ.ker, fun z => σ (D.v z.1) + z.2, fun x => σ (D.rounding₂ (φ x)), fun x b => .prodShear (D.turn (φ x) b) fun z =>
    .addRight (κ (σ (D.v z) + b.1 • σ (D.rounding₂ (φ x)) - (σ (D.v (D.turn (φ x) b z)) + b.1 • x))),
    eq ▸ (D.reading.prod isReading_top).comap e, fun x b => ?_, ?_, fun y => le_trans ?_ (D.few (φ y))⟩, fun a a' k => ?_⟩
  · refine ncard_le_of_equiv (.prodComm _ _) _ (fun _ => D.bad (φ x) b) fun z bad k => bad ?_
    replace k : D.v (D.turn (φ x) b z.1) + b.1 • φ x = D.v z.1 + b.1 • D.rounding₂ (φ x) := k
    simp only [Equiv.prodShear_apply, Equiv.coe_addRight, AddSubgroup.coe_add]
    rw [hκ _ (by simp [hσ, k])]
    abel
  · rw [en]
    refine le_trans (Nat.cast_le.2 ((Set.ncard_le_ncard ?_).trans (Set.ncard_image_le (f := σ)))) D.count
    rintro _ ⟨x, rfl⟩
    exact ⟨_, ⟨φ x, rfl⟩, rfl⟩
  · refine Set.ncard_le_ncard_of_injOn (Quotient.map' φ fun _ _ => id) ?_ ?_
    · rintro _ ⟨_, ⟨a, a', ⟨z, u, (k : φ u = 0)⟩, ⟨z', u', (k' : φ u' = 0)⟩, same, rfl⟩, rfl⟩
      exact ⟨_, ⟨φ a, φ a', z, z', same, by simp [hσ, k, k']⟩, rfl⟩
    · rintro ⟨a⟩ - ⟨b⟩ - k
      exact Quotient.sound (s := q.comap φ) (Quotient.exact (s := q) k)
  · obtain ⟨z, z', k⟩ := D.diff _ _ k
    exact ⟨(z, ⟨a - a' - (σ (D.v z) - σ (D.v z')), by simp [hσ, k]⟩), (z', 0), by simp only [ZeroMemClass.coe_zero]; abel⟩

theorem isCell_leftRel (H : AddSubgroup X) : IsCell (QuotientAddGroup.leftRel H) 0 := by
  convert isCell_bot.comap (QuotientAddGroup.mk' H) (QuotientAddGroup.mk'_surjective H)
  exact Setoid.ext fun _ _ => Quotient.eq.symm

theorem IsCell.prod (h : IsCell q r) (h' : IsCell q' r') : IsCell (q.prod q') (r + r') := fun B _ => by
  obtain ⟨D⟩ := h B
  obtain ⟨D'⟩ := h' B
  refine ⟨⟨D.E × D'.E, Prod.map D.v D'.v, Prod.map D.rounding₂ D'.rounding₂, fun x b => (D.turn x.1 b).prodCongr (D'.turn x.2 b),
    D.reading.prod D'.reading, fun x b => ?_, ?_, fun y => ?_⟩, fun a a' k => ?_⟩
  · rw [Nat.cast_add, add_div, add_mul]
    refine le_trans ?_ (add_le_add
      (ncard_le_of_equiv (.prodComm D.E D'.E) _ (fun _ => D.bad x.1 b) (s := Prod.fst ⁻¹' {e | D.v (D.turn x.1 b e) + b.1 • x.1 ≠ D.v e + b.1 • D.rounding₂ x.1})
        fun _ => id)
      (ncard_le_of_equiv (.refl (D.E × D'.E)) _ (fun _ => D'.bad x.2 b) (s := Prod.snd ⁻¹' {e | D'.v (D'.turn x.2 b e) + b.1 • x.2 ≠ D'.v e + b.1 • D'.rounding₂ x.2})
        fun _ => id))
    rw [← Nat.cast_add, Nat.cast_le]
    refine le_trans (Set.ncard_le_ncard ?_) (Set.ncard_union_le _ _)
    exact fun z bad => not_and_or.1 fun k => bad (Prod.ext k.1 k.2)
  · rw [Set.range_prodMap, Set.ncard_prod, Nat.cast_mul, ent_prod D.reading D'.reading]
    grw [D.count, D'.count, ← exp_add]
    exact le_of_eq (by push_cast; ring_nf)
  · rw [pow_add]
    refine le_trans ?_ (Set.ncard_prod.trans_le (Nat.mul_le_mul (D.few y.1) (D'.few y.2)))
    refine Set.ncard_le_ncard_of_injOn (Setoid.prodQuotientEquiv q q').symm ?_ (Equiv.injective _).injOn
    rintro _ ⟨_, ⟨a, a', z, z', same, rfl⟩, rfl⟩
    exact ⟨⟨_, ⟨a.1, a'.1, z.1, z'.1, same.1, rfl⟩, rfl⟩, _, ⟨a.2, a'.2, z.2, z'.2, same.2, rfl⟩, rfl⟩
  · obtain ⟨u, u', l⟩ := D.diff _ _ k.1
    obtain ⟨v, v', r⟩ := D'.diff _ _ k.2
    exact ⟨(u, v), (u', v'), Prod.ext l r⟩

theorem isCell_sides {ι : Type} [Fintype ι] {N : ℕ} [NeZero N] (φ : X →+ ι → ZMod N) (onto : Surjective φ) {A : ι → ℕ}
    (h : ∀ j, A j ∣ N) : IsCell (Setoid.ker fun x j => (φ x j).val / A j) (Fintype.card ι) := by
  refine IsCell.comap (q := Setoid.ker fun (x : ι → ZMod N) j => (x j).val / A j) (fun B _ => ?_) φ onto
  choose G h using h
  have B0 : (0 : ℝ) < B := Nat.cast_pos.2 (NeZero.pos B)
  have ex {K} := exists_offsets (B := B) (K := K) (.refl (ι → ZMod N)) h (div_mul_cancel₀ _ B0.ne').ge
  have rd : IsEquipartitionReading (Setoid.ker fun (x : ι → ZMod N) j => (x j).val / A j) := (ex (le_exp_log _)).some.reading
  refine ex ?_
  have le := Nat.card_le_card_of_injective (β := Quotient (Setoid.ker fun (x : ι → ZMod N) j => (x j).val / A j))
    (fun g : ∀ j, Fin (G j) => ⟦fun j => (A j * g j : ℕ)⟧) fun g g' k => funext fun j => by
      have A0 := Nat.pos_of_mul_pos_right (h j ▸ NeZero.pos N)
      have v (g : Fin (G j)) : ((A j * g : ℕ) : ZMod N).val / A j = g := by
        rw [ZMod.val_natCast_of_lt (h j ▸ Nat.mul_lt_mul_of_pos_left g.2 A0), Nat.mul_div_cancel_left _ A0]
      exact Fin.ext ((v _).symm.trans ((congrFun (Quotient.exact k) j).trans (v _)))
  simp only [Nat.card_pi, Nat.card_fin] at le
  rw [rd.ent_eq, exp_add, Finset.prod_mul_distrib, Nat.cast_mul]
  refine mul_le_mul ((Nat.cast_le.2 le).trans (le_exp_log _)) ((le_exp_log _).trans_eq ?_) (by positivity) (by positivity)
  simp [mul_assoc, mul_left_comm]

end FiniteCoverTheory.DivisibilityMarkings.Packing
