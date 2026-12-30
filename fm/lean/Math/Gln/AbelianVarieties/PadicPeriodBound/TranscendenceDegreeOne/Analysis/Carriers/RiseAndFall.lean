import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.ConjugateMoves

open Filter Topology Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Ca
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems HadamardCones
open JetTheory (NameSampleSpace Ren coord variableMap₂ Loc Indep FunOf pair finsetBoxSum)
open JetModuleSystems MumfordTateTateForms.LG Classical Cx Function
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {g δ J i a a' x x' : ℕ} [NeZero J] {X X' : Set ℕ} {f f' : ℕ → ℕ} {p : LetterRow g δ × ℕ} {y y' : Lt} {t : LetterRow g δ → LetterRow g δ → ℤ} {B : Mx g ℤ} {μ : Fin (g + g) → ℤ}
abbrev RowCopyMatrix (g δ J : ℕ) := Matrix (LtJ g δ J) (LtJ g δ J) ℤ
def at' (J : ℕ) [NeZero J] (p : LetterRow g δ × ℕ) : LtJ g δ J := (p.1, Fin.ofNat J p.2)
def RowShapeCondition (i a : ℕ) (r : LetterRow g δ) : Prop := Lt.Has ⟨i, a, 0⟩ r
theorem has_c (x : ℕ) {r : LetterRow g δ} : Lt.Has ⟨i, a, x⟩ r ↔ RowShapeCondition i a r := .rfl
theorem of_iff (h : x < J) (r : Fin J) : r = Fin.ofNat J x ↔ (r : ℕ) = x := by simp [Fin.ext_iff, Nat.mod_eq_of_lt h]
theorem at_val (h : p.2 < J) : ((at' J p).2 : ℕ) = p.2 := Nat.mod_eq_of_lt h
theorem at_iff (h : p.2 < J) (r) : r = at' J p ↔ r.1 = p.1 ∧ (r.2 : ℕ) = p.2 := Prod.ext_iff.trans (and_congr .rfl (of_iff h _))
theorem at_inj {q} (h : p.2 < J) (h' : q.2 < J) : at' J q = at' J p ↔ q = p := by rw [at_iff h, at_val h']; exact (Prod.ext_iff (x := q)).symm
def sf (X : Set ℕ) (f : ℕ → ℕ) : RowCopyMatrix g δ J := fun r r' => if r'.1 = r.1 ∧ (r.2 : ℕ) ∈ X ∧ (r'.2 : ℕ) = f r.2 then 1 else 0
theorem shiftMatrix_row (h : p.2 < J) (h' : f p.2 < J) : (sf X f : RowCopyMatrix g δ J) (at' J p) = if p.2 ∈ X then Pi.single (at' J (p.1, f p.2)) 1 else 0 := by
  funext r
  rw [sf, at_val h]
  by_cases m : p.2 ∈ X <;> simp only [m, if_true, if_false, Pi.single_apply, at_iff (p := (p.1, f p.2)) h', true_and, false_and, and_false, Pi.zero_apply]
  rfl
theorem shiftMatrix_row_eq_zero_of_notMem (h : p.2 < J) (m : p.2 ∉ X) : (sf X f : RowCopyMatrix g δ J) (at' J p) = 0 := funext fun r => if_neg fun q => m (at_val h ▸ q.2.1)
theorem mul_nil {A A' : RowCopyMatrix g δ J} (h : ∀ r s r', A r s ≠ 0 → A' s r' = 0) : A * A' = 0 := by
  ext r r'; exact Finset.sum_eq_zero fun s _ => by_contra fun n => right_ne_zero_of_mul n (h _ _ _ (left_ne_zero_of_mul n))
theorem shiftMatrix_support {r r'} (h : (sf X f : RowCopyMatrix g δ J) r r' ≠ 0) : r'.1 = r.1 ∧ (r.2 : ℕ) ∈ X ∧ (r'.2 : ℕ) = f r.2 := by_contra fun n => h (if_neg n)
theorem arrowMatrix_support {r r'} (h : (arr y y' t : RowCopyMatrix g δ J) r' r ≠ 0) : y'.Has r'.1 ∧ y.Has r.1 ∧ r'.2 = Fin.ofNat J y'.c ∧ r.2 = Fin.ofNat J y.c := by_contra fun n => h (if_neg n)
theorem shift_mul_shift_eq_zero (h : ∀ x ∈ X, f x ∉ X') : (sf X f * sf X' f' : RowCopyMatrix g δ J) = 0 := mul_nil fun _ _ _ n => if_neg fun q => h _ (shiftMatrix_support n).2.1 ((shiftMatrix_support n).2.2 ▸ q.2.1)
theorem abs_shiftMatrix_le_one (r r') : |(sf X f : RowCopyMatrix g δ J) r r'| ≤ 1 := by rw [sf]; split_ifs <;> simp
theorem arrowMatrix_mul_shiftMatrix_eq_zero (h : y.c < J) (m : y.c ∉ X) : (arr y y' t * sf X f : RowCopyMatrix g δ J) = 0 :=
  mul_nil fun _ _ _ n => if_neg fun q => m ((of_iff h _).1 (arrowMatrix_support n).2.2.2 ▸ q.2.1)
theorem shiftMatrix_mul_arrowMatrix_eq_zero (h : y'.c < J) (m : ∀ x ∈ X, f x ≠ y'.c) : (sf X f * arr y y' t : RowCopyMatrix g δ J) = 0 :=
  mul_nil fun _ _ _ n => if_neg fun q => m _ (shiftMatrix_support n).2.1 ((shiftMatrix_support n).2.2.symm.trans ((of_iff h _).1 q.2.2.1))
theorem arrowMatrix_mul_shiftMatrix_singleton (h : x < J) (h' : x' < J) : (arr ⟨i, a, x⟩ y' t * sf {x} fun _ => x' : RowCopyMatrix g δ J) = arr ⟨i, a, x'⟩ y' t := by
  ext r r'
  rw [mul_apply, Finset.sum_eq_single (at' J (r'.1, x)) (fun s _ n => by
    rw [sf, if_neg fun q => n ((at_iff (p := (r'.1, x)) h _).2 ⟨q.1.symm, q.2.1⟩), mul_zero]) (by simp)]
  by_cases q : (r'.2 : ℕ) = x' <;> simp [sf, arr, at', Nat.mod_eq_of_lt h, of_iff h', q, has_c x', has_c x, -Fin.ofNat_eq_cast] <;> congr
theorem shift_const_mul_apply (h' : x' < J) (A : RowCopyMatrix g δ J) (r r') : ((sf X fun _ => x') * A : RowCopyMatrix g δ J) r r' = if (r.2 : ℕ) ∈ X then A (at' J (r.1, x')) r' else 0 := by
  rw [mul_apply, Finset.sum_eq_single (at' J (r.1, x')) (fun s _ n => by
    rw [sf, if_neg fun q => n ((at_iff (p := (r.1, x')) h' _).2 ⟨q.1, q.2.2⟩), zero_mul]) (by simp)]
  simp [sf, at', Nat.mod_eq_of_lt h']
theorem shiftMatrix_singleton_mul_arrowMatrix (h : x < J) (h' : x' < J) : ((sf {x} fun _ => x') * arr y ⟨i, a, x'⟩ t : RowCopyMatrix g δ J) = arr y ⟨i, a, x⟩ t := by
  ext r r'
  rw [shift_const_mul_apply h']
  by_cases q : (r.2 : ℕ) = x <;> simp [arr, at', of_iff h, q, has_c x', has_c x, -Fin.ofNat_eq_cast] <;> congr
theorem shiftMatrix_pair {z : ℕ} (n : x ≠ x') (h' : x' < J) : (sf {x, x'} fun _ => z : RowCopyMatrix g δ J) = (sf {x'} fun _ => z) + (sf {x} fun _ => x') * sf {x'} fun _ => z := by
  ext r r'
  rw [Matrix.add_apply, shift_const_mul_apply h']
  by_cases q : (r.2 : ℕ) = x <;> simp [sf, at', Nat.mod_eq_of_lt h', q, n]
section
variable {S C : Type} [CommRing S] {T : Mx g S} {u : S}
theorem tens_ne {r r' : LtJ g δ J} (h : (tens (C := C) T u).a r r' ≠ 0) : r.2 = r'.2 ∧ (y.Has r.1 ↔ y.Has r'.1) := by
  have q : r.2 = r'.2 ∧ r.1.2 = r'.1.2 := by_contra fun n => h (if_neg n)
  have := right_ne_zero_of_mul fun e => h ((if_pos q).trans e)
  refine ⟨q.1, and_congr (by rw [q.2]) (forall_congr' fun s => iff_congr ?_ .rfl)⟩
  have := fun e => this (Finset.prod_eq_zero (Finset.mem_univ s) e)
  cases e : r.1.1 s <;> cases e' : r'.1.1 s <;> simp_all
theorem tens_copy (r r' : LetterRow g δ) (q q' : Fin J) : (tens (C := C) T u).a (r, q) (r', q) = (tens (C := C) T u).a (r, q') (r', q') := by simp [tens, Aff.lin]
theorem cen_of {A : RowCopyMatrix g δ J} (d : LetterRow g δ → Fin J → Fin J → ℤ) (e : ∀ r r', A r r' = if r'.1 = r.1 then d r.1 r.2 r'.2 else 0)
    (k : ∀ r r', (y.Has r ↔ y.Has r') → d r = d r') : Commute ((1 + A).map (↑)) (tens (C := C) T u).a := by
  rw [show (1 + A).map (↑) = 1 + A.map ((↑) : ℤ → S) from (map_add (Int.castRingHom S).mapMatrix 1 A).trans (by rw [map_one]; rfl)]
  refine (Commute.one_left _).add_left ?_
  ext r r'
  obtain ⟨r, q⟩ := r
  obtain ⟨r', q'⟩ := r'
  refine (Finset.sum_eq_single (r, q') (fun s _ n => by_contra fun o => n ?_) (by simp)).trans (.trans ?_ (Finset.sum_eq_single (r', q) (fun s _ n => by_contra fun o => n ?_) (by simp)).symm)
  · exact Prod.ext (by_contra fun z => left_ne_zero_of_mul o (by simp [e, z])) (tens_ne (y := y) (right_ne_zero_of_mul o)).1
  swap
  · exact Prod.ext (by_contra fun z => right_ne_zero_of_mul o (by simp [e, Ne.symm z])) (tens_ne (y := y) (left_ne_zero_of_mul o)).1.symm
  change _ * (tens T u).a _ _ = (tens T u).a _ _ * A.map _ _ _
  rw [mul_comm, tens_copy r r' q' q]
  by_cases o : (tens (C := C) T u).a (r, q) (r', q) = 0
  · rw [o, zero_mul, zero_mul]
  · simp only [map_apply, e, if_true, k _ _ (tens_ne o).2]
theorem commute_one_add_smul_shiftMatrix (m : ℤ) : Commute ((1 + m • (sf X f : RowCopyMatrix g δ J)).map (↑)) (tens (C := C) T u).a :=
  cen_of (y := ⟨0, 0, 0⟩) (fun _ q q' => if (q : ℕ) ∈ X ∧ (q' : ℕ) = f q then m else 0) (fun r r' => by simp [sf, ite_and]) fun _ _ _ => rfl
theorem cen_add : Commute ((1 + (arr ⟨i, a, x'⟩ ⟨i, a, x⟩ fun r' r => if r' = r then 1 else 0 : RowCopyMatrix g δ J)).map (↑)) (tens (C := C) T u).a :=
  cen_of (y := ⟨i, a, 0⟩) (fun r q q' => if RowShapeCondition i a r ∧ q = Fin.ofNat J x ∧ q' = Fin.ofNat J x' then 1 else 0)
    (fun r r' => by by_cases q : r'.1 = r.1 <;> simp [arr, q, has_c x', has_c x, eq_comm (a := r.1)] <;> congr) fun _ _ e => by simp only [has_c] at e; simp only [e]
theorem tens_base {r : LtJ g δ J} (h : Lt.Has ⟨0, 0, x⟩ r.1) : (tens (C := C) T u).a r = Pi.single r 1 := by
  have e : ∀ r : LetterRow g δ, Lt.Has ⟨0, 0, x⟩ r → r = (fun _ => none, 0) := fun r h => Prod.ext (funext fun s => by simpa using h.2 s) (Fin.ext h.1)
  funext r'
  by_cases q : r' = r
  · simp [q, tens, Aff.lin, e _ h]
  · rw [Pi.single_eq_of_ne q]
    exact by_contra fun n => q (Prod.ext ((e _ ((tens_ne n).2.1 h)).trans (e _ h).symm) (tens_ne (y := ⟨0, 0, 0⟩) n).1.symm)
end
abbrev ShapedRows (g δ i a : ℕ) := Lt.σ ⟨i, a, 0⟩ g δ
abbrev fl (B : Mx g ℤ) (μ : Fin (g + g) → ℤ) (r' r : LetterRow g δ) : ℤ := fill μ r' r + fill (μ ᵥ* B.map (↑)) r r'
theorem nil_one : (SignedMove.nil [(1, y, y')] B μ : RowCopyMatrix g δ J) = arr y y' (fl B μ) := by simp [SignedMove.nil]; rfl
theorem nil_two {z z'} : (SignedMove.nil [(1, y, y'), (-1, z, z')] B μ : RowCopyMatrix g δ J) = arr y y' (fl B μ) - arr z z' (fl B μ) := by simp [SignedMove.nil, sub_eq_add_neg]; rfl
theorem fill_bd {m : ℤ} (h : ∀ i, |μ i| ≤ m) (r r' : LetterRow g δ) : |fill μ r r'| ≤ (2 * δ + 1) * ((g + g) * m) :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun s _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ m fun b _ => by
    split_ifs; exacts [h b, abs_zero.trans_le ((abs_nonneg _).trans (h b))])).trans_eq (by simp))
theorem vec_bd (B : Mx g ℤ) : ∃ C : ℕ, ∀ (μ : Fin (g + g) → ℤ) (m : ℤ), (∀ i, |μ i| ≤ m) → ∀ i, |(μ ᵥ* B) i| ≤ C * m := ⟨∑ i, ∑ j, (B j i).natAbs, fun μ m h i => by
  change |∑ j, μ j * B j i| ≤ _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => show _ ≤ |B j i| * m by
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_left (h j) (abs_nonneg _)).trans ?_)
  rw [← Finset.sum_mul]; push_cast
  exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun i => ∑ j, |B j i|) (fun _ _ => by positivity) (Finset.mem_univ i)) ((abs_nonneg _).trans (h i))⟩
theorem exists_abs_arrowMatrix_le_mul (δ) (B : Mx g ℤ) : ∃ C : ℕ, ∀ (J : ℕ) [NeZero J] y y' (μ : Fin (g + g) → ℤ) (m : ℕ), (∀ i, |μ i| ≤ m) → ∀ r r', |(arr y y' (fl B μ) : RowCopyMatrix g δ J) r r'| ≤ C * m := by
  obtain ⟨C, h⟩ := vec_bd (B.map (↑))
  refine ⟨(2 * δ + 1) * (g + g) * (1 + C), fun J _ y y' μ m q r r' => ?_⟩
  rw [arr]; split_ifs
  · exact (abs_add_le _ _).trans ((add_le_add (fill_bd q _ _) (fill_bd (h μ m q) _ _)).trans_eq (by push_cast; ring))
  · rw [abs_zero]; positivity
variable (hi : i < 2 * δ + 1) (ha : a' < 2 * δ + 1)
def xs (q : ShapedRows g δ i a × Fin (g + g)) : ShapedRows g δ (i + 1) a' := ⟨(update q.1.1.1 ⟨i, hi⟩ (some q.2), ⟨a', ha⟩), rfl, fun s => by
  by_cases e : s = ⟨i, hi⟩
  · simp [e]
  · have := q.1.2.2 s
    have e' : (s : ℕ) ≠ i := fun o => e (Fin.ext o)
    simp only [update_of_ne e] at this ⊢; rw [this]; omega⟩
theorem shapedRow_apply_eq_none (α : ShapedRows g δ i a) : α.1.1 ⟨i, hi⟩ = none := by simpa using α.2.2 ⟨i, hi⟩
theorem shapedRow_ext {α β : ShapedRows g δ i a} (e : α.1.1 = β.1.1) : α = β := Subtype.ext (Prod.ext e (Fin.ext (α.2.1.trans β.2.1.symm)))
theorem successorIndex_injective : Injective (xs (g := g) (a := a) hi ha) := fun p q e => by
  have e := congrFun (congrArg (·.1.1) e)
  refine Prod.ext (shapedRow_ext (funext fun s => ?_)) (by simpa [xs] using e ⟨i, hi⟩)
  by_cases o : s = ⟨i, hi⟩
  · rw [o, shapedRow_apply_eq_none, shapedRow_apply_eq_none]
  · simpa [xs, o] using e s
theorem successorIndex_bijective (h : a < 2 * δ + 1) : Bijective (xs (g := g) (a := a) hi ha) := ⟨successorIndex_injective hi ha, fun β => by
  obtain ⟨b, e⟩ := Option.isSome_iff_exists.1 ((β.2.2 ⟨i, hi⟩).2 (Nat.lt_succ_self i))
  refine ⟨(⟨(update β.1.1 ⟨i, hi⟩ none, ⟨a, h⟩), rfl, fun s => ?_⟩, b), shapedRow_ext (by simp [xs, ← e])⟩
  by_cases o : s = ⟨i, hi⟩
  · simp [o]
  · have := β.2.2 s
    have e' : (s : ℕ) ≠ i := fun q => o (Fin.ext q)
    simp only [update_of_ne o] at this ⊢; rw [this]; omega⟩
theorem fill_successorIndex (α : ShapedRows g δ i a) (q : ShapedRows g δ i a × Fin (g + g)) : fill μ (xs hi ha q).1 α.1 = if α = q.1 then μ q.2 else 0 := by
  split_ifs with e
  · exact (fill_of_update (μ' := μ) (shapedRow_apply_eq_none hi α) (e ▸ rfl)).1
  refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun b _ => if_neg fun o => e ?_
  have h₁ := ((xs hi ha q).2.2 s).1 (by simp [o.2])
  have h₂ := (α.2.2 s).not.1 (by simp [o.1])
  obtain rfl : s = ⟨i, hi⟩ := Fin.ext (by simp only at h₁ h₂ ⊢; omega)
  exact (congrArg Prod.fst (successorIndex_injective hi ha (a₂ := (α, b)) (shapedRow_ext o.2))).symm
omit hi ha in
theorem fill_zero (α : ShapedRows g δ i a) (β : ShapedRows g δ (i + 1) a') : fill μ α.1 β.1 = 0 := Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun b _ => if_neg fun o => by
  have h₁ := (α.2.2 s).1 (by simp [o.2])
  have h₂ := (β.2.2 s).not.1 (by simp [o.1])
  simp only at h₁ h₂; omega
omit hi ha in
theorem arrowMatrix_row_eq_single {i'} (α : ShapedRows g δ i a) (β : ShapedRows g δ i' a') {m : ℤ} (e : ∀ α' : ShapedRows g δ i a, t β.1 α'.1 = if α' = α then m else 0) :
    (arr ⟨i, a, x⟩ ⟨i', a', x'⟩ t : RowCopyMatrix g δ J) (at' J (β.1, x')) = Pi.single (at' J (α.1, x)) m := by
  funext r
  by_cases q : Lt.Has ⟨i, a, x⟩ r.1 ∧ r.2 = Fin.ofNat J x
  · rw [arr, if_pos ⟨β.2, q.1, rfl, q.2⟩, Pi.single_apply]
    exact (e ⟨_, q.1⟩).trans (if_congr (Subtype.ext_iff.trans ⟨fun o => Prod.ext o q.2, congrArg Prod.fst⟩) rfl rfl)
  · rw [arr, if_neg fun o => q ⟨o.2.1, o.2.2.2⟩, Pi.single_eq_of_ne fun o => q (by rw [o]; exact ⟨α.2, rfl⟩)]
theorem fall_single_vecMul_inv_apply (h : a < 2 * δ + 1) (u : IsUnit B) (m : ℤ) (q : ShapedRows g δ i a × Fin (g + g)) (β : ShapedRows g δ (i + 1) a') :
    fl B (Pi.single q.2 m ᵥ* B⁻¹) q.1.1 β.1 = if β = xs hi ha q then m else 0 := by
  obtain ⟨p, rfl⟩ := (successorIndex_bijective hi ha h).2 β
  rw [fl, fill_zero, zero_add, fill_successorIndex, show B.map (↑) = B from rfl, vecMul_vecMul, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 u), vecMul_one]
  simp only [(successorIndex_injective hi ha).eq_iff, Prod.ext_iff, Pi.single_apply, ite_and, eq_comm (a := q.1)]
def Prg (δ : ℕ) (B : Mx g ℤ) (i a i' a' : ℕ) : Prop := (∀ x x', x ≠ x' → SignedMove.IsAdmissibleMove δ [(1, ⟨i, a, x⟩, ⟨i', a', x'⟩)]) ∧ ∃ (U : Mx g ℤ) (φ : ShapedRows g δ i' a' → ShapedRows g δ i a × Fin (g + g)),
  Injective φ ∧ ∀ b m β (α : ShapedRows g δ i a), fl B (Pi.single b m ᵥ* U) β.1 α.1 = if α = (φ β).1 then if b = (φ β).2 then m else 0 else 0
omit hi ha in
theorem admissible_single_move {i'} (n : x ≠ x') (h : i ≤ 2 * δ + 1 ∧ a ≤ 2 * δ ∧ i' ≤ 2 * δ + 1 ∧ a' ≤ 2 * δ ∧ (i' = i + 1 ∧ a' = a ∨ i' + 1 = i ∧ a' + 1 = a)) :
    SignedMove.IsAdmissibleMove δ [(1, ⟨i, a, x⟩, ⟨i', a', x'⟩)] := by simpa [SignedMove.IsAdmissibleMove, Lt.IsAdmissibleLetter₃, n.symm, and_assoc] using h
include hi ha in
theorem progression_rise : Prg δ B i a' (i + 1) a' := ⟨fun _ _ n => admissible_single_move n (by omega), 1, (Equiv.ofBijective _ (successorIndex_bijective hi ha ha)).symm, Equiv.injective _, fun b m β α => by
  obtain ⟨p, rfl⟩ := (successorIndex_bijective hi ha ha).2 β
  rw [fl, fill_zero, add_zero, fill_successorIndex, vecMul_one, Equiv.ofBijective_symm_apply_apply, Pi.single_apply]
  simp only [eq_comm]⟩
include hi in
theorem progression_fall (ha : a + 1 < 2 * δ + 1) (u : IsUnit B) (b₀ : Fin (g + g)) : Prg δ B (i + 1) (a + 1) i a := ⟨fun _ _ n => admissible_single_move n (by omega),
  single b₀ b₀ 1 * B⁻¹, fun β => (xs hi ha (β, b₀), b₀), fun _ _ e => congrArg Prod.fst (successorIndex_injective hi ha (congrArg Prod.fst e)), fun b m β α => by
    rw [← fall_single_vecMul_inv_apply hi ha (by omega) u _ (β, b₀), ← vecMul_vecMul]
    congr 2
    funext b'
    by_cases e : b = b₀
    exacts [by simp [e, single_vecMul, single_apply, Pi.single_apply, eq_comm], by simp [e, Ne.symm e, single_vecMul, single_apply]]⟩

end TranscendenceDegreeOne.E.Ca
