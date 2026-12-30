import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.TwoFlags
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagLocus.Basic
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagLocus.Blocks
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagLocus.TurnedFlag
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.SmoothAdjoinEquations
open ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinSoluble ArtinSoluble.CA IsLocalRing Matrix
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {S : D.K.Lev} {k b : ℕ} {e : ℕ}

def shift1 (R : Type) [CommRing R] (k : ℕ) : Mat (k + k + 1) R := .of fun a c => if a.1 = k + 1 + c.1 then 1 else 0

theorem shift1_blocks (R : Type) [CommRing R] :
    bl (shift1 R k) lo lo = 0 ∧ bl (shift1 R k) lo hi = 0 ∧ bl (shift1 R k) hi lo = 1 ∧ bl (shift1 R k) hi hi = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> simp [shift1, lo_val, hi_val, Matrix.one_apply, Fin.ext_iff] <;> omega

theorem conj_blocks {R : Type} [CommRing R] (ε : R) (M : Mat (k + k + 1) R) :
    let M' := (1 - ε • shift1 R k) * M * (1 + ε • shift1 R k)
    bl M' lo lo = bl M lo lo + ε • bl M lo hi ∧ bl M' hi lo = qm ε M ∧ bl M' hi hi = bl M hi hi - ε • bl M lo hi := by
  obtain ⟨a, b, c, d⟩ := shift1_blocks (k := k) R
  have ne (i j : Fin (k + 1)) : lo i ≠ hi j := fun e => by have := congrArg Fin.val e; rw [lo_val, hi_val] at this; omega
  have o₁ : bl (1 : Mat (k + k + 1) R) lo lo = 1 := Matrix.submatrix_one _ (Summands₂.sh_inj (by omega))
  have o₂ : bl (1 : Mat (k + k + 1) R) hi hi = 1 := Matrix.submatrix_one _ (Summands₂.sh_inj (by omega))
  have o₃ : bl (1 : Mat (k + k + 1) R) lo hi = 0 := Matrix.ext fun i j => Matrix.one_apply_ne (ne i j)
  have o₄ : bl (1 : Mat (k + k + 1) R) hi lo = 0 := Matrix.ext fun i j => Matrix.one_apply_ne (ne j i).symm
  simp only [bl] at a b c d o₁ o₂ o₃ o₄ ⊢
  refine ⟨?_, ?_, ?_⟩ <;> (try unfold qm) <;> (try simp only [Matrix.submatrix_sub, Matrix.submatrix_add, Matrix.submatrix_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply]) <;>
    rw [show ∀ (X Y : Mat (k + k + 1) R) (u w : Fin (k + 1) → Fin (k + k + 1 + 1)), (X * Y).submatrix u w
      = X.submatrix u lo * Y.submatrix lo w + X.submatrix u hi * Y.submatrix hi w from block_mul_eq_add] <;>
    simp only [show ∀ (X Y : Mat (k + k + 1) R) (u w : Fin (k + 1) → Fin (k + k + 1 + 1)), (X * Y).submatrix u w
      = X.submatrix u lo * Y.submatrix lo w + X.submatrix u hi * Y.submatrix hi w from block_mul_eq_add,
      Matrix.submatrix_sub, Matrix.submatrix_add, Matrix.submatrix_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, a, b, c, d, o₁, o₂, o₃, o₄,
      smul_zero, zero_mul, mul_zero, add_zero, zero_add, sub_zero, zero_sub, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.neg_mul, bl, smul_add, smul_sub, smul_neg, smul_smul] <;>
    abel

theorem tail_one {n : ℕ} {R : Type} [CommRing R] {M : Mat n R} {B N : ℕ}
    (z : ∀ i l : Fin (n + 1), l.1 < i.1 → ¬ (B ≤ l.1 ∧ i.1 ≤ B + N) → M i l = 0)
    (d : ∀ i : Fin (n + 1), ¬ (B ≤ i.1 ∧ i.1 ≤ B + N) → M i i = 1) (dt : M.det = 1)
    {j : ℕ} (hj : j < B ∨ B + N ≤ j) : Summands₂.tl (j + 1) M = 1 := by
  rcases hj with hj | hj
  · have h := Matrix.twoBlockTriangular_det M (fun i : Fin (n + 1) => i.1 ≤ j) fun i a l c => z i l (by omega) (by omega)
    rw [dt] at h
    have one : (M.toSquareBlockProp fun i : Fin (n + 1) => i.1 ≤ j).det = 1 := by
      rw [Matrix.det_of_upperTriangular fun i l o => z i.1 l.1 o (by have := i.2; have := l.2; omega)]
      exact Finset.prod_eq_one fun i _ => d i.1 (by have := i.2; omega)
    rw [one, one_mul] at h
    rw [h]
    let E : {i : Fin (n + 1) // ¬ i.1 ≤ j} ≃ {i : Fin (n + 1) // j + 1 ≤ i.1} := Equiv.subtypeEquivRight fun i => by omega
    exact (Matrix.det_submatrix_equiv_self E _).symm
  · rw [Summands₂.tl, Matrix.det_of_upperTriangular fun i l o => z i.1 l.1 o (by have := i.2; have := l.2; omega)]
    exact Finset.prod_eq_one fun i _ => d i.1 (by have := i.2; omega)

def PartialProductBelow {n : ℕ} {R : Type} [CommRing R] (t : Fin n → R) (i : Fin (n + 1)) : R := ∏ j : Fin n, if j.1 < i.1 then t j else 1

theorem wt_mul_partialProductBelow {n : ℕ} {R : Type} [CommRing R] (t : Fin n → R) (i l : Fin (n + 1)) : wt t i l * PartialProductBelow t l = PartialProductBelow t i * wt t l i := by
  simp only [wt, PartialProductBelow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs <;> first | ring1 | omega

theorem tl_toMat_transpose_eq {n : ℕ} {R : Type} [CommRing R] (t : Fin n → R) (y : Mat n R) (m : ℕ)
    (hc : ∀ x, (∏ i : {i : Fin (n + 1) // m ≤ i.1}, PartialProductBelow t i) * x = 0 → x = 0) :
    Summands₂.tl m (toMat t yᵀ) = Summands₂.tl m (toMat t y) := by
  let d := Matrix.diagonal fun i : {i : Fin (n + 1) // m ≤ i.1} => PartialProductBelow t i.1
  have h : (toMat t yᵀ).submatrix (Subtype.val : {i : Fin (n + 1) // m ≤ i.1} → _) Subtype.val * d
      = d * ((toMat t y).submatrix (Subtype.val : {i : Fin (n + 1) // m ≤ i.1} → _) Subtype.val)ᵀ := by
    ext i l
    simp only [d, Matrix.mul_diagonal, Matrix.diagonal_mul, submatrix_apply, toMat_apply, transpose_apply]
    linear_combination y l.1 i.1 * wt_mul_partialProductBelow t i.1 l.1
  replace h := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose] at h
  refine sub_eq_zero.1 (hc _ ?_)
  simp only [Summands₂.tl]
  linear_combination h

theorem turn_w : turn O D (k + k + 1) e (uS O D.K (k + k + 1)).w = (uS O D.K (k + k + 1)).w :=
  congrArg (·.w) (map_turn (O := O) (D := D) (n := k + k + 1) e)
theorem turn_t (j) : turn O D (k + k + 1) e ((uS O D.K (k + k + 1)).t j) = (uS O D.K (k + k + 1)).t j :=
  congrArg (fun P : Sol D.K _ _ => P.t j) (map_turn (O := O) (D := D) (n := k + k + 1) e)
theorem turn_δ (v g i) : turn O D (k + k + 1) e ((uS O D.K (k + k + 1)).δ v g i)
    = (uS O D.K (k + k + 1)).δ v g (if v ∈ DistinguishedWildPrimes D then sh ((k + k + 1) / 2 + 1) i else i) :=
  congrArg (fun P : Sol D.K _ _ => P.δ v g i) (map_turn (O := O) (D := D) (n := k + k + 1) e)
theorem turn_c (v g) : ((uS O D.K (k + k + 1)).c v g).map (turn O D (k + k + 1) e) = unipotentConj (uS O D.K (k + k + 1)).t
    (turnMat D ((p : U' O D k) ^ (e + 1)) (uS O D.K (k + k + 1)).t v) ((uS O D.K (k + k + 1)).c v g) :=
  congrArg (fun P : Sol D.K _ _ => P.c v g) (map_turn (O := O) (D := D) (n := k + k + 1) e)
theorem turn_t' : (turn O D (k + k + 1) e) ∘ (uS O D.K (k + k + 1)).t = (uS O D.K (k + k + 1)).t := funext turn_t

theorem isUni_turnMat {v : WildPrime D.K} (ζ : U' O D k) (t : Fin (k + k + 1) → U' O D k) :
    IsUni (!up v.1) (turnMat D ζ t v) := by
  refine ⟨fun i l o => ?_, fun i => ?_⟩
  · cases u : up v.1 <;> simp only [u, Out, Bool.not_true, Bool.not_false, Bool.false_eq_true, if_false, if_true] at o <;>
      by_cases hv : v ∈ DistinguishedWildPrimes D <;> simp [turnMat, hv, u, Matrix.one_apply, Fin.ext_iff] <;> (try intros) <;>
        (try split_ifs) <;> first | omega | simp
  · cases u : up v.1 <;> by_cases hv : v ∈ DistinguishedWildPrimes D <;> simp [turnMat, hv, u] <;> intros <;> omega

theorem toMat_frame {v : WildPrime D.K} (hv : v ∈ DistinguishedWildPrimes D) :
    toMat (uS O D.K (k + k + 1)).t (fl (up v.1) (turnMat D ((p : U' O D k) ^ (e + 1)) (uS O D.K (k + k + 1)).t v))
      = 1 + cc O D k e • shift1 (U' O D k) k := by
  set t := (uS O D.K (k + k + 1)).t
  have key : toMat t (1 + Matrix.of fun i l : Fin (k + k + 1 + 1) =>
      if i.1 = (k + k + 1) / 2 + 1 + l.1 then (p : U' O D k) ^ (e + 1) * ∏ j : Fin (k + k + 1) with ¬ (l.1 ≤ j.1 ∧ j.1 < i.1), t j else 0)
      = 1 + cc O D k e • shift1 (U' O D k) k := by
    ext i l
    simp only [toMat_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, shift1, smul_eq_mul, mul_add, mul_ite, mul_one, mul_zero]
    rw [show (k + k + 1) / 2 = k by omega]
    refine congrArg₂ _ ?_ ?_
    · rcases eq_or_ne i l with rfl | ne <;> simp [*]
    · split_ifs
      · rw [cc, wt, Finset.prod_filter, mul_left_comm, ← Finset.prod_mul_distrib]
        exact congrArg _ (Finset.prod_congr rfl fun j _ => by split_ifs <;> simp [t])
      · rfl
  rw [← key]
  cases u : up v.1 <;> simp [fl, turnMat, hv, u]

theorem map_turn_eq_shift_conj {v : WildPrime D.K} (hv : v ∈ DistinguishedWildPrimes D) (g : Dec v.1) :
    (MM O D k v g).map (turn O D (k + k + 1) e)
      = (1 - ep O D k e v • shift1 (U' O D k) k) * MM O D k v g * (1 + ep O D k e v • shift1 (U' O D k) k) := by
  set t := (uS O D.K (k + k + 1)).t
  set Q := turnMat D ((p : U' O D k) ^ (e + 1)) t v
  obtain ⟨-, i₁, i₂⟩ := (isUni_turnMat ((p : U' O D k) ^ (e + 1)) t).uinv t (k := Q)
  have S0 : shift1 (U' O D k) k * shift1 (U' O D k) k = 0 := by
    ext i l; simp only [Matrix.mul_apply, shift1, Matrix.of_apply, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun m _ => by have := i.2; split_ifs <;> simp <;> omega
  set C := cc O D k e • shift1 (U' O D k) k
  have C0 : C * C = 0 := by simp [C, S0]
  have one : toMat t (fl (up v.1) (1 : Mat (k + k + 1) (U' O D k))) = 1 := by cases up v.1 <;> simp [fl]
  have hK : toMat t (fl (up v.1) Q) = 1 + C := toMat_frame hv
  have a := congrArg (fun y : El _ _ => toMat t (fl (up v.1) y.y)) i₁
  have c := congrArg (fun y : El _ _ => toMat t (fl (up v.1) y.y)) i₂
  simp only [groupMul_y_eq_algebraMul, El.one_y, toMat_fl_omul_eq_ite, one, hK] at a c
  have inv : toMat t (fl (up v.1) (uinv t Q)) = 1 - C := by
    have m : (1 + C) * (1 - C) = 1 := by rw [add_mul, mul_sub, mul_sub, C0]; simp
    cases u : up v.1 <;> simp only [u, Bool.false_eq_true, if_false, if_true] at a c ⊢
    · exact left_inv_eq_right_inv c m
    · exact left_inv_eq_right_inv a m
  refine (Eq.trans (map_toMat t (turn O D (k + k + 1) e).toRingHom _) (congrArg (toMat _) (map_fl (turn O D (k + k + 1) e).toRingHom _ _))).trans ?_
  rw [show ⇑(turn O D (k + k + 1) e).toRingHom = ⇑(turn O D (k + k + 1) e) from rfl, show (turn O D (k + k + 1) e) ∘ t = t from turn_t']
  rw [show ((uS O D.K (k + k + 1)).c v g).y.map (turn O D (k + k + 1) e) = _ from congrArg El.y (turn_c v g)]
  simp only [unipotentConj, groupMul_y_eq_algebraMul, show (uS O D.K (k + k + 1)).t = t from rfl, show turnMat D ((p : U' O D k) ^ (e + 1)) t v = Q from rfl, toMat_fl_omul_eq_ite, inv, hK, ep]
  cases u : up v.1 <;> simp [u, C, sub_eq_add_neg, mul_assoc]
  all_goals (rw [MM, u])

variable {J G : Ideal (U' O D k)}

theorem flip_le (hb : b + 2 * D.b ≤ k) (gb : blockTriangularIdeal O D (k + k + 1) b S ≤ G) (gq : eqs O D k e ⊆ G) (ne : G ≠ ⊤)
    (cancel : ∀ u ∉ J, ∀ x, u * x ∈ G → x ∈ G) (q : J.IsPrime) (hc : cc O D k e ∉ J) (ht : ∀ j, (uS O D.K (k + k + 1)).t j ∉ J) :
    (blockTriangularIdeal O D (k + k + 1) (k + 1 + b) S).map (turn O D _ e) ≤ G ∧
      ∀ a, turn O D _ e (blockMap O D _ (k + 1 + b) a) - blockMap O D _ b a ∈ G := by
  set T := turn O D (k + k + 1) e
  set P := uS O D.K (k + k + 1)
  set π := Ideal.Quotient.mk G
  have e2 : (k + k + 1) / 2 = k := by omega
  have gs : sols O (k + k + 1) S ≤ G := le_sup_left.trans gb
  have gB {r} (a : BlockTri D b P.toLoc r) : π r = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (gb (Ideal.mem_sup_right (Ideal.subset_span a)))
  have cz {u x} (hu : u ∉ J) (a : π u * π x = 0) : π x = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (cancel u hu x (Ideal.Quotient.eq_zero_iff_mem.1 (by rwa [map_mul])))
  have norm_le_pow_of_mem_sumsOfProducts (a c) : wt P.t a c ∉ J := fun m => (Ideal.IsPrime.prod_mem_iff.1 m).elim fun j a => by
    have := a.2; split_ifs at this
    exacts [ht j this, q.one_notMem this]
  have hep (v) : ep O D k e v ∉ J := by unfold ep; split_ifs; exacts [hc, by rwa [neg_mem_iff]]
  have none' {v B} {i : ℕ} (a : ¬ (B ≤ i ∧ i ≤ B + 2 * D.b)) : (RankInduction₂.blk D B).wt v i = none := wt_none.2 fun x => a ⟨x.2.1, by omega⟩
  have low {v : WildPrime D.K} (g : Dec v.1) {a c : Fin (k + k + 1 + 1)} (o : c.1 < a.1) (n : ¬ (b ≤ c.1 ∧ a.1 ≤ b + 2 * D.b)) :
      π (MM O D k v g a c) = 0 := by
    have h : π (fl (up v.1) (P.c v g).y a c) = 0 := by
      cases u : up v.1 <;> simp only [fl, u, Bool.false_eq_true, if_false, if_true, transpose_apply]
      · refine gB (.tri v g c a (by simp [u, Out]; omega) ?_)
        by_cases w : b ≤ c.1
        exacts [.inr (none' (by omega)), .inl (none' (by omega))]
      · refine gB (.tri v g a c (by simp [u, Out]; omega) ?_)
        by_cases w : b ≤ c.1
        exacts [.inl (none' (by omega)), .inr (none' (by omega))]
    rw [MM, toMat_apply, map_mul, h, mul_zero]
  have dia {v : WildPrime D.K} (g : Dec v.1) (a : Fin (k + k + 1 + 1)) (n : ¬ (b ≤ a.1 ∧ a.1 ≤ b + 2 * D.b)) :
      π (MM O D k v g a a) = π (P.δ v g a) := by
    rw [MM, toMat_apply, wt_self, one_mul, ← sub_eq_zero, ← map_sub]
    cases u : up v.1 <;> exact gB (.chr v g a (none' n))
  have blocks {v : WildPrime D.K} (hv : v ∈ DistinguishedWildPrimes D) (g : Dec v.1) (i l : Fin (k + 1)) :
      π (T (MM O D k v g (hi i) (lo l))) = 0 ∧ π (T (MM O D k v g (lo i) (lo l))) = π (MM O D k v g (hi i) (hi l)) ∧
      π (T (MM O D k v g (hi i) (hi l))) = π (MM O D k v g (lo i) (lo l)) := by
    have t' := map_turn_eq_shift_conj (O := O) (k := k) (e := e) hv g
    obtain ⟨a, c, d⟩ := conj_blocks (ep O D k e v) (MM O D k v g)
    rw [← t'] at a c d
    have a := congrFun₂ a i l; have c := congrFun₂ c i l; have d := congrFun₂ d i l
    simp only [submatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at a c d
    have q0 : π (qm (ep O D k e v) (MM O D k v g) i l) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (gq ⟨v, hv, g, i, l, rfl⟩)
    have z : π (MM O D k v g (hi i) (lo l)) = 0 := low g (by rw [lo_val, hi_val]; omega) (by rw [hi_val]; omega)
    have diff : π (MM O D k v g (hi i) (hi l) - MM O D k v g (lo i) (lo l) - ep O D k e v * MM O D k v g (lo i) (hi l)) = 0 := by
      refine cz (hep v) ?_
      simp only [qm, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, submatrix_apply, smul_eq_mul, map_sub, map_add, map_mul, z] at q0 ⊢
      linear_combination q0
    refine ⟨by rw [c]; exact q0, ?_, ?_⟩
    · rw [a]; simp only [map_sub, map_add, map_mul] at diff ⊢; linear_combination -diff
    · rw [d]; simp only [map_sub, map_add, map_mul] at diff ⊢; linear_combination diff
  have shv {i : Fin (k + k + 1 + 1)} (l : Fin (k + 1)) :
      (i = lo l → sh ((k + k + 1) / 2 + 1) i = hi l) ∧ (i = hi l → sh ((k + k + 1) / 2 + 1) i = lo l) := by
    constructor <;> intro a <;> subst a <;> refine Fin.ext ?_
    · show ((k + k + 1) / 2 + 1 + (lo l).1) % (k + k + 1 + 1) = (hi l).1
      rw [lo_val, hi_val, e2]; exact Nat.mod_eq_of_lt (by omega)
    · show ((k + k + 1) / 2 + 1 + (hi l).1) % (k + k + 1 + 1) = (lo l).1
      rw [lo_val, hi_val, e2]
      rw [show k + 1 + (k + 1 + l.1) = l.1 + (k + k + 1 + 1) by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
  have low' {v : WildPrime D.K} (hv : v ∈ DistinguishedWildPrimes D) (g : Dec v.1) {a c : Fin (k + k + 1 + 1)} (o : c.1 < a.1)
      (n : ¬ (k + 1 + b ≤ c.1 ∧ a.1 ≤ k + 1 + b + 2 * D.b)) : π (T (MM O D k v g a c)) = 0 := by
    rcases lo_or_hi a with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases lo_or_hi c with ⟨l, rfl⟩ | ⟨l, rfl⟩
    · rw [(blocks hv g i l).2.1]
      simp only [lo_val, hi_val] at o n ⊢
      exact low g (by simp only [hi_val]; omega) (by simp only [hi_val]; omega)
    · simp only [lo_val, hi_val] at o; omega
    · exact (blocks hv g i l).1
    · rw [(blocks hv g i l).2.2]
      simp only [lo_val, hi_val] at o n ⊢
      exact low g (by simp only [lo_val]; omega) (by simp only [lo_val]; omega)
  have dia' {v : WildPrime D.K} (hv : v ∈ DistinguishedWildPrimes D) (g : Dec v.1) (a : Fin (k + k + 1 + 1))
      (n : ¬ (k + 1 + b ≤ a.1 ∧ a.1 ≤ k + 1 + b + 2 * D.b)) : π (T (MM O D k v g a a)) = π (T (P.δ v g a)) := by
    rw [turn_δ, if_pos hv]
    rcases lo_or_hi a with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [(blocks hv g i i).2.1, (shv i).1 rfl]; exact dia g _ (by rw [hi_val]; omega)
    · rw [(blocks hv g i i).2.2, (shv i).2 rfl]; exact dia g _ (by rw [hi_val] at n; rw [lo_val]; omega)
  have flT {v : WildPrime D.K} (g : Dec v.1) (a c : Fin (k + k + 1 + 1)) :
      T (MM O D k v g a c) = wt P.t a c * T (fl (up v.1) (P.c v g).y a c) := by
    rw [MM, toMat_apply, map_mul, show T (wt P.t a c) = wt (T ∘ P.t) a c from map_wt P.t T.toRingHom a c, turn_t']
  have out {v : WildPrime D.K} (hv : v ∉ DistinguishedWildPrimes D) (g : Dec v.1) : (P.c v g).map T = P.c v g := by
    rw [turn_c, show turnMat D ((p : U' O D k) ^ (e + 1)) P.t v = 1 by simp [turnMat, hv], one_unipotentConj]
  have := isNoetherianRing_of_surjective _ _ _ (Ideal.Quotient.factor_surjective gs)
  have := Ser.isCompleteNoetherianLocal_series_quotient ne
  have := Summands₂.mk_local ne
  have hs : IsSol S (P.map (Ideal.Quotient.mkₐ O G)) := (sols_le_ker _).1 fun x a => Ideal.Quotient.eq_zero_iff_mem.2 (gs a)
  have : IsLocalHom ((Ideal.Quotient.mkₐ O G).comp T) := Rep.local_comp _ _
  have hs' : IsSol S (P.map ((Ideal.Quotient.mkₐ O G).comp T)) := (sols_le_ker _).1 fun x a =>
    Ideal.Quotient.eq_zero_iff_mem.2 (gs ((comap_turn_sols (O := O) (D := D) (S := S) e).ge a))
  refine ⟨Ideal.map_le_iff_le_comap.2 (sup_le ((comap_turn_sols e).ge.trans (Ideal.comap_mono gs)) (Ideal.span_le.2 ?_)), ?_⟩
  · intro r a
    refine Ideal.mem_comap.2 (Ideal.Quotient.eq_zero_iff_mem.1 ?_)
    change π (T r) = 0
    cases a with
    | tri v g i l o w =>
      by_cases hv : v ∈ DistinguishedWildPrimes D
      · have n : ¬ (k + 1 + b ≤ i.1 ∧ i.1 ≤ k + 1 + b + 2 * D.b ∧ k + 1 + b ≤ l.1 ∧ l.1 ≤ k + 1 + b + 2 * D.b) := fun x =>
          w.elim (fun a => wt_none.1 a ⟨hv, x.1, by omega⟩) fun a => wt_none.1 a ⟨hv, x.2.2.1, by omega⟩
        cases u : up v.1 <;> simp only [u, Out, Bool.false_eq_true, if_false, if_true] at o
        · have := low' hv g (a := l) (c := i) o (by omega)
          rw [flT, map_mul] at this
          simpa [fl, u] using cz (norm_le_pow_of_mem_sumsOfProducts _ _) this
        · have := low' hv g (a := i) (c := l) o (by omega)
          rw [flT, map_mul] at this
          simpa [fl, u] using cz (norm_le_pow_of_mem_sumsOfProducts _ _) this
      · rw [show T ((P.c v g).y i l) = _ from congrArg (fun E : El _ _ => E.y i l) (out hv g)]
        exact gB (.tri v g i l o (.inl (wt_none.2 fun x => hv x.1)))
    | chr v g i w =>
      rw [map_sub, map_sub, sub_eq_zero]
      by_cases hv : v ∈ DistinguishedWildPrimes D
      · refine .trans ?_ (dia' hv g i fun x => wt_none.1 w ⟨hv, x.1, by omega⟩)
        rw [flT, wt_self, one_mul]; cases u : up v.1 <;> rfl
      · rw [turn_δ, if_neg hv, show T ((P.c v g).y i i) = _ from congrArg (fun E : El _ _ => E.y i i) (out hv g), ← sub_eq_zero, ← map_sub]
        exact gB (.chr v g i (wt_none.2 fun x => hv x.1))
    | tors v g j ha w =>
      by_cases hv : v ∈ DistinguishedWildPrimes D
      · refine cz (ht j) ?_
        let φ := (Ideal.Quotient.mkₐ O G).comp T
        obtain ⟨dt, a1⟩ := hs'.tors v g ha
        have hD (m : ℕ) (x : U' O D k ⧸ G) (a : (∏ i : {i : Fin (k + k + 1 + 1) // m ≤ i.1}, PartialProductBelow (φ ∘ P.t) i) * x = 0) : x = 0 := by
          obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
          have e' : (∏ i : {i : Fin (k + k + 1 + 1) // m ≤ i.1}, PartialProductBelow (φ ∘ P.t) i) = π (∏ i : {i : Fin (k + k + 1 + 1) // m ≤ i.1}, PartialProductBelow P.t i) := by
            simp only [PartialProductBelow, map_prod, apply_ite π, map_one]
            refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
            simp only [Function.comp_apply, φ]
            split_ifs
            exacts [congrArg π (turn_t j), rfl]
          refine cz (u := ∏ i : {i : Fin (k + k + 1 + 1) // m ≤ i.1}, PartialProductBelow P.t i) (fun a => ?_) (e' ▸ a)
          obtain ⟨i, -, a⟩ := Ideal.IsPrime.prod_mem_iff.1 a
          obtain ⟨j, -, a⟩ := Ideal.IsPrime.prod_mem_iff.1 a
          split_ifs at a
          exacts [ht j a, q.one_notMem a]
        set y' := (P.c v g).y.map φ
        have M' : toMat (φ ∘ P.t) (fl (up v.1) y') = (MM O D k v g).map φ := by
          rw [MM]; exact ((map_toMat P.t φ.toRingHom _).trans (congrArg _ (map_fl φ.toRingHom _ _))).symm
        have δ1 (i) : φ (P.δ v g i) = 1 := (hs'.chr v i).tors g ha
        have one := tail_one (M := (MM O D k v g).map φ) (B := k + 1 + b) (N := 2 * D.b) (j := j.1) (fun a c o n => low' hv g o n)
          (fun a n => (dia' hv g a n).trans (δ1 a)) ?_ ?_
        · have tq : Summands₂.tl (j.1 + 1) (toMat (φ ∘ P.t) y') = 1 := by
            refine Eq.trans ?_ one
            rw [← M']
            cases u : up v.1
            · exact (tl_toMat_transpose_eq _ y' _ (hD _)).symm
            · rfl
          have := a1 j
          change minor (φ ∘ P.t) j y' - φ (P.t j) * φ ((P.c v g).e j) = 1 at this
          rw [Summands₂.minor_eq, tq, sub_eq_self] at this
          change φ (P.t j) * φ ((P.c v g).e j) = 0 at this
          rwa [show φ (P.t j) = π (P.t j) from congrArg π (turn_t j)] at this
        · rw [← M']
          cases u : up v.1
          · rw [← Summands₂.trailingMinor_zero, show fl false y' = y'ᵀ from rfl, tl_toMat_transpose_eq _ y' _ (hD 0), Summands₂.trailingMinor_zero]; exact dt
          · exact dt
        · rcases w with w | w <;> rw [wt_none] at w <;> simp only [hv, true_and] at w <;> omega
      · rw [show T ((P.c v g).e j) = _ from congrArg (fun E : El _ _ => E.e j) (out hv g)]
        exact gB (.tors v g j ha (.inl (wt_none.2 fun x => hv x.1)))
  · refine Ser.sub_mem (T.comp (blockMap O D _ (k + 1 + b))) (blockMap O D _ b) fun i => ?_
    refine Ideal.Quotient.eq_zero_iff_mem.1 ?_
    change π (T (blockMap O D (k + k + 1) (k + 1 + b) (Ser.X O i)) - blockMap O D (k + k + 1) b (Ser.X O i)) = 0
    rw [blockMap_X (O := O) (D := D) (n := k + k + 1) (b := k + 1 + b) (by omega) i, blockMap_X (O := O) (D := D) (n := k + k + 1) (b := b) (by omega) i]
    rw [map_sub, sub_eq_zero]
    have sv (B : ℕ) (h : B + 2 * D.b ≤ k + k + 1) (i : Fin D.N) : (sh B i : Fin (k + k + 1 + 1)).1 = B + i.1 := Summands₂.sh_val h i
    have hiv (i : Fin D.N) : ∃ a : Fin (k + 1), sh (k + 1 + b) i = hi a ∧ sh b i = lo a :=
      ⟨⟨b + i.1, by have : i.1 < 2 * D.b + 1 := i.2; omega⟩, Fin.ext (by rw [sv _ (by omega), hi_val]; simp only [Fin.val_mk]; omega), Fin.ext (by rw [sv _ (by omega), lo_val])⟩
    cases i with
    | w => exact congrArg π turn_w
    | δ v g i =>
      simp only [Blk.co, Loc.block, map_sub, map_one]
      have : i.1 < 2 * D.b + 1 := i.2
      obtain ⟨a, ha, hb'⟩ := hiv i
      rw [turn_δ, if_pos v.2, ha, (shv a).2 rfl, hb']
    | c v g i l =>
      obtain ⟨a, ha, hb₁⟩ := hiv i
      obtain ⟨c, hc', hb₂⟩ := hiv l
      have T1 : T ((1 : Mat (2 * D.b) (U' O D k)) i l) = (1 : Mat (2 * D.b) (U' O D k)) i l := by
        simp [Matrix.one_apply, apply_ite T]
      simp only [Blk.co, Loc.block, Matrix.sub_apply, map_sub, T1]
      congr 1
      have ta (B : ℕ) (hB : B + 2 * D.b ≤ k + k + 1) (y : Mat (k + k + 1) (U' O D k)) (i l : Fin (2 * D.b + 1)) :
          toMat (blockParameter₂ B _ P.t) (y.submatrix (sh B) (sh B)) i l = toMat P.t y (sh B i) (sh B l) := by
        rw [show y.submatrix (sh B) (sh B) = Summands₂.sm B (2 * D.b) y from rfl, Summands₂.toMat_sub hB]; rfl
      cases u : up v.1.1 <;> simp only [Bool.false_eq_true, if_false, if_true, transpose_apply, transpose_submatrix]
      · rw [ta _ (by omega), ta _ (by omega), ha, hc', hb₁, hb₂]
        simpa [MM, fl, u] using (blocks v.2 g c a).2.2
      · rw [ta _ (by omega), ta _ (by omega), ha, hc', hb₁, hb₂]
        simpa [MM, fl, u] using (blocks v.2 g a c).2.2

end ArtinAllFieldsProofs.SmoothAdjoinEquations
