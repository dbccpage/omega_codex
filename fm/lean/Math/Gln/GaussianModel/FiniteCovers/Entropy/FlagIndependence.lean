import Gln.GaussianModel.FiniteCovers.Entropy.Defs
import Gln.GaussianModel.FiniteCovers.Entropy.Shannon

noncomputable section
namespace FiniteCoverTheory.Entropy
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives Function Filter Topology MeasureTheory
open scoped BigOperators

theorem given_id_eq {Ω α : Type*} [Fintype Ω] [Nonempty Ω] (k : Ω → α) : given id k = 𝔼 x, Real.logb 2 (Nat.card {y // k y = k x}) := by
  rw [given_id, ent, ← Fintype.expect_const (ι := Ω) (Real.logb _ _), ← Finset.expect_sub_distrib]
  refine Finset.expect_congr rfl fun x _ => ?_
  have : Nonempty {y // k y = k x} := ⟨x, rfl⟩
  rw [prob_eq_card, Real.logb_div (mod_cast Nat.card_pos.ne') (by simp)]; ring

namespace BlindFlagIndependence
open Classical
variable {Ω Q : Type} (k : Ω → Q) {N : ℕ}

abbrev Spare (N : ℕ) := {σ : Fin N × Q → Ω // ∀ p, k (σ p) = p.2}

def omits (S : Finset (Fin N)) (x : Ω × Spare k N) := (x.1, fun p : Fin N × Q => if p.1 ∈ S ∧ p.2 = k x.1 then x.1 else x.2.1 p)

theorem omits_iff {S : Finset (Fin N)} {x y} : omits k S y = omits k S x ↔ y.1 = x.1 ∧ ∀ p, ¬(p.1 ∈ S ∧ p.2 = k x.1) → y.2.1 p = x.2.1 p := by
  refine Prod.ext_iff.trans (and_congr_right fun (e : y.1 = x.1) => funext_iff.trans (forall_congr' fun p => ?_))
  simp only [omits, e]; split <;> simp only [*, and_self, not_true, not_false_iff, false_implies, true_implies]

theorem given_omits [Fintype Ω] [Nonempty Ω] [Fintype (Spare k N)] [Nonempty (Spare k N)] (S : Finset (Fin N)) :
    given id (omits k S) = S.card * given id k := by
  rw [given_id_eq, given_id_eq, Finset.mul_expect, ← uniform_fst (Ω := Ω) (Ω' := Spare k N)]
  refine Finset.expect_congr rfl fun x _ => ?_
  have e : {y // omits k S y = omits k S x} ≃ (S → {y // k y = k x.1}) :=
    { toFun y i := ⟨y.1.2.1 (i, k x.1), y.1.2.2 _⟩
      invFun f := ⟨(x.1, ⟨fun p => if h : p.1 ∈ S ∧ p.2 = k x.1 then f ⟨p.1, h.1⟩ else x.2.1 p, fun p => by
        dsimp only; split_ifs with h; exacts [(f _).2.trans h.2.symm, x.2.2 p]⟩), (omits_iff k).2 ⟨rfl, fun p n => dite_eq_right n⟩⟩
      left_inv y := by
        obtain ⟨a, b⟩ := (omits_iff k).1 y.2
        refine Subtype.ext (Prod.ext a.symm (Subtype.ext (funext fun p => ?_)))
        dsimp only; split_ifs with h
        exacts [by rw [← h.2], (b p h).symm]
      right_inv f := by simp }
  rw [Nat.card_congr e, Nat.card_fun, Nat.cast_pow, Real.logb_pow, Nat.card_eq_finsetCard]

def exchange (i : Fin N) : Equiv.Perm (Ω × Spare k N) :=
  Involutive.toPerm (fun x => (x.2.1 (i, k x.1), ⟨update x.2.1 (i, k x.1) x.1, (forall_update_iff _ fun p a => k a = p.2).2 ⟨rfl, fun p _ => x.2.2 p⟩⟩))
    fun x => by simp [x.2.2]

theorem exchange_iff (i : Fin N) (x y) : omits k {i} x = omits k {i} y ↔
    k ((exchange k i).symm x).1 = k ((exchange k i).symm y).1 ∧ ((exchange k i).symm x).2 = ((exchange k i).symm y).2 := by
  have o x : omits k {i} x = (x.1, update x.2.1 (i, k x.1) x.1) := Prod.ext rfl (funext fun p => by simp [omits, update_apply, Prod.ext_iff])
  have a x : k ((exchange k i).symm x).1 = k x.1 := x.2.2 _
  have b x : ((exchange k i).symm x).2.1 = update x.2.1 (i, k x.1) x.1 := rfl
  rw [o, o, a, a, Prod.mk.injEq, Subtype.ext_iff, b, b]
  exact and_congr_left fun e => ⟨congrArg k, fun h => by simpa [h] using congrFun e (i, k y.1)⟩

end BlindFlagIndependence

namespace Model
variable {L : Lin} [World L] {C : Constants L} {G : Gauss C} {Ω : Type} [Finite Ω] {α : Type*} (M : Model G Ω) {k : Ω → α}

open BlindFlagIndependence in
theorem pair_neg_nonpos {w : L.SubspaceFlag} (h : ∀ {A : Type} (M' : Model G (Ω × A)), M'.restrict .fst = M → ∀ γ : Equiv.Perm _,
    (∀ a, k (γ a).1 = k a.1) → M'.gate γ • w = w) : pair w (M.neg k) ≤ 0 := by
  classical
  have := Fintype.ofFinite Ω
  have : Nonempty Ω := ⟨M.lens.get 0⟩
  obtain ⟨Q, q, _, onto, e⟩ : ∃ (Q : Type) (q : Ω → Q), Finite Q ∧ Surjective q ∧ ∀ x y, k x = k y ↔ q x = q y :=
    ⟨_, Quotient.mk (.ker k), inferInstance, Quotient.mk_surjective, fun _ _ => (Quotient.eq (r := .ker k)).symm⟩
  rw [M.neg_congr e]
  have key (N : ℕ) : N * pair w (M.neg q) ≤ ‖w‖ * √(N * given id q) := by
    have := Fintype.ofFinite (Spare q N)
    have : Nonempty (Spare q N) := ⟨fun p => surjInv onto p.2, fun _ => surjInv_eq onto _⟩
    obtain ⟨M', r⟩ := M.exists_extend (A := Ω × Spare q N) .fst
    have one i : pair w (M'.neg (omits q {i})) = pair w (M.neg q) := by
      rw [← pair_aut (M'.gate (exchange q i)) w (M.neg q), h M' r _ fun a => (e ..).2 (a.2.2 _), ← r, neg_restrict, gate_smul_neg]
      exact congrArg _ (M'.neg_congr fun x y => by simp [exchange_iff])
    have all (S : Finset (Fin N)) : S.card * pair w (M.neg q) ≤ pair w (M'.neg (omits q S)) := by
      induction S using Finset.induction with
      | empty => simp [M'.neg_of_injective (k := omits q ∅) fun x y h => by simpa [omits, Prod.ext_iff, Subtype.ext_iff] using h]
      | insert i S n ih =>
        have mono {T} (l : T ⊆ insert i S) : given (omits q (insert i S)) (omits q T) ≤ 0 := (given_eq_zero.2 fun x y h =>
          (omits_iff q).2 (((omits_iff q).1 h).imp_right fun h p n => h p (mt (.imp_left (@l _)) n))).le
        have m : Modular (omits q S) (omits q {i}) (omits q (insert i S)) id 0 := by
          refine ⟨mono (by simp), mono (by simp), (given_eq_zero.2 fun x y h => ?_).le, (given_eq_zero.2 fun x y (h : x = y) => by rw [h]).le, ?_⟩
          · simp only [Prod.mk.injEq, omits_iff] at h
            refine Prod.ext h.1.1 (Subtype.ext (funext fun p => ?_))
            by_cases e : p.1 = i
            exacts [h.1.2 p (by simp [e, n]), h.2.2 p (by simp [e])]
          · have a := given_omits q S; have b := given_omits q {i}; have c := given_omits q (insert i S)
            rw [given_id] at a b c
            simp only [Finset.card_insert_of_notMem n, Finset.card_singleton, Nat.cast_add, Nat.cast_one] at b c
            rw [ent_id]; linarith
        have sum := d2_eq_zero.1 (le_antisymm ((M'.d2_neg_add_neg m).trans (by simp)) (Real.sqrt_nonneg _))
        rw [M'.neg_of_injective injective_id, add_zero] at sum
        rw [← sum, Finset.card_insert_of_notMem n, Nat.cast_succ]
        grw [← le_pair_add_right, one]; linarith
    have := (all .univ).trans (le_of_abs_le (abs_pair_le ..))
    simpa only [norm_neg, given_omits, Finset.card_univ, Fintype.card_fin] using this
  by_contra! p
  obtain ⟨N, l⟩ := exists_nat_gt (‖w‖ * √(given id q) / pair w (M.neg q))
  have pos : (0 : ℝ) < N := lt_of_le_of_lt (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) p.le) l
  have := key (N ^ 2)
  rw [Nat.cast_pow, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq pos.le] at this
  nlinarith [mul_lt_mul_of_pos_left ((div_lt_iff₀ p).1 l) pos]

end Model
end FiniteCoverTheory.Entropy
