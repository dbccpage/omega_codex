import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.CapelliIdentity

open Equiv

namespace GeneralLinearForms.Proofs₂.CapelliNormalOrdering
open GeneralLinearForms.ArchimedeanModels
variable {R : Type} [Ring R] {n : ℕ}

theorem nrm_congr (d X X' : Fin n → Fin n → R) : ∀ (l : List (Fin n)) (D : R), (∀ b ∈ l, X b = X' b) →
    nrm d X l D = nrm d X' l D
  | [], D, _ => rfl
  | b :: l, D, h => by
    simp only [nrm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [h b (by simp), nrm_congr d X X' l _ fun b' hb' => h b' (by simp [hb'])]

theorem sum_list (a : Fin n → R) (g : Fin n → Fin n → R) : ∀ l : List (Fin n),
    ∑ k, a k * (l.map (g k)).sum = (l.map fun b' => ∑ k, a k * g k b').sum
  | [] => by simp
  | b :: l => by
    simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib, sum_list a g l]

theorem main : NormalOrderedProductCommutation := by
  intro R _ n d X y s c hd hy hc l
  induction l with
  | nil => intro D _; simp [nrm]
  | cons b l ih =>
    intro D hn
    have hb : b ∉ l := (List.nodup_cons.1 hn).1
    have hl : l.Nodup := (List.nodup_cons.1 hn).2
    have e1 : ∀ k k' (N : R), y k * (d k c * (X b k' * N)) =
        X b k' * (y k * (d k c * N)) + (if k = k' ∧ s b = c then y k * N else 0) := by
      intro k k' N
      have h := hc k c b k'
      have h2 : d k c * X b k' = X b k' * d k c + (if k = k' ∧ s b = c then 1 else 0) := by
        rw [← h]; abel
      rw [← mul_assoc (d k c), h2, add_mul, mul_add, mul_assoc (X b k'), ← mul_assoc (y k), hy,
        mul_assoc]
      split_ifs <;> simp
    have L : ∑ k, y k * (d k c * nrm d X (b :: l) D) =
        ∑ k', X b k' * ∑ k, y k * (d k c * nrm d X l (d k' b * D)) +
          (if s b = c then ∑ k, y k * nrm d X l (d k b * D) else 0) := by
      simp only [nrm, Finset.mul_sum, e1, Finset.sum_add_distrib]
      congr 1
      · exact Finset.sum_comm
      · by_cases h : s b = c <;> simp [h]
    have R1 : ∑ k, y k * nrm d X (b :: l) (d k c * D) =
        ∑ k', X b k' * ∑ k, y k * nrm d X l (d k c * (d k' b * D)) := by
      simp only [nrm, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun k _ => ?_
      rw [← mul_assoc (y k), hy, mul_assoc, ← mul_assoc (d k' b), hd, mul_assoc]
    have R2 : nrm d (Function.update X b y) (b :: l) D = ∑ k, y k * nrm d X l (d k b * D) := by
      simp only [nrm, Function.update_self]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [nrm_congr d (Function.update X b y) X l _ fun b' hb' =>
        Function.update_of_ne (fun e : b' = b => hb (e ▸ hb')) _ _]
    have R3 : (l.map fun b' => if s b' = c then nrm d (Function.update X b' y) (b :: l) D else 0).sum =
        ∑ k', X b k' * (l.map fun b' => if s b' = c then
          nrm d (Function.update X b' y) l (d k' b * D) else 0).sum := by
      rw [sum_list]
      congr 1
      refine List.map_congr_left fun b' hb' => ?_
      have hne : b ≠ b' := fun e => hb (e ▸ hb')
      split_ifs
      · simp only [nrm, Function.update_of_ne hne]
      · simp
    rw [L, R1, List.map_cons, List.sum_cons, R2, R3]
    simp only [ih _ hl, mul_add, Finset.sum_add_distrib]
    abel

end GeneralLinearForms.Proofs₂.CapelliNormalOrdering
