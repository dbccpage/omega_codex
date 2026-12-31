import Gln.GaussianModel.FiniteCovers.GenericPrime.Marks.WordsUpToCarry
import Gln.GaussianModel.FiniteCovers.GenericPrime.Probability.MeanOfCopies

noncomputable section
namespace FiniteCoverTheory.Generic.Marks
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives Entropy Cost Real
variable {L : Lin} [World L] {C : Constants L} {G : Gauss C} {Ω A : Type} [Fintype Ω] [Fintype A] [Nonempty Ω] {N : ℕ} [NeZero N] {b : ℝ}

theorem d2_remove (M : Model G (Ω × A)) {x : Ω × A → ℝ} {y : Ω → ℝ} {f : A → ℝ} (sum : ent (fun s => word N (x s - y s.1 - f s.2)) ≤ b)
    (full : logb 2 N ≤ ent (fun s => word N (f s)) + b) :
    d2 (M.flag (fun s => word N (x s)) + (M.restrict .fst).total 1 + (M.restrict .fst).total (-1)) ((M.restrict .snd).flag fun s => word N (f s)) ≤
      7 * √(b + carryEntropy 0 2) := by
  have p := NeZero.pos N
  have b0 := (ent_nonneg _).trans sum
  have s0 := carryEntropy_nonneg 0 zero_le_two
  have i := info_fst_snd (fun s : Ω => s) fun s => word N (f s)
  have m : Modular (fun s => word N (x s)) (fun s => s.1) (fun _ => ()) (fun s => (s.1, word N (f s.2))) (b + carryEntropy 0 2) := by
    refine ⟨(given_le_ent ..).trans (by simp; positivity), (given_le_ent ..).trans (by simp; positivity), ?_, ?_, ?_⟩
    · refine ((near_word 0 ((Near.refl _).and (near_ent _ sum)) N (fun s => f s.2) zero_le_two fun s s' e => ?_).given_le
        fun _ _ h => Prod.ext (congrArg Prod.snd h.1.1) h.2).trans (by simp)
      rw [Prod.mk.injEq] at e
      exact ((close_of_word p e.1.1).add (close_of_word p e.2).neg).congr (by rw [e.1.2]; ring) (le_of_eq (by ring))
    · refine ((near_word 0 ((Near.refl _).and (near_ent _ sum)) N x zero_le_two fun s s' e => ?_).given_le
        fun _ _ h => Prod.ext h.2 (congrArg Prod.fst h.1.1)).trans (by simp)
      rw [Prod.mk.injEq] at e
      exact ((close_of_word p e.1.2).add (close_of_word p e.2)).congr (by rw [e.1.1]; ring) (le_of_eq (by ring))
    · have := ent_le_card fun s => word N (x s)
      rw [info_eq, uniform_snd.ent_eq fun s => word N (f s)] at i
      rw [Nat.card_zmod] at this
      rw [ent_const]; linarith
  have e : (M.restrict .fst).total 1 = M.flag fun s => s.1 := ((M.restrict .fst).flag_of_injective Function.injective_id).symm
  have := M.d2_flag_add_flag m
  rw [M.flag_const, zero_add, ← M.flag_add_of_info i, ← e] at this
  refine le_of_eq_of_le ?_ ((d2_add_le (z := (M.restrict .fst).total (-1)) ..).trans this)
  obtain ⟨τ, U, -, -, -, l, r⟩ := M.exists_apart
  congr 1; refine MulAction.injective τ ?_
  simp only [aut_add]
  rw [add_comm (τ • (M.restrict .fst).total 1)]
  exact ((factors_on Set.disjoint_sdiff_right).symm.add_cancel (r.flag fun s => word N (f s)) (l.total _) (l.total _)
    (by rw [← aut_add, ← Model.total_add]; simp)).symm

end FiniteCoverTheory.Generic.Marks
