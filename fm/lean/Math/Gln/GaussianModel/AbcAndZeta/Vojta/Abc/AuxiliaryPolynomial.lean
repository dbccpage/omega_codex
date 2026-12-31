import Gln.GaussianModel.AbcAndZeta.Vojta.AuxiliaryPolynomial.Main
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

noncomputable section

open MvPolynomial WittJet JetCount Real
open ENNReal (ofReal)

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m l A B D M r : ℕ}

namespace Abc

variable (hm : m = 2 ^ l)
include hm

theorem mul_gibbsMean_add_lt (A_eq : p ^ m = A) (B_eq : B = 512 * A) {g : ℕ}
    (hg : g = (l + 3) * B) :
    2 * (gibbsMean p m (log 2 / B) (fun d ↦ (g + 256 * A + 1 - d : ℕ)) + 4 * B / 2 ^ 3) <
      gibbsMean p m (log 2 / B) fun d ↦ (g + 2727 * A - d : ℕ) := by
  have hp := (Fact.out : p.Prime).two_le
  have A_pos : 0 < A := (NeZero.pos _).trans_eq A_eq
  have hB : 0 < B := by omega
  have hβ : 0 < log 2 / B := by positivity
  set β := log 2 / B with β_eq
  obtain ⟨c, hc⟩ : ∃ c, c + 2 * p ^ m = (l + 1) * B := ⟨(l + 1) * B - 2 * p ^ m, by grind⟩
  have exp_eq : exp (β * (c + 2 * p ^ m)) = 2 * m := by
    simpa [← hc, hm, pow_succ'] using exp_mul_eq hB (l + 1)
  have deficit : gibbsMean p m β (fun d ↦ (c - d : ℕ)) ≤ (544 * A : ℕ) :=
    calc _ ≤ ofReal (m / (m + 1) * 2 / (exp 1 * β)) := by
          grw [gibbsMean_deficit_le hp hβ one_pos, exp_eq]
          exact le_of_eq (congrArg _ (by field))
      _ ≤ ofReal (1024 * exp (-1) / log 2 * A) := by
          grw [div_le_one_of_le₀ (lt_add_one _).le (by positivity), exp_neg]
          exact le_of_eq (congrArg _ (by push_cast [β_eq, B_eq]; field))
      _ ≤ _ := ENNReal.ofReal_le_natCast.2 <| by
          grw [exp_neg_one_lt_d9, ← log_two_gt_d9, Nat.cast_mul]
          gcongr
          norm_num
  let upper := gibbsMean p m β fun d ↦ (g + 1538 * A + 2 - d : ℕ)
  have convex :
      2 * gibbsMean p m β (fun d ↦ (g + 256 * A + 1 - d : ℕ)) ≤ upper + (544 * A : ℕ) := by
    grw [← deficit, ← gibbsMean_const_mul, ← gibbsMean_add]
    exact gibbsMean_mono fun d ↦ mod_cast by lia
  have upper_lt : upper < ⊤ := by
    unfold upper
    grw [Nat.sub_le, gibbsMean_const hp hβ]
    finiteness
  have poles : (4 * B / 2 ^ 3 : ENNReal) ≤ (256 * A : ℕ) :=
    ENNReal.div_le_of_le_mul (mod_cast by omega)
  calc _ ≤ upper + ((544 * A : ℕ) + 2 * (256 * A : ℕ)) := by
        grw [poles, mul_add, convex, add_assoc]
    _ < upper + ((2 ^ 6 - 1) * (17 * A) : ℕ) :=
        ENNReal.add_lt_add_left upper_lt.ne (mod_cast by omega)
    _ ≤ _ := gibbsMean_sub_add_le hm hB (by lia) (by omega)

theorem exists_isAuxiliary_two_pow [CharP K p] (hD : D = 512 * (l + 3)) (hM : M = D + 2984)
    (hr : r < p) : ∃ P : JetRing K fun _ : Unit ↦ m + 1,
    IsAuxiliary p M r (fun (c : Fin 2) j ↦ C (Nat.cast c) + X j) (fun _ ↦ poleOrder D D M) P := by
  obtain ⟨A, A_eq⟩ : ∃ A, p ^ m = A := ⟨_, rfl⟩
  let d := D * p ^ m + 2727 * A
  have hB : 0 < 512 * A := by grind [NeZero.pos (p ^ m)]
  have margin : 512 * A ≤ 2 * (256 * A) := by omega
  have D_eq : D * p ^ m = (l + 3) * (512 * A) := by grind
  have lt : d + 256 * A < M * p ^ m := by
    linarith [NeZero.pos (p ^ m), show M * p ^ m = d + 257 * A by grind]
  have degree_lt (P : JetRing K fun _ : Unit ↦ m + 1)
      (low : ∀ α ∈ P.support, ∀ j, multidegree p α j < d) (c : Fin 2) (α)
      (hα : α ∈ (WittJet.translate _ (fun _ ↦ (c : WittVector p K)) P).support) (j) :
      multidegree p α j + 256 * A < M * p ^ m := by
    have mem : P ∈ totalWeightLE p K _ d := by
      simpa using mem_totalWeightLE_of_multidegree_le (low · · · |>.le)
    calc _ = monomialWeight p α + 256 * A := by rw [← sum_multidegree, Fintype.sum_subsingleton]
      _ ≤ d + 256 * A := Nat.add_le_add_right (translate_mem_weightLE bot_le _ mem hα) _
      _ < _ := lt
  refine exists_isAuxiliary hm hB margin hr (fun _ ↦ D_eq) (le_self_add.trans lt.le) degree_lt ?_
  simpa [d, mul_add] using mul_gibbsMean_add_lt hm A_eq rfl D_eq

end Abc
