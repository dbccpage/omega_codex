import Gln.ForMathlib.LinearAlgebra.Subspace.Avoidance
import Gln.ForMathlib.WittJet.Order
import Gln.GaussianModel.AbcAndZeta.WittVanishing.JetElimination.Main
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open MvPolynomial WittJet Valuation

attribute [local instance] gradedMonoid_weightLE

namespace WittVanishing

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] [PerfectField K] [Infinite K]
  {n e B : ℕ} {δ : ℝ} (hn : 0 < n) (he : 0 < e) (hδ : 1 ≤ δ) (hB : 3 * (n * e + 2) ^ (n + 1) < B)
  (hp : B ≤ p)
include hn he hδ hB hp

theorem eq_zero_of_forall_mem_vanishingOrderGE {Q : JetRing K fun _ : Unit => n}
    (degree : Q ∈ normalizedWeightLE p K _ 1 (e * δ))
    (order : ∀ a < B,
    Q ∈ vanishingOrderGE (fun _ => (a : WittVector p K)) (normalizedWeight p) (2 * δ)) : Q = 0 := by
  classical
  by_contra hQ
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  have weight_le : Q ∈ totalWeightLE p K _ (e * (⌈δ⌉₊ * p ^ m)) := by
    rw [← mul_assoc]
    exact (normalizedWeightLE_one_eq_totalWeightLE ..).le
      (weightLE_mono (by grw [Nat.cast_mul, ← Nat.le_ceil]) degree)
  replace hB : eliminationDegree 1 m e < B := by simpa [eliminationDegree] using hB
  obtain ⟨h, ne_zero, degree_le, small⟩ :=
    jet_elimination he (by positivity [NeZero.pos p]) hQ (hB.trans_le hp) weight_le
  obtain ⟨a, a_le, ne⟩ := exists_eval_add_natCast_ne_zero ne_zero degree_le
    ((CharP.natCast_injOn_Iio K p).mono (Set.Iic_subset_Iio.2 (hB.trans_le hp))) 0
  have a_lt : a () < B := (a_le ()).trans_lt hB
  let x (l : Unit) : WittVector p K := a l
  have low_zero (I) (low : WittJet.monomialWeight p I < (⌈δ⌉₊ * p ^ m : ℝ)) :
      (translate _ x Q).coeff I = 0 := notMem_support_iff.1 fun mem ↦ low.not_ge <| by
    have le : 2 * δ ≤ WittJet.monomialWeight p I / p ^ m :=
      (mem_weightGE.1 (order (a ()) a_lt) I mem).trans_eq (weight_normalizedWeight ..)
    grw [Nat.ceil_le_two_mul (by linarith), le, div_mul_cancel₀ _ (NeZero.ne _)]
  let v : Valuation K NNReal := 1
  have value : MvPolynomial.eval (fun l ↦ (a l : K)) h ∈ v.ball K (-p ^ m) := by
    simpa [x] using
      small K v (x := x) le_rfl zero_le_one (fun _ ↦ .const _)
        fun I low ↦ by simp [low_zero I (mod_cast low)]
  have nonneg : (0 : ℝ) ≤ -p ^ m := mem_ball_one.1 value (by simpa using ne)
  exact nonneg.not_gt (neg_neg_of_pos (by positivity [NeZero.pos p]))

theorem eval_eq_zero_of_vanishingOrderGE_on_line {ι κ : Type} [DecidableEq ι]
    {Ξ : κ → MvPolynomial ι (WittVector p K)} {d : ℕ} (degree_le : ∀ c, (Ξ c).totalDegree ≤ d)
    {P : JetRing K fun _ : κ ↦ n} (degree : P ∈ normalizedWeightLE p K _ (fun _ ↦ d) (e * δ))
    {x : ι → WittVector p K} {l : ι} (order : ∀ a < B,
      P ∈ vanishingOrderGE (fun c ↦ (Ξ c).eval (Function.update x l a)) (normalizedWeight p)
      (2 * δ)) :
    eval K _ (fun c ↦ (Ξ c).eval x) P = 0 := by
  let u : ℝ := 1 / p ^ (n - 1)
  have hu : 0 ≤ u := by positivity
  let y := Function.update (C ∘ x) l (X ())
  let Φ (c) := aeval y (Ξ c)
  have y_weight (i) : y i ∈ weightLE _ (fun _ ↦ u) u := by
    have degree_le : (y i).totalDegree ≤ 1 := by by_cases i = l <;> simp [y, *]
    simpa using mem_weightLE_of_totalDegree_le hu degree_le
  have Φ_weight (c) : Φ c ∈ weightLE _ (fun _ ↦ u) (d / p ^ (n - 1)) := by
    simpa [u, div_eq_mul_inv] using! aeval_mem_of_mem_weightLE _ (fun _ _ ↦ weightLE_mono) y_weight
      (mem_weightLE_of_totalDegree_le hu (degree_le c))
  have value (a c) : (Ξ c).eval (Function.update x l a) = (Φ c).eval fun _ ↦ a := by
    rw [← aeval_eq_eval, ← aeval_eq_eval, comp_aeval_apply]
    exact congrArg (aeval · _) (funext fun i ↦ by by_cases i = l <;> simp [y, *])
  have close (a c) : aeval (fun _ ↦ C a + X ()) (Φ c) - C ((Ξ c).eval (Function.update x l a)) ∈
      weightGE _ (fun _ ↦ u) u :=
    value a c ▸ aeval_sub_C_eval_mem_weightGE (fun _ ↦ hu) (by simp [X_mem_weightGE]) (Φ c)
  let Q := pullback (fun _ ↦ n) _ Φ P
  have zero : Q = 0 := eq_zero_of_forall_mem_vanishingOrderGE hn he hδ hB hp
    (degree := pullback_mem_weightLE Φ_weight degree)
    (order := fun a ha ↦ pullback_mem_vanishingOrderGE (close a) (order a ha))
  simpa [Q, ← value, eval_pullback, valueAt, WittVector.map_id] using
    congr(eval K _ (fun _ ↦ x l) $zero)

end WittVanishing
