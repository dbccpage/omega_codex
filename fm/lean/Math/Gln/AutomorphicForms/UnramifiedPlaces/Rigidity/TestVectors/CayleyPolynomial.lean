import Gln.AutomorphicForms.UnramifiedPlaces.Rigidity.Assembly.ElementaryStatements

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.Vec

def cay (l : Multiset ℂ) (u : ℂ) : ℂ := (l.map fun z => (u - 1 + z) * (u - 2 + z)).prod

theorem good (l : Multiset ℂ) (n : ℕ) (h : l.card ≤ n) :
    ∃ i : Fin (n + 1), ∀ z ∈ l, 1 ≤ ‖(3 * (i.val : ℂ)) - 1 + z‖ ∧ 1 ≤ ‖(3 * (i.val : ℂ)) - 2 + z‖ := by
  classical
  have c : (l.map fun z => ⌊(3 - z.re) / 3⌋).toFinset.card < ((Finset.univ : Finset (Fin (n + 1))).image fun i => (i.val : ℤ)).card := by
    rw [Finset.card_image_of_injective _ fun i j e => Fin.ext (by exact_mod_cast e)]
    have := (l.map fun z => ⌊(3 - z.re) / 3⌋).toFinset_card_le
    simp only [Multiset.card_map, Finset.card_univ, Fintype.card_fin] at this ⊢
    omega
  obtain ⟨j, h1, h2⟩ := Finset.exists_mem_notMem_of_card_lt_card c
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h1
  refine ⟨i, fun z hz => ?_⟩
  have n1 : ⌊(3 - z.re) / 3⌋ ≠ (i.val : ℤ) := fun e => h2 (Multiset.mem_toFinset.2 (Multiset.mem_map.2 ⟨z, hz, e⟩))
  rw [Ne, Int.floor_eq_iff] at n1
  push_cast at n1
  have a := Complex.abs_re_le_norm ((3 * (i.val : ℂ)) - 1 + z)
  have b := Complex.abs_re_le_norm ((3 * (i.val : ℂ)) - 2 + z)
  have ea : ((3 * (i.val : ℂ)) - 1 + z).re = 3 * i.val - 1 + z.re := by simp
  have eb : ((3 * (i.val : ℂ)) - 2 + z).re = 3 * i.val - 2 + z.re := by simp
  rw [ea, abs_le] at a
  rw [eb, abs_le] at b
  by_cases h3 : (i.val : ℝ) ≤ (3 - z.re) / 3
  · have h4 := not_lt.1 fun e => n1 ⟨h3, e⟩
    constructor <;> linarith [a.1, b.1]
  · constructor <;> linarith [a.2, b.2, not_le.1 h3]

theorem prod_le (l : Multiset ℂ) (u : ℂ) (K : ℝ) (h : ∀ z ∈ l, 1 + ‖z‖ ≤ K * ‖(u - 1 + z) * (u - 2 + z)‖) :
    (l.map fun z => 1 + ‖z‖).prod ≤ K ^ l.card * ‖cay l u‖ := by
  induction l using Multiset.induction_on with
  | empty => simp [cay]
  | cons z l ih =>
    have i := ih fun w hw => h w (Multiset.mem_cons_of_mem hw)
    have a := h z (Multiset.mem_cons_self ..)
    have p : 0 ≤ (l.map fun z => 1 + ‖z‖).prod := Multiset.prod_nonneg fun x hx => by
      obtain ⟨w, -, rfl⟩ := Multiset.mem_map.1 hx
      positivity
    have e : cay (z ::ₘ l) u = (u - 1 + z) * (u - 2 + z) * cay l u := by simp [cay]
    rw [e, Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, norm_mul _ (cay l u)]
    exact (mul_le_mul a i p (le_trans (by positivity) a)).trans_eq (by ring)

theorem one_le_size {d : ℕ} (z : Fin d → ℂ) : 1 ≤ size z := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)

theorem hs_le (l : Multiset ℂ) (n : ℕ) (h : l.card = n) :
    (l.map fun z => 1 + ‖z‖).prod ≤ (3 * n + 3 : ℝ) ^ n * size fun i : Fin (n + 1) => cay l (3 * (i.val : ℂ)) := by
  obtain ⟨i, hi⟩ := good l n h.le
  have b : (i.val : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 i.2
  refine (prod_le l (3 * (i.val : ℂ)) (3 * n + 3) fun z hz => ?_).trans ?_
  · obtain ⟨a1, a2⟩ := hi z hz
    have t : ‖z‖ ≤ ‖(3 * (i.val : ℂ)) - 1 + z‖ + (3 * i.val + 1) := by
      have t1 := norm_sub_le ((3 * (i.val : ℂ)) - 1 + z) (3 * (i.val : ℂ) - 1)
      have t2 := norm_sub_le (3 * (i.val : ℂ)) 1
      have t3 : ‖3 * (i.val : ℂ)‖ = 3 * i.val := by simp
      rw [add_sub_cancel_left] at t1
      rw [t3, norm_one] at t2
      linarith
    rw [norm_mul]
    have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
    have m := le_mul_of_one_le_right (norm_nonneg ((3 * (i.val : ℂ)) - 1 + z)) a2
    nlinarith
  · rw [h]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := Finset.single_le_sum (f := fun i : Fin (n + 1) => ‖cay l (3 * (i.val : ℂ))‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    exact this.trans (le_add_of_nonneg_left zero_le_one)

theorem exp_bound (c A K : ℝ) (b : ℕ) (hA : 0 ≤ A) (hK : 0 ≤ K) : ∃ C : ℝ, ∀ (m : ℕ) (s x : ℝ), 1 ≤ s → 0 ≤ x → x ≤ A ^ (m + 1) * (K * s) →
    c * x ^ b ≤ Real.exp (C * (1 + m + Real.log s)) := by
  refine ⟨|c| + b * (A + (K + 1)), fun m s x hs x0 hx => ?_⟩
  have l0 := Real.log_nonneg hs
  have m0 : (0 : ℝ) ≤ m := m.cast_nonneg
  obtain ⟨T, hT⟩ : ∃ T, T = 1 + m + Real.log s := ⟨_, rfl⟩
  rw [← hT]
  have ex : ∀ y : ℝ, 0 ≤ y → y ≤ Real.exp (y * T) := fun y y0 => by
    have := Real.add_one_le_exp (y * T)
    nlinarith
  have h1 : A ^ (m + 1) ≤ Real.exp (A * T) := by
    refine (pow_le_pow_left₀ hA ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp A)) _).trans ?_
    rw [← Real.exp_nat_mul]
    push_cast
    exact Real.exp_le_exp.2 (by nlinarith)
  have h2 : s ≤ Real.exp T := (Real.exp_log (zero_lt_one.trans_le hs)).symm.trans_le (Real.exp_le_exp.2 (by linarith))
  have h3 : x ≤ Real.exp ((A + (K + 1)) * T) := by
    rw [add_mul, add_mul, one_mul, Real.exp_add, Real.exp_add]
    exact hx.trans (mul_le_mul h1 (mul_le_mul (ex K hK) h2 (by linarith) (by positivity)) (by positivity) (by positivity))
  rw [add_mul, Real.exp_add, mul_assoc, Real.exp_nat_mul]
  exact mul_le_mul ((le_abs_self c).trans (ex _ (abs_nonneg c))) (pow_le_pow_left₀ x0 h3 b) (by positivity) (by positivity)

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.Vec
