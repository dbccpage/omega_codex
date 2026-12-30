import Gln.AnabelianGeometry.Foundations.Statements.PurityGLn.PureRoots
noncomputable section
open Classical
namespace PadicSections.G.PurityGeneralLinear.FormalCombinationPowerSums
open FunctionFieldLanglands
variable {F : Type} [Field F]
def ev (n : ℕ) : (F →₀ F) →ₗ[F] F := Finsupp.linearCombination F (· ^ n)
def v (M : Multiset F) : F →₀ F := (M.map (Finsupp.single · 1)).sum
theorem ev_v (M : Multiset F) (n : ℕ) : ev n (v M) = psm M n := by simp [ev, v, psm, map_multiset_sum]
theorem v_ap [DecidableEq F] (M : Multiset F) (z : F) : v M z = M.count z := by
  induction M using Multiset.induction_on with
  | empty => simp [v]
  | cons a M ih =>
    rw [v] at ih
    rw [v, Multiset.map_cons, Multiset.sum_cons, Finsupp.add_apply, ih, Multiset.count_cons, Finsupp.single_apply]
    simp [add_comm, eq_comm]
theorem inj {f g : F →₀ F} (h : ∀ n, 1 ≤ n → ev n f = ev n g) {z : F} (hz : z ≠ 0) : f z = g z := by
  have li := (linearIndependent_monoidHom (Multiplicative ℕ) F).comp _ (powersHom F).injective
  by_contra k
  refine mul_ne_zero (sub_ne_zero.2 k) hz (linearIndependent_iff'.1 li (f - g).support (fun x => (f - g) x * x) (funext fun n => ?_) z (by simpa [sub_eq_zero] using k))
  have := sub_eq_zero.2 (h (n.toAdd + 1) (by omega))
  rw [← map_sub, ev, Finsupp.linearCombination_apply, Finsupp.sum] at this
  simpa [pow_succ', mul_assoc] using this
variable {E : Type} [Field E] (io : E →+* ℂ)
def ct (M : Multiset E) (w : ℂ) : ℕ := (M.map io).count w
theorem ps (M : Multiset E) (n : ℕ) : ev n (v (M.map io)) = io (psm M n) := by simp [ev_v, psm, map_multiset_sum]
theorem imageCount_add (M N : Multiset E) (w : ℂ) : ct io (M + N) w = ct io M w + ct io N w := by simp [ct]
theorem ct_apply_eq_count (M : Multiset E) (b : E) : ct io M (io b) = M.count b := Multiset.count_map_eq_count' _ _ io.injective _
theorem ct0 {M : Multiset E} {w : ℂ} (h : ∀ b ∈ M, ‖io b‖ ≠ ‖w‖) : ct io M w = 0 := Multiset.count_eq_zero.2 fun k => by
  obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 k
  exact h b hb rfl
theorem pair {A A' B B' : Multiset E} (h : ∀ n, 1 ≤ n → psm A' n - psm A n = psm B' n - psm B n) {z : ℂ} (hz : z ≠ 0) :
    ct io A' z + ct io B z = ct io B' z + ct io A z := by
  have := inj (f := v (A'.map io) + v (B.map io)) (g := v (B'.map io) + v (A.map io)) (fun n hn => by
    simp only [map_add, ps]; rw [← map_add, ← map_add, sub_eq_sub_iff_add_eq_add.1 (h n hn)]) hz
  simp only [Finsupp.add_apply, v_ap] at this
  exact_mod_cast this
theorem count_map_div_star_eq_imageCount {q : ℝ} (hq : q ≠ 0) (M : Multiset E) (w : ℂ) : (M.map fun b => (q : ℂ) / star (io b)).count w = ct io M (q / star w) := by
  have i : Function.Involutive fun w : ℂ => (q : ℂ) / star w := fun w => by simp [hq]
  rw [ct, ← Multiset.count_map_eq_count' _ _ i.injective, Multiset.map_map]; exact congrArg _ (Multiset.map_congr rfl fun b _ => i _)
theorem imageCount_map_mul {g : E} (hg : g ≠ 0) (M : Multiset E) (w : ℂ) : ct io (M.map (g * ·)) w = ct io M (w / io g) := by
  have h := (map_ne_zero io).2 hg
  rw [ct, ct, ← Multiset.count_map_eq_count' _ _ (mul_right_injective₀ h) (w / io g), mul_div_cancel₀ _ h]
  simp [Multiset.map_map]
theorem fam {N : ℕ} {B B' : Fin N → Multiset E} {c : Fin N → ℤ} {g : Fin N → E} (hg : ∀ i, g i ≠ 0) {X X' : Multiset E}
    (h : ∀ n, 1 ≤ n → ∑ i, c i * g i ^ n * (psm (B' i) n - psm (B i) n) = psm X n - psm X' n) {z : ℂ} (hz : z ≠ 0) :
    ∑ i, c i * ((ct io (B' i) (z / io (g i)) : ℤ) - ct io (B i) (z / io (g i))) = (ct io X z : ℤ) - ct io X' z := by
  have := inj (f := ∑ i, (c i : ℂ) • (v (((B' i).map (g i * ·)).map io) - v (((B i).map (g i * ·)).map io))) (g := v (X.map io) - v (X'.map io)) (fun n hn => by
    simp only [map_sub, map_sum, map_smul, ps]
    rw [← map_sub, ← h n hn, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [psm, mul_pow, Multiset.sum_map_mul_left, mul_sub, mul_assoc]) hz
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.sub_apply, v_ap, smul_eq_mul] at this
  simp only [← imageCount_map_mul io (hg _)]
  unfold ct
  exact_mod_cast this
end PadicSections.G.PurityGeneralLinear.FormalCombinationPowerSums
