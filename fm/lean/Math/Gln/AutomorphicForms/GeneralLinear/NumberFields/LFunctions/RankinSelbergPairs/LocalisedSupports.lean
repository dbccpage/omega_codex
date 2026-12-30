import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.LocalisedMatrices

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Pairs
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquetLocalFactors GeneralLinearForms.WhittakerRays
open GeneralLinearForms.GodementJacquet (Mx ex0 muM)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant SmN)
namespace Localised
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n m : ℕ} {L : Place v} {c e : (kv v)ˣ} {t : kv v} {ψ : AddChar (kv v) ℂ}

theorem vecMul_le {o : GLv v n} (ho : o ∈ KO v n) {x : Fin n → kv v} {r : ℝ} (hr : 0 ≤ r) (hx : ‖x‖ ≤ r) : ‖x ᵥ* o.val‖ ≤ r := by
  refine (pi_norm_le_iff_of_nonneg hr).2 fun i => ?_
  show ‖∑ j, x j * o.val j i‖ ≤ r
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr fun j _ => ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) ((mem_integralGL_iff_norm_det_eq_one.1 ho).1 j i)).trans ((norm_le_pi_norm x j).trans hx)
theorem rows_le {j : ℕ} {o : GLv v n} (ho : o ∈ KO v n) {x : Fin j → Fin n → kv v} {r : ℝ} (hr : 0 ≤ r) (hx : ‖of.symm (of x * o⁻¹.val)‖ ≤ r) : ‖x‖ ≤ r := by
  refine (pi_norm_le_iff_of_nonneg hr).2 fun i => ?_
  have := vecMul_le ho hr ((norm_le_pi_norm _ i).trans hx)
  rwa [show of.symm (of x * o⁻¹.val) i = x i ᵥ* o⁻¹.val from rfl, vecMul_vecMul, Units.inv_mul, vecMul_one] at this
theorem norm_lastRow_sub_le_of_mem_Kl {k : GLv v (n + 1)} (hk : k ∈ PrincipalCongruenceSubgroup₉ v (n + 1) t) : ‖lastRow₄ k - lastRow₄ 1‖ ≤ ‖t‖ := by
  rw [lastRow_succ, lastRow_succ]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => hk.2 _ i
theorem one_le_norm_lastRow_one : 1 ≤ ‖lastRow₄ (1 : GLv v (n + 1))‖ := by
  refine le_trans (le_of_eq ?_) (norm_le_pi_norm (lastRow₄ (1 : GLv v (n + 1))) (Fin.last n))
  rw [lastRow_succ, Units.val_one, one_apply_eq, norm_one]
theorem exists_row (ht : ‖t‖ < 1) (g : GLv v (n + 1)) (h : ‖lastRow₄ g - lastRow₄ 1‖ ≤ ‖t‖) : ∃ k ∈ PrincipalCongruenceSubgroup₉ v (n + 1) t, ∃ g', lastRow₄ g' = lastRow₄ 1 ∧ g = g' * k := by
  obtain ⟨k, hk, ek⟩ := exists_Kl ht (x := (1 : Matrix _ _ (kv v)).updateRow (Fin.last n) (lastRow₄ g)) fun i j => by
    rw [Matrix.sub_apply, updateRow_apply]
    split_ifs with hi
    · have := (norm_le_pi_norm _ j).trans h
      rwa [lastRow_succ 1, ← hi] at this
    · simp
  refine ⟨k, hk, g * k⁻¹, ?_, by simp⟩
  rw [lastRow_mul₂, ← mul_inv_cancel k, lastRow_mul₂, lastRow_succ k, ek, updateRow_self]
theorem deep_det {χ : (kv v)ˣ → ℂ} (h : L.Deep χ c e) {k : GLv v n} (hk : k ∈ PrincipalCongruenceSubgroup₉ v n e.val) : χ (GeneralLinearGroup.det k) = L.ψ (c * (k.val - 1).trace) := by
  obtain ⟨y, y1, ey⟩ := Proofs₂.DeepTwistGaussSums.det_exp (Main.Top.adelic_analysis_basis_statement K) v e.val e.ne_zero h.1.1.le k.val hk.2
  have h1 := h.2 (GeneralLinearGroup.det k) (Proofs₂.DeepTwistGaussSums.det_near (Main.Top.adelic_analysis_basis_statement K) v e.val e.ne_zero h.1.1.le k.val hk.2)
  have h2 : c.val * ((GeneralLinearGroup.det k).val - 1) = c * (k.val - 1).trace + c * (e.val ^ 2 * y) := by
    rw [show (GeneralLinearGroup.det k).val = _ from ey]; simp [trace]; ring
  have h3 : L.ψ (c * (e.val ^ 2 * y)) = 1 := h.1.eq_one (by
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (by positivity) y1)
  rw [h1, h2, AddChar.map_add_eq_mul, h3, mul_one]

theorem Kl_conj' {o k : GLv v n} (ho : o ∈ KO v n) (hk : k ∈ PrincipalCongruenceSubgroup₉ v n t) : o⁻¹ * k * o ∈ PrincipalCongruenceSubgroup₉ v n t := by
  simpa using Kl_conj (inv_mem ho) hk
theorem coset_Kl {g o k : GLv v n} (h : g ∈ coset e o) (hk : k ∈ PrincipalCongruenceSubgroup₉ v n e.val) : g * k ∈ coset e o := by
  obtain ⟨u, hu, k', hk', rfl⟩ := h
  exact ⟨u, hu, k' * k, (congr v n e.val).mul_mem hk' hk, by simp only [mul_assoc]⟩
theorem coset_uni {g ξ : GLv v n} (ho : ξ ∈ KO v n) (hξ : Uni ξ) (h : g * ξ ∈ coset e 1) : g ∈ coset e 1 := by
  obtain ⟨u, hu, k, hk, h⟩ := h
  exact ⟨_, uni_mul hu (uni_inv hξ), _, Kl_conj ho hk, by rw [eq_mul_inv_of_mul_eq h]; group⟩
theorem coset_inv {g o : GLv v n} (ho : o ∈ KO v n) (h : g * o⁻¹ ∈ coset e 1) : g ∈ coset e o := by
  obtain ⟨u, hu, k, hk, h⟩ := h
  exact ⟨_, hu, _, Kl_conj' ho hk, by rw [eq_mul_of_mul_inv_eq h]; group⟩
def flip (g : GLv v n) : GLv v n := weylUnit _ n.zero_le * transposeInverse₃ g * weylUnit _ n.zero_le
theorem weyl_cancel (le : m ≤ n) (g : GLv v n) : weylUnit _ le * (weylUnit _ le * g) = g := by rw [← mul_assoc, weylUnit_mul_self, one_mul]
theorem flip_mul (g h : GLv v n) : flip (g * h) = flip g * flip h := by simp only [flip, transposeInv_mul, mul_assoc, weyl_cancel]
theorem flip_flip (g : GLv v n) : flip (flip g) = g := by
  simp only [flip, transposeInv_mul, mul_assoc, weyl_cancel, transposeInv_weylUnit, transposeInv_transposeInv₃, weylUnit_mul_self, mul_one]
theorem Kl_weyl (le : m ≤ n) {k : GLv v n} (hk : k ∈ PrincipalCongruenceSubgroup₉ v n t) : weylUnit _ le * transposeInverse₃ k * weylUnit _ le ∈ PrincipalCongruenceSubgroup₉ v n t := by
  have := Kl_conj (weylUnit_mem_KO le) (transposeInv_mem_congruenceSubgroup hk)
  rwa [inv_eq_of_mul_eq_one_right (weylUnit_mul_self le)] at this
theorem coset_flip {g : GLv v n} (h : flip g ∈ coset e 1) : g ∈ coset e 1 := by
  obtain ⟨u, hu, k, hk, h⟩ := h
  exact ⟨flip u, (uni_weyl hu).1, flip k, Kl_weyl _ hk, by rw [← flip_flip g, h, mul_one, mul_one, flip_mul]⟩

theorem howe_conj {H : GLv v n → ℂ} (hH : IsHowe ψ e H) {ξ k : GLv v n} (ho : ξ ∈ KO v n) (hk : k ∈ PrincipalCongruenceSubgroup₉ v n e.val) (g : GLv v n) :
    H (g * k * ξ) = ψ (sup 0 (ξ⁻¹ * k * ξ)) * H (g * ξ) := by
  rw [← hH.right _ _ (Kl_conj' ho hk)]; congr 1; group
section
variable (hM : L.Mirabolic) (hs : L.Scale c e) {H : GLv v (n + 1) → ℂ} (hH : IsHowe (L.ψ.mulShift c) e H) {ξ g : GLv v (n + 1)} (ho : ξ ∈ KO v (n + 1)) (hξ : Uni ξ)
  (hg : ‖lastRow₄ g - lastRow₄ 1‖ ≤ ‖e.val‖)
include hM hs hH ho hξ hg
theorem support (h0 : H (g * ξ) ≠ 0) : g ∈ coset e 1 := by
  obtain ⟨k, hk, g, hg', rfl⟩ := exists_row hs.1 g hg
  rw [howe_conj hH ho hk] at h0
  refine coset_Kl (coset_uni ho hξ ((hM _ c e H hs hH).1 _ (.inl fun a b ha _ => ?_) (right_ne_zero_of_mul h0))) hk
  obtain rfl : a = Fin.last n := Fin.ext (by have := a.2; simp at ha ⊢; omega)
  have : lastRow₄ (g * ξ) = lastRow₄ 1 := by rw [lastRow_mul₂, hg', ← lastRow_mul₂, one_mul, ← mul_one ξ, lastRow_unipotent_mul₄ hξ]
  rw [← lastRow_succ, this, lastRow_succ]; rfl
theorem support_flip (h0 : H (flip g * ξ) ≠ 0) : g ∈ coset e 1 := by
  obtain ⟨k, hk, g, hg', rfl⟩ := exists_row hs.1 g hg
  rw [flip_mul, howe_conj hH ho (k := flip k) (Kl_weyl _ hk)] at h0
  refine coset_Kl (coset_flip (coset_uni ho hξ ((hM _ c e H hs hH).1 _ (.inr fun a b hb => ?_) (right_ne_zero_of_mul h0)))) hk
  have h1 : lastRow₄ (g * flip ξ) = lastRow₄ 1 := by rw [lastRow_mul₂, hg', ← lastRow_mul₂, one_mul, ← mul_one (flip ξ), lastRow_unipotent_mul₄ (u := flip ξ) (uni_weyl hξ).1]
  have h2 : lastRow₄ (g * flip ξ)⁻¹ = lastRow₄ 1 := by
    rw [← one_mul (_⁻¹), lastRow_mul₂, ← h1, ← lastRow_mul₂, mul_inv_cancel, h1]
  rw [← flip_flip ξ, ← flip_mul]
  generalize g * flip ξ = y at h2
  have hb' : turn (n + 1).zero_le b = Fin.last n := Fin.ext (by simp [turn_val, hb])
  rw [flip, Units.val_mul, Units.val_mul, weylUnit_val, mul_weyl (n + 1).zero_le, weyl_mul (n + 1).zero_le, hb']
  show y⁻¹.val (Fin.last n) _ = _
  rw [← lastRow_succ, h2, lastRow_succ, Units.val_one, one_apply]
  refine if_congr ?_ rfl rfl
  have := a.2
  simp only [Fin.ext_iff, turn_val, Fin.val_last, Nat.not_lt_zero, ite_false]; omega
end
theorem char_ne (ψ : AddChar (kv v) ℂ) (x : kv v) : ψ x ≠ 0 := left_ne_zero_of_mul_eq_one (b := ψ (-x)) (by rw [← AddChar.map_add_eq_mul]; simp)
theorem support_block (hM : L.Mirabolic) (hs : L.Scale c e) {H : GLv v n → ℂ} (hH : IsHowe (L.ψ.mulShift c) e H) (h1 : H 1 = 1) (lt : m < n) {h : GLv v m} {x}
    (hx : up lt.le h * rows lt.le x ∈ coset e 1) : h ∈ coset e 1 ∧ ‖x‖ ≤ ‖e.val‖ := by
  refine (hM _ c e H hs hH).2 m lt h x ?_
  obtain ⟨u, hu, k, hk, hx⟩ := hx
  rw [extendByZero_block lt.le, hx, hH.right _ _ hk, hH.left _ _ hu, h1]
  exact mul_ne_zero (char_ne _ _) (mul_ne_zero (char_ne _ _) one_ne_zero)
theorem lastRow_up_mul_rows (lt : m < n + 1) (h : GLv v m) (x) : lastRow₄ (up lt.le h * rows lt.le x) = lastRow₄ 1 := by
  rw [lastRow_succ, lastRow_succ, Units.val_mul, ← block_zero]
  rw [show (rows lt.le x).val = of (block _ 1 x) from rfl, block_mul lt.le]
  ext k
  have := k.2
  simp only [of_apply, block, Units.val_one, one_apply, Fin.ext_iff, Fin.val_last]
  split_ifs <;> first | rfl | (exfalso; omega)
theorem rows_far (le : m ≤ n) (x) (i k : Fin n) (h : k.val ≤ i.val + 1) : ((weylUnit (kv v) le * transposeInverse₃ (rows le x) * weylUnit _ le).val - 1) i k = 0 := by
  rw [Matrix.sub_apply, Units.val_mul, Units.val_mul, weylUnit_val, mul_weyl le, weyl_mul le]
  show block n 1 (-x) (turn le k) (turn le i) - _ = 0
  have := k.2; have := i.2
  have hi := turn_val le i; have hk := turn_val le k
  simp only [block, Units.val_one, one_apply, Fin.ext_iff]
  split_ifs at hi hk ⊢ <;> first | exact sub_self _ | (exfalso; omega)

end Localised
end GeneralLinearForms.Pairs
