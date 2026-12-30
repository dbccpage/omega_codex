import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.Parts.Part07


open Filter Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.U
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr FiniteLengthSystem JetTheory Classical
open PeriodBoundJetGap.Gap (WOn)
open FiniteVariables
namespace G
theorem near {Δ : Type} {Z Z' : NameSampleSpace → Δ} {I : Finset Name} (h : DependsOn Z (I : Set Name)) (h' : DependsOn Z' (I : Set Name)) {T : Finset Δ} {ρ : ℝ}
    (m : ∀ ω, Z ω ∈ T) (m' : ∀ ω, Z' ω ∈ T) (b : ∀ c, pr (fun ω => Z ω = c) ≤ ρ) (b' : ∀ c, pr (fun ω => Z' ω = c) ≤ ρ) :
    ∃ g : Ren, Renaming g.1 I ∧ pr (fun ω => variableMap₂ g Z ω ≠ Z' ω) ≤ ρ * T.card - 1 := conj_near h h' fun S => by
  rw [prob_comp_eq_sum_filter ⟨_, h⟩ (· ∈ S) m, prob_comp_eq_sum_filter ⟨_, h'⟩ (· ∈ S) m']
  have a := sum_prob_eq_one ⟨_, h'⟩ m'
  rw [← Finset.sum_filter_add_sum_filter_not T (· ∈ S)] at a
  have c := Finset.sum_le_card_nsmul (T.filter (· ∈ S)) _ _ fun c _ => b c
  have c' := Finset.sum_le_card_nsmul (T.filter (¬ · ∈ S)) _ _ fun c _ => b' c
  have e : ((T.filter (· ∈ S)).card : ℝ) + (T.filter (¬ · ∈ S)).card = T.card := by exact_mod_cast Finset.card_filter_add_card_filter_not _
  rw [nsmul_eq_mul] at c c'
  rw [← e]; linarith
theorem prob_eq_le_card_div_card {Γ Δ Θ : Type} [Fintype Γ] {E : NameSampleSpace → Γ} (h : JetTheory.Unif E) (f : Γ → Δ) (c : Δ) (t : Finset Θ) (g : Γ → Θ) (m : ∀ x, g x ∈ t)
    (i : ∀ a b, f a = f b → g a = g b → a = b) : pr (fun ω => f (E ω) = c) ≤ t.card / card Γ := by
  rw [prob_comp_eq_sum_filter h.1 (f · = c) fun _ => Finset.mem_univ _, Finset.sum_congr rfl fun x _ => h.2 x, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  exact div_le_div_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_card_of_injOn g (fun x _ => m x) fun a ha b hb =>
    i a b ((Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm))) (Nat.cast_nonneg _)
theorem pow_le {x : ℝ} {k : ℕ} (x0 : 0 ≤ x) (h : k * x ≤ 1) : (1 + x) ^ k ≤ 1 + 2 * (k * x) := by
  refine (pow_le_pow_left₀ (by positivity) ((add_comm _ _).trans_le (Real.add_one_le_exp _)) _).trans ?_
  have := (abs_le.1 (Real.abs_exp_sub_one_le (x := k * x) (by rwa [abs_of_nonneg (by positivity)]))).2
  rw [abs_of_nonneg (by positivity)] at this
  rw [← Real.exp_nat_mul]; linarith
variable {ι : Type} [Fintype ι] {n : ι → ℕ} [∀ α, NeZero (n α)] {X : ∀ α, NameSampleSpace → ZMod (n α)}
def vec (X : ∀ α, NameSampleSpace → ZMod (n α)) (ω : NameSampleSpace) (α : ι) : ℤ := iv (X α) ω
omit [Fintype ι] in
theorem vec_mem (ω α) : 0 ≤ vec X ω α ∧ vec X ω α < n α := ⟨Nat.cast_nonneg _, Nat.cast_lt.2 (ZMod.val_lt _)⟩
theorem box (u : JetTheory.Unif fun ω α => X α ω) {I : Finset Name} (h : DependsOn (vec X) (I : Set Name)) {F : (ι → ℤ) → ι → ℤ} (i : Function.Injective F)
    {D : ℕ} (D0 : 0 < D) (hD : 2 * card ι ≤ D) (s : ∀ x : ι → ℤ, (∀ α, 0 ≤ x α ∧ x α < n α) → ∀ α, D * |F x α - x α| ≤ n α) :
    ∃ g : Ren, Renaming g.1 I ∧ pr (fun ω => variableMap₂ g (vec X) ω ≠ F (vec X ω)) ≤ 4 * card ι / D := by
  have n0 : ∀ α, (0 : ℝ) < n α := fun α => Nat.cast_pos.2 (NeZero.pos _)
  have D1 : (0 : ℝ) < D := Nat.cast_pos.2 D0
  have pt : ∀ F : (ι → ℤ) → ι → ℤ, Function.Injective F → ∀ c, pr (fun ω => F (vec X ω) = c) ≤ 1 / ∏ α, (n α : ℝ) := fun F i c => by
    refine (prob_eq_le_card_div_card u (fun x => F fun α => (x α).val) c {()} (fun _ => ()) (by simp) fun a b e _ => funext fun α => ZMod.val_injective _ ?_).trans_eq (by simp)
    exact_mod_cast congrFun (i e) α
  obtain ⟨g, r, k⟩ := near (Z' := fun ω => F (vec X ω)) h (dependsOn_funOf h (funOf_comp _ F))
    (T := Fintype.piFinset fun α => Finset.Ico (-(n α / D : ℕ) : ℤ) (n α + (n α / D : ℕ)))
    (fun ω => Fintype.mem_piFinset.2 fun α => Finset.mem_Ico.2 (by have := vec_mem (X := X) ω α; generalize n α / D = k; omega))
    (fun ω => Fintype.mem_piFinset.2 fun α => Finset.mem_Ico.2 (by
      have := vec_mem (X := X) ω α
      have a := abs_le.1 (Int.le_ediv_of_mul_le (by exact_mod_cast D0) ((mul_comm _ _).trans_le (s _ (vec_mem (X := X) ω) α)))
      push_cast; omega)) (pt id Function.injective_id) (pt F i)
  refine ⟨g, r, k.trans ?_⟩
  have := pow_le (x := 2 / D) (k := card ι) (by positivity) (by rw [← mul_div_assoc, div_le_one D1]; exact_mod_cast (mul_comm _ _).trans_le hD)
  rw [Fintype.card_piFinset, Nat.cast_prod, one_div_mul_eq_div, ← Finset.prod_div_distrib, sub_le_iff_le_add']
  refine le_trans ?_ (this.trans_eq (by ring))
  rw [← Finset.card_univ, ← Finset.prod_const]
  gcongr with α
  rw [Int.card_Ico, show (n α : ℤ) + (n α / D : ℕ) - -(n α / D : ℕ) = (n α + 2 * (n α / D) : ℕ) by push_cast; ring, Int.toNat_natCast, div_le_iff₀ (n0 α)]
  have : ((n α / D : ℕ) : ℝ) ≤ n α / D := Nat.cast_div_le
  rw [Nat.cast_add, Nat.cast_mul, show (1 + 2 / (D : ℝ)) * n α = n α + 2 * (n α / D) by ring]; push_cast; linarith
theorem radix {v : ℤ} (v0 : 0 < v) : ∀ {d : ℕ} {x y : Fin (d + 1) → ℤ}, ∑ i : Fin (d + 1), v ^ (i : ℕ) * x i = ∑ i : Fin (d + 1), v ^ (i : ℕ) * y i →
    (∀ i : Fin d, x i.castSucc / v = y i.castSucc / v) → x = y
  | 0, x, y, h, _ => funext fun i => by simpa [Fin.fin_one_eq_zero i] using h
  | d + 1, x, y, h, k => by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ (fun i : Fin (d + 2) => v ^ (i : ℕ) * y i)] at h
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ', mul_assoc, ← Finset.mul_sum] at h
    have e : x 0 = y 0 := by
      have := congrArg (· % v) h
      simp only [Int.add_mul_emod_self_left] at this
      rw [← Int.mul_ediv_add_emod (x 0) v, ← Int.mul_ediv_add_emod (y 0) v, this]; exact congrArg (v * · + _) (k 0)
    rw [e, add_right_inj] at h
    have := radix v0 (x := fun i => x i.succ) (y := fun i => y i.succ) (mul_left_cancel₀ v0.ne' h) fun i => k i.succ
    exact funext (Fin.cases e (congrFun this))
theorem val_pt {d v : ℕ} (v0 : 0 < v) {n : Fin (d + 1) → ℕ} [∀ α, NeZero (n α)] {X : ∀ α, NameSampleSpace → ZMod (n α)} (u : JetTheory.Unif fun ω α => X α ω) (c : ℤ) :
    pr (fun ω => ∑ i : Fin (d + 1), (v : ℤ) ^ (i : ℕ) * vec X ω i = c) ≤ (∏ i : Fin d, ((v : ℝ)⁻¹ + (n i.castSucc : ℝ)⁻¹)) / n (Fin.last d) := by
  have n0 : ∀ α, (0 : ℝ) < n α := fun α => Nat.cast_pos.2 (NeZero.pos _)
  refine (prob_eq_le_card_div_card u (fun x => ∑ i : Fin (d + 1), (v : ℤ) ^ (i : ℕ) * ((x i).val : ℤ)) c
    (Fintype.piFinset fun i : Fin d => Finset.range (n i.castSucc / v + 1)) (fun x i => (x i.castSucc).val / v)
    (fun x => Fintype.mem_piFinset.2 fun i => Finset.mem_range_succ_iff.2 (Nat.div_le_div_right (ZMod.val_lt _).le))
    fun a b h e => funext fun α => ZMod.val_injective _ (by
      exact_mod_cast congrFun (radix (by exact_mod_cast v0) h fun i => by exact_mod_cast congrFun e i) α)).trans ?_
  rw [card_pi, Fin.prod_univ_castSucc, Nat.cast_mul, ← div_div]; simp only [ZMod.card]
  refine div_le_div_of_nonneg_right ?_ (n0 _).le
  rw [div_le_iff₀ (Nat.cast_pos.2 (Finset.prod_pos fun _ _ => NeZero.pos _)), Nat.cast_prod, ← Finset.prod_mul_distrib]
  rw [Fintype.card_piFinset, Nat.cast_prod]
  gcongr with i
  rw [Finset.card_range, add_mul, inv_mul_cancel₀ (n0 _).ne', Nat.cast_succ, ← div_eq_inv_mul]
  exact add_le_add_left Nat.cast_div_le _

section
variable {R : Type} [CommRing R] {k : ℕ}
def tm (k : ℕ) (s : R) : Matrix (Fin k) (Fin k) R := fun α m => ((m : ℕ).choose α : R) * s ^ ((m : ℕ) - α)
theorem isUnit_linearFactorMatrix (s : R) : IsUnit (tm k s) := (isUnit_iff_isUnit_det _).2 (by
  rw [det_of_upperTriangular fun a b l => by simp [tm, Nat.choose_eq_zero_of_lt (show (b : ℕ) < a from l)]]; simp [tm])
theorem taylorShift_mulVec_bijective (s : R) : Function.Bijective (tm k s).mulVec :=
  let ⟨u, e⟩ := isUnit_linearFactorMatrix (k := k) s
  Function.bijective_iff_has_inverse.2 ⟨(u⁻¹).1.mulVec, fun x => by rw [mulVec_mulVec, ← e, u.inv_mul, one_mulVec],
    fun x => by rw [mulVec_mulVec, ← e, u.mul_inv, one_mulVec]⟩
def sf (v : R) (y : Fin k → R) (m : Fin (k + 1)) : R := (Fin.cons 0 y : Fin (k + 1) → R) m - v * (Fin.snoc y 0 : Fin (k + 1) → R) m
theorem taylorShift_mulVec_linearFactor (v : R) (y : Fin k → R) : tm (k + 1) v *ᵥ sf v y = Fin.cons 0 (tm k v *ᵥ y) := funext fun α => by
  simp only [mulVec, dotProduct, sf, mul_sub, Finset.sum_sub_distrib]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.snoc_castSucc, Fin.snoc_last, mul_zero, zero_add, add_zero, ← Finset.sum_sub_distrib]
  refine Fin.cases ?_ (fun α => ?_) α
  · exact Finset.sum_eq_zero fun i _ => by simp [tm, pow_succ, mul_assoc]
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [tm, Fin.val_succ, Fin.val_castSucc, Nat.choose_succ_succ', Nat.add_sub_add_right, Nat.cast_add]
    rcases lt_or_ge (α : ℕ) i with l | l
    · rw [show (i : ℕ) - α = i - (α + 1) + 1 by omega]; ring
    · rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_le l)]; simp
theorem intCast_taylorShift_mulVec (s : ℤ) (x : Fin k → ℤ) (α) : (((tm k s *ᵥ x) α : ℤ) : R) = (tm k (s : R) *ᵥ fun i => (x i : R)) α := by simp [tm, mulVec, dotProduct]
theorem intCast_linearFactor (s : ℤ) (x : Fin k → ℤ) (α) : ((sf s x α : ℤ) : R) = sf (s : R) (fun i => (x i : R)) α := by
  rw [sf, sf, Int.cast_sub, Int.cast_mul]
  congr 1
  · refine Fin.cases ?_ (fun _ => ?_) α <;> simp
  · refine Fin.lastCases ?_ (fun _ => ?_) α <;> simp
end
theorem abs_shiftedVector_le {k : ℕ} {v m : ℤ} (v0 : 0 ≤ v) (m0 : 0 ≤ m) {y : Fin k → ℤ} (h : ∀ i, 0 ≤ y i ∧ y i < m) (α) :
    |sf v y α| ≤ m + v * if α = Fin.last k then 0 else m := by
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · refine Fin.cases (by simpa) (fun i => ?_) α
    rw [Fin.cons_succ, abs_of_nonneg (h i).1]; exact (h i).2.le
  · rw [abs_mul, abs_of_nonneg v0]
    refine mul_le_mul_of_nonneg_left ?_ v0
    refine Fin.lastCases (by simp) (fun i => ?_) α
    rw [Fin.snoc_castSucc, abs_of_nonneg (h i).1, if_neg (Fin.castSucc_ne_last i)]; exact (h i).2.le
theorem linearFactorMatrix_displacement_le {d : ℕ} {Q M v s : ℤ} (dQ : d + 1 ≤ Q) (s0 : 0 ≤ s) (sQ : s ≤ Q) (hM : Q ^ 2 ≤ M) {x : Fin (d + 1) → ℤ}
    (h : ∀ i, 0 ≤ x i ∧ x i < v * M ^ (d - i)) (α) : M * |(tm _ s *ᵥ x) α - x α| ≤ Q ^ 3 * (v * M ^ (d - α)) := by
  have Q0 : 0 < Q := by omega
  have M0 : 0 < M := (pow_pos Q0 2).trans_le hM
  have v0 : 0 < v := pos_of_mul_pos_left ((h 0).1.trans_lt (h 0).2) (by positivity)
  rw [mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ α), show tm _ s α α = 1 by simp [tm], one_mul, add_sub_cancel_left,
    abs_of_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (by unfold tm; positivity) (h i).1), Finset.mul_sum]
  refine (Finset.sum_le_card_nsmul _ _ (Q ^ 2 * (v * M ^ (d - α))) fun i hi => ?_).trans ?_
  · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne (Finset.ne_of_mem_erase hi)) with l | l
    · simp only [tm, Nat.choose_eq_zero_of_lt l, Nat.cast_zero, zero_mul, mul_zero]; positivity
    · obtain ⟨r, e⟩ : ∃ r, (i : ℕ) - α = r + 1 := ⟨i - α - 1, by omega⟩
      have c : ((i : ℕ).choose α : ℤ) ≤ Q ^ (r + 1) := by
        rw [← Nat.choose_symm l.le, e]
        exact le_trans (by exact_mod_cast Nat.choose_le_pow _ _) (pow_le_pow_left₀ (Nat.cast_nonneg (i : ℕ)) (by omega) _)
      rw [tm, e, show d - α = d - i + r + 1 by omega]
      calc _ ≤ M * (Q ^ (r + 1) * Q ^ (r + 1) * (v * M ^ (d - i))) := by have := (h i).1; have := (h i).2.le; gcongr
        _ = Q ^ 2 * (Q ^ 2) ^ r * (v * M ^ (d - i) * M) := by ring
        _ ≤ Q ^ 2 * M ^ r * (v * M ^ (d - i) * M) := by gcongr
        _ = _ := by ring
  · rw [nsmul_eq_mul, pow_succ' Q 2, mul_assoc]
    gcongr
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; simp; omega
end G

end JetModuleSystems.U
