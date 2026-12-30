import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.JetInduction.BoxSums


open Filter Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.U
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr FiniteLengthSystem JetTheory Classical
open PeriodBoundJetGap.Gap (WOn)
open FiniteVariables
namespace G
section
variable {Q d N v₀ κ : ℕ} {n : Fin (d + 1) ⊕ Fin N × Fin d → ℕ} [∀ α, NeZero (n α)] {X : ∀ α, NameSampleSpace → ZMod (n α)} {I : Finset Name}
  (Q4 : 4 ≤ Q) (dQ : d + 1 ≤ Q) (NQ : N + 1 ≤ Q) (hv : 2 * (Q ^ (κ + 22)) ^ 2 ≤ v₀) (n₁ : ∀ i, n (.inl i) = v₀ * (Q ^ (κ + 22)) ^ (d - i))
  (n₂ : ∀ y, n (.inr y) = Q ^ (κ + 10)) (u : JetTheory.Unif fun ω α => X α ω) (h : DependsOn (vec X) (I : Set Name))
include Q4 dQ NQ
theorem card_le : card (Fin (d + 1) ⊕ Fin N × Fin d) ≤ Q ^ 2 := by simp; nlinarith
include u
theorem exists_renaming_small_probability (h : DependsOn (vec X) (I : Set Name)) (f : (Fin N × Fin d → ℤ) → (Fin (d + 1) → ℤ) → Fin (d + 1) → ℤ) (i : ∀ y, Function.Injective (f y))
    (s : ∀ (x : _ → ℤ) (y : _ → ℤ), (∀ α, 0 ≤ x α ∧ x α < n (.inl α)) → (∀ α, 0 ≤ y α ∧ y α < n (.inr α)) → ∀ α, Q ^ 11 * |f y x α - x α| ≤ n (.inl α)) :
    ∃ g : Ren, Renaming g.1 I ∧ pr (fun ω => (fun α => variableMap₂ g (vec X) ω (.inl α)) ≠ f (fun α => vec X ω (.inr α)) fun α => vec X ω (.inl α)) ≤ (Q : ℝ)⁻¹ ^ 8 := by
  have c := card_le Q4 dQ NQ
  have p : Q ^ 3 ≤ Q ^ 11 := Nat.pow_le_pow_right (by omega) (by norm_num)
  obtain ⟨g, r, k⟩ := box (ui u) h (F := fun x => Sum.elim (f (fun α => x (.inr α)) fun α => x (.inl α)) fun α => x (.inr α)) (fun x y e => by
    have a : (fun α => x (.inr α)) = fun α => y (.inr α) := funext fun α => congrFun e (.inr α)
    have b : f _ _ = f _ _ := funext fun α => congrFun e (.inl α)
    exact funext (Sum.rec (congrFun (i _ (a ▸ b))) (congrFun a))) (D := Q ^ 11) (by positivity) (by nlinarith)
    fun x m => Sum.rec (by exact_mod_cast s _ _ (fun _ => m _) fun _ => m _) fun _ => by simp
  refine ⟨g, r, (Vars.prob_mono₄ fun ω => mt fun e => funext fun α => congrFun e (.inl α)).trans (k.trans ?_)⟩
  have : (4 : ℝ) ≤ Q := by exact_mod_cast Q4
  calc _ ≤ Q * (Q ^ 2 : ℕ) / ((Q ^ 11 : ℕ) : ℝ) := by gcongr
    _ = _ := by push_cast; field_simp
include n₁
theorem exists_renaming_taylorShift (h : DependsOn (vec X) (I : Set Name)) {s : ℕ} (sQ : s ≤ Q) :
    ∃ g : Ren, Renaming g.1 I ∧ pr (fun ω => (fun α => variableMap₂ g (vec X) ω (.inl α)) ≠ tm _ (s : ℤ) *ᵥ fun α => vec X ω (.inl α)) ≤ (Q : ℝ)⁻¹ ^ 8 :=
  exists_renaming_small_probability Q4 dQ NQ u h (fun _ x => tm _ (s : ℤ) *ᵥ x) (fun _ => (taylorShift_mulVec_bijective _).1) fun x _ m _ α => by
    have Q1 : (1 : ℤ) ≤ Q := by omega
    have := linearFactorMatrix_displacement_le (Q := Q) (M := Q ^ (κ + 22)) (v := v₀) (s := s) (by omega) (by omega) (by omega) (pow_le_pow_right₀ Q1 (by omega))
      (fun i => by simpa [n₁] using m i) α
    refine le_of_mul_le_mul_left (le_trans ?_ (this.trans_eq (by simp [n₁]))) (pow_pos (by omega : (0 : ℤ) < Q) 3)
    rw [← mul_assoc, ← pow_add]; exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ Q1 (by omega)) (abs_nonneg _)
include hv n₂
theorem exists_renaming_add_linearFactor (h : DependsOn (vec X) (I : Set Name)) {s : ℕ} (sQ : s ≤ Q) (r : Fin N) : ∃ g : Ren, Renaming g.1 I ∧
    pr (fun ω => (fun α => variableMap₂ g (vec X) ω (.inl α)) ≠ (fun α => vec X ω (.inl α)) + sf ((v₀ + s : ℕ) : ℤ) fun i => vec X ω (.inr (r, i))) ≤ (Q : ℝ)⁻¹ ^ 8 :=
  exists_renaming_small_probability Q4 dQ NQ u h (fun y x => x + sf _ fun i => y (r, i)) (fun _ => add_left_injective _) fun x y _ m α => by
    rw [Pi.add_apply, add_sub_cancel_left]
    refine (mul_le_mul_of_nonneg_left (abs_shiftedVector_le (m := (Q ^ (κ + 10) : ℕ)) (by positivity) (by positivity) (fun i => n₂ _ ▸ m (r, i)) α) (by positivity)).trans ?_
    have e : Q ^ (κ + 22) = Q * (Q ^ 11 * Q ^ (κ + 10)) := by ring
    have l : Q ≤ Q ^ (κ + 22) := Nat.le_self_pow (by omega) _
    have l' : α ≠ Fin.last d → Q ^ (κ + 22) ≤ (Q ^ (κ + 22)) ^ (d - α) := fun k => Nat.le_self_pow (by have := Fin.val_lt_last k; omega) _
    have l₂ : Q ^ (κ + 22) ≤ v₀ := by nlinarith
    rw [n₁]
    split_ifs with k
    · rw [k]; norm_cast; simp only [Fin.val_last, Nat.sub_self, pow_zero, mul_zero, add_zero, mul_one]; nlinarith
    · norm_cast
      refine le_trans ?_ (Nat.mul_le_mul_left _ (l' k))
      calc _ = (1 + (v₀ + s)) * (Q ^ 11 * Q ^ (κ + 10)) := by ring
        _ ≤ (v₀ * Q) * (Q ^ 11 * Q ^ (κ + 10)) := Nat.mul_le_mul_right _ (by nlinarith)
        _ = _ := by ring
theorem hat (m : ℕ) [NeZero m] (hm : m ≤ Q ^ κ) : ∃ E : NameSampleSpace → _ → ZMod m, JetTheory.Unif E ∧ pr (fun ω => E ω ≠ fun α => (vec X ω α : ZMod m)) ≤ (Q : ℝ)⁻¹ ^ 8 := by
  have l : ∀ α, Q ^ (κ + 10) ≤ n α := Sum.rec (fun i => by
    have : Q ^ (κ + 10) ≤ Q ^ (κ + 22) := Nat.pow_le_pow_right (by omega) (by omega)
    exact n₁ i ▸ le_mul_of_le_of_one_le (by nlinarith) (Nat.one_le_pow _ _ (by positivity))) fun y => (n₂ y).ge
  obtain ⟨E, a, -, b⟩ := hats m u (Vars.indep_const u.1) fun α => hm.trans ((Nat.pow_le_pow_right (by omega) (by omega)).trans (l α))
  refine ⟨fun ω α => E α ω, a, (Vars.prob_mono₄ fun ω => Function.ne_iff.1).trans ((parts_lemma120 _).trans ?_)⟩
  have : (4 : ℝ) ≤ Q := by exact_mod_cast Q4
  refine (Finset.sum_le_card_nsmul _ _ ((Q ^ κ : ℕ) / ((Q ^ (κ + 10) : ℕ) : ℝ)) fun α _ => (b α).trans (by gcongr; exact l α)).trans ?_
  calc _ ≤ (Q ^ 2 : ℕ) * ((Q ^ κ : ℕ) / ((Q ^ (κ + 10) : ℕ) : ℝ)) := by rw [nsmul_eq_mul]; gcongr; exact card_le Q4 dQ NQ
    _ = _ := by push_cast; rw [pow_add]; field_simp
omit NQ n₂ in
theorem exists_renaming_taylorShift_value {s β : ℕ} [NeZero β] (sQ : s ≤ Q) (b₁ : v₀ ^ (d + 1) ≤ β) (b₂ : β ≤ (v₀ + 1) ^ (d + 1)) {Y : NameSampleSpace → ZMod β} (uY : JetTheory.Unif Y) :
    ∃ g : Ren, pr (fun ω => (tm _ ((v₀ + s : ℕ) : ℤ) *ᵥ fun α => variableMap₂ g (vec X) ω (.inl α)) 0 ≠ iv Y ω) ≤ (Q : ℝ)⁻¹ ^ 8 := by
  have l : Q ≤ Q ^ (κ + 22) := Nat.le_self_pow (by omega) _
  have l' : (Q : ℝ) ^ 10 ≤ (Q ^ (κ + 22) : ℕ) := by exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega)
  generalize Q ^ (κ + 22) = M at *
  have Q' : (4 : ℝ) ≤ Q := by exact_mod_cast Q4
  have M0 : (0 : ℝ) < M := Nat.cast_pos.2 (by omega)
  have v0 : 0 < v₀ := by nlinarith
  have v1 : (0 : ℝ) < v₀ := Nat.cast_pos.2 v0
  have u' : JetTheory.Unif fun ω i => X (.inl i) ω := unif_hom u (AddMonoidHom.mk' (fun x i => x (.inl i)) fun _ _ => rfl) fun c => ⟨Sum.rec c fun _ => 0, rfl⟩
  obtain ⟨J, a, b⟩ := exists_common₂ u'.1 uY.1
  obtain ⟨g, -, k⟩ := near (Z := fun ω => ∑ i : Fin (d + 1), ((v₀ + s : ℕ) : ℤ) ^ (i : ℕ) * vec (fun i => X (.inl i)) ω i) (Z' := iv Y)
    (dependsOn_funOf a fun _ _ e => by simp only [vec, iv, congrFun e]) (dependsOn_funOf b (funOf_comp Y fun x => (x.val : ℤ)))
    (T := Finset.Ico 0 ((v₀ + 2 * M) ^ (d + 1) : ℕ)) (ρ := (1 + (M : ℝ)⁻¹) ^ d / v₀ ^ (d + 1))
    (fun ω => Finset.mem_Ico.2 ⟨Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (vec_mem ω i).1, by
      refine (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => mul_lt_mul_of_pos_left (vec_mem ω i).2 (by positivity)).trans_le ?_
      norm_cast
      refine le_trans ?_ (Nat.mul_le_mul (Nat.pow_le_pow_left (show v₀ + s + M ≤ _ by omega) d) (Nat.le_add_right v₀ _))
      rw [add_pow, Finset.sum_range, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [n₁, mul_comm v₀, ← mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.choose_pos (Nat.le_of_lt_succ i.2)))⟩)
    (fun ω => Finset.mem_Ico.2 ⟨Nat.cast_nonneg _, Nat.cast_lt.2 ((ZMod.val_lt _).trans_le (b₂.trans (Nat.pow_le_pow_left (by omega) _)))⟩)
    (fun c => (val_pt (by omega) (ui u') c).trans (by
      rw [n₁, Fin.val_last, Nat.sub_self, pow_zero, mul_one, pow_succ, ← div_div, ← div_pow, ← Fin.prod_const]
      gcongr with i
      rw [add_div, one_div, div_eq_inv_mul, ← mul_inv, n₁, Nat.cast_mul]
      gcongr
      exacts [Nat.le_add_right _ _, Nat.le_self_pow (by have := i.2; simp; omega) _]))
    fun c => (prob_eq_le_card_div_card uY (fun x => (x.val : ℤ)) c {()} (fun _ => ()) (by simp) fun a b e _ => ZMod.val_injective _ (by exact_mod_cast e)).trans (by
      rw [Finset.card_singleton, ZMod.card, Nat.cast_one]
      gcongr
      exacts [one_le_pow₀ (le_add_of_nonneg_right (by positivity)), by exact_mod_cast b₁])
  refine ⟨g, (prob_congr₂ fun ω => by simp [tm, mulVec, dotProduct, vec]).trans_le (k.trans ?_)⟩
  have dQ' : ((d + (d + 1) : ℕ) : ℝ) ≤ 2 * Q := by exact_mod_cast (by omega)
  have e : 2 * ((d + (d + 1) : ℕ) * (M : ℝ)⁻¹) ≤ (Q : ℝ)⁻¹ ^ 8 :=
    calc _ ≤ Q / 2 * (2 * Q * ((Q : ℝ) ^ 10)⁻¹) := by gcongr; linarith
      _ = _ := by field_simp
  have e1 : (Q : ℝ)⁻¹ ^ 8 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  have := pow_le (x := (M : ℝ)⁻¹) (k := d + (d + 1)) (by positivity) (by linarith)
  rw [Int.card_Ico, sub_zero, Int.toNat_natCast, Nat.cast_pow, div_mul_eq_mul_div, mul_div_assoc, ← div_pow, sub_le_iff_le_add']
  refine le_trans ?_ (this.trans (by linarith))
  rw [pow_add _ d (d + 1)]
  gcongr
  have : (2 : ℝ) * M ^ 2 ≤ v₀ := by exact_mod_cast hv
  rw [div_le_iff₀ v1, add_mul, one_mul, Nat.cast_add, add_le_add_iff_left, le_inv_mul_iff₀ M0]; push_cast; linarith
end
end G

end JetModuleSystems.U
