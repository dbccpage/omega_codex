import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.SchwartzAndHaar

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwasawaDecay
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals

theorem le_prod {ι : Type} [Fintype ι] (f : ι → ℝ) (hf : ∀ i, 1 ≤ f i) (i : ι) : f i ≤ ∏ k, f k := by
  have h : ∏ k, (if k = i then f i else 1) ≤ ∏ k, f k := by
    refine Finset.prod_le_prod₀ (fun k _ => ?_) (fun k _ => ?_)
    · split_ifs
      · linarith [hf i]
      · norm_num
    · split_ifs with hk
      · rw [hk]
      · exact hf k
  simpa using h

theorem one_le_prod {ι : Type} [Fintype ι] (f : ι → ℝ) (hf : ∀ i, 1 ≤ f i) : 1 ≤ ∏ k, f k := by
  have h : ∏ _k : ι, (1 : ℝ) ≤ ∏ k, f k := Finset.prod_le_prod₀ (fun k _ => by norm_num) (fun k _ => hf k)
  simpa using h

theorem one_le_max_self_inv (x : ℝ) (hx : 0 < x) : 1 ≤ max x x⁻¹ := by
  rcases le_total 1 x with h | h
  · exact le_max_of_le_left h
  · exact le_max_of_le_right ((one_le_inv₀ hx).mpr h)

theorem sub_le {ι : Type} [Fintype ι] (x : ι → ℝ) (hx : ∀ i, 0 < x i) (p : ι → Prop) [DecidablePred p] :
    ∏ l ∈ Finset.univ.filter p, x l ≤ ∏ l, max (x l) (x l)⁻¹ := by
  rw [Finset.prod_filter]
  refine Finset.prod_le_prod₀ (fun k _ => ?_) (fun k _ => ?_)
  · split_ifs
    · exact (hx k).le
    · norm_num
  · split_ifs
    · exact le_max_left _ _
    · exact one_le_max_self_inv _ (hx k)

theorem sub_ge {ι : Type} [Fintype ι] (x : ι → ℝ) (hx : ∀ i, 0 < x i) (p : ι → Prop) [DecidablePred p] :
    1 ≤ (∏ l, max (x l) (x l)⁻¹) * ∏ l ∈ Finset.univ.filter p, x l := by
  have h := sub_le (fun l => (x l)⁻¹) (fun l => inv_pos.mpr (hx l)) p
  simp only [inv_inv, Finset.prod_inv_distrib] at h
  have hp : 0 < ∏ l ∈ Finset.univ.filter p, x l := Finset.prod_pos fun l _ => hx l
  have e : ∏ l, max (x l)⁻¹ (x l) = ∏ l, max (x l) (x l)⁻¹ := Finset.prod_congr rfl fun l _ => max_comm _ _
  rw [e] at h
  calc (1 : ℝ) = (∏ l ∈ Finset.univ.filter p, x l)⁻¹ * ∏ l ∈ Finset.univ.filter p, x l := (inv_mul_cancel₀ hp.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_right h hp.le

def P {n : ℕ} (f : Fin n → ℝ) (m : ℕ) : ℝ := ∏ l ∈ Finset.univ.filter (fun l : Fin n => m ≤ l.val), f l

theorem P_split {n : ℕ} (f : Fin n → ℝ) (j : Fin n) : P f j.val = f j * P f (j.val + 1) := by
  unfold P
  have e : Finset.univ.filter (fun l : Fin n => j.val ≤ l.val) = insert j (Finset.univ.filter (fun l : Fin n => j.val + 1 ≤ l.val)) := by
    ext l; simp [Fin.ext_iff]; omega
  rw [e, Finset.prod_insert (by simp)]

theorem P_big {n : ℕ} (f : Fin n → ℝ) (m : ℕ) (hm : n ≤ m) : P f m = 1 := by
  unfold P
  rw [Finset.filter_false_of_mem (fun l _ => by have := l.isLt; omega)]; simp

theorem P_le {n : ℕ} (f : Fin n → ℝ) (j : Fin n) : ∏ l ∈ Finset.univ.filter (j ≤ ·), f l = P f j.val :=
  Finset.prod_congr (by ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]) fun _ _ => rfl

theorem P_lt {n : ℕ} (f : Fin n → ℝ) (j : Fin n) : ∏ l ∈ Finset.univ.filter (j < ·), f l = P f (j.val + 1) :=
  Finset.prod_congr (by ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Nat.succ_le_iff]) fun _ _ => rfl

theorem core (hcc : St_cc) (n : ℕ) (τ ξ : Fin n → ℝ) (ρ : ℝ) (q : Fin n) (hτ : ∀ i, 0 < τ i) (hξ : ∀ i, 0 < ξ i) (hρ : 1 ≤ ρ)
    (hs : ∀ i j : Fin n, i.val + 1 = j.val → τ i ≤ ρ * τ j) (hA : ∀ j : Fin n, P ξ j.val ≤ n.factorial * P τ j.val)
    (hB1 : P τ q.val = P ξ q.val) (hB2 : P τ (q.val + 1) = P ξ (q.val + 1)) (hq : ξ q = 1) :
    (∀ m, P τ m ≤ ρ ^ (n * n) * ∏ l, max (ξ l) (ξ l)⁻¹) ∧
    ∀ j, max (τ j) (τ j)⁻¹ ≤ n.factorial * ρ ^ (n * n) * (∏ l, max (ξ l) (ξ l)⁻¹) ^ 2 := by
  set D := ∏ l, max (ξ l) (ξ l)⁻¹ with hD
  have hD1 : 1 ≤ D := one_le_prod _ fun l => one_le_max_self_inv _ (hξ l)
  have hr1 : 1 ≤ ρ ^ (n * n) := one_le_pow₀ hρ
  have hf1 : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.succ_le_of_lt n.factorial_pos
  have hPpos : ∀ m, 0 < P τ m := fun m => Finset.prod_pos fun l _ => hτ l
  have hq1 : τ q = 1 := by
    have h1 := P_split τ q
    have h2 := P_split ξ q
    rw [hB1, h2, hq, one_mul, ← hB2] at h1
    have := hPpos (q.val + 1)
    nlinarith [mul_right_cancel₀ this.ne' (by rw [one_mul]; exact h1 : 1 * P τ (q.val + 1) = τ q * P τ (q.val + 1))]
  have hi : ∀ m, P τ m ≤ ρ ^ (n * n) * D := by
    intro m
    by_cases hm : m < n
    · have h := hcc n τ ρ q hτ hρ hs hq1 ⟨m, hm⟩
      rw [P_le, P_lt, hB2] at h
      refine h.trans (mul_le_mul_of_nonneg_left (sub_le ξ hξ (fun l : Fin n => q.val + 1 ≤ l.val)) (by positivity))
    · rw [P_big τ m (by omega)]; nlinarith
  have lo : ∀ m, 1 ≤ n.factorial * D * P τ m := by
    intro m
    by_cases hm : m < n
    · have h := hA ⟨m, hm⟩
      have h2 : 1 ≤ D * P ξ m := sub_ge ξ hξ (fun l : Fin n => m ≤ l.val)
      calc (1 : ℝ) ≤ D * P ξ m := h2
        _ ≤ D * (n.factorial * P τ m) := mul_le_mul_of_nonneg_left h (by positivity)
        _ = _ := by ring
    · rw [P_big τ m (by omega)]; nlinarith
  refine ⟨hi, fun j => max_le ?_ ?_⟩
  · have h1 := P_split τ j
    calc τ j = τ j * 1 := (mul_one _).symm
      _ ≤ τ j * (n.factorial * D * P τ (j.val + 1)) := mul_le_mul_of_nonneg_left (lo _) (hτ j).le
      _ = n.factorial * D * P τ j.val := by rw [h1]; ring
      _ ≤ n.factorial * D * (ρ ^ (n * n) * D) := mul_le_mul_of_nonneg_left (hi _) (by positivity)
      _ = _ := by ring
  · have h1 := P_split τ j
    rw [inv_le_iff_one_le_mul₀' (hτ j)]
    calc (1 : ℝ) ≤ n.factorial * D * P τ j.val := lo _
      _ = n.factorial * D * τ j * P τ (j.val + 1) := by rw [h1]; ring
      _ ≤ n.factorial * D * τ j * (ρ ^ (n * n) * D) := mul_le_mul_of_nonneg_left (hi _) (by have := hτ j; positivity)
      _ = _ := by ring

end GeneralLinearForms.Proofs₂.IwasawaDecay
