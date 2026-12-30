import Mathlib

open Complex

noncomputable section
namespace GeneralLinearForms.Proofs₂.EisensteinShintaniFormula

def Nice (f : ℂ → ℂ) : Prop := Differentiable ℂ f ∧ ∀ R : ℝ, ∃ B, ∀ z : ℂ, |z.re| ≤ R → ‖f z‖ ≤ B

theorem nice_const (c : ℂ) : Nice fun _ => c := ⟨differentiable_const c, fun _ => ⟨‖c‖, fun _ _ => le_rfl⟩⟩

theorem Nice.add {f g : ℂ → ℂ} (hf : Nice f) (hg : Nice g) : Nice fun z => f z + g z := by
  refine ⟨hf.1.add hg.1, fun R => ?_⟩
  obtain ⟨A, hA⟩ := hf.2 R
  obtain ⟨B, hB⟩ := hg.2 R
  exact ⟨A + B, fun z hz => (norm_add_le _ _).trans (add_le_add (hA z hz) (hB z hz))⟩

theorem Nice.mul {f g : ℂ → ℂ} (hf : Nice f) (hg : Nice g) : Nice fun z => f z * g z := by
  refine ⟨hf.1.mul hg.1, fun R => ?_⟩
  obtain ⟨A, hA⟩ := hf.2 R
  obtain ⟨B, hB⟩ := hg.2 R
  refine ⟨A * B, fun z hz => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hA z hz) (hB z hz) (norm_nonneg _) ((norm_nonneg _).trans (hA z hz))

theorem Nice.pow {f : ℂ → ℂ} (hf : Nice f) (N : ℕ) : Nice fun z => f z ^ N := by
  induction N with
  | zero => simpa using nice_const 1
  | succ N ih => simpa [pow_succ] using ih.mul hf

theorem nice_mprod (F : Multiset (ℂ → ℂ)) (h : ∀ f ∈ F, Nice f) : Nice fun z => (F.map (· z)).prod := by
  induction F using Multiset.induction_on with
  | empty => simpa using nice_const 1
  | cons f F ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact (h f (Multiset.mem_cons_self f F)).mul (ih fun g hg => h g (Multiset.mem_cons_of_mem hg))

theorem entireBoundedOnStrips_multiset_sum {ι : Type} (T : Multiset ι) (G : ι → ℂ → ℂ) (h : ∀ i ∈ T, Nice (G i)) : Nice fun z => (T.map (G · z)).sum := by
  induction T using Multiset.induction_on with
  | empty => simpa using nice_const 0
  | cons f F ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact (h f (Multiset.mem_cons_self f F)).add (ih fun g hg => h g (Multiset.mem_cons_of_mem hg))

theorem nice_esymm (F : Multiset (ℂ → ℂ)) (h : ∀ f ∈ F, Nice f) (i : ℕ) : Nice fun z => (F.map (· z)).esymm i := by
  have : (fun z => (F.map (· z)).esymm i) = fun z => ((F.powersetCard i).map (fun u z => (u.map (· z)).prod) |>.map (· z)).sum := by
    funext z
    unfold Multiset.esymm
    rw [Multiset.powersetCard_map, Multiset.map_map, Multiset.map_map]
    rfl
  rw [this]
  have := entireBoundedOnStrips_multiset_sum (F.powersetCard i) (fun u z => (u.map (· z)).prod) fun u hu =>
    nice_mprod u fun f hf => h f (Multiset.mem_of_le (Multiset.mem_powersetCard.1 hu).1 hf)
  simpa [Multiset.map_map] using this

theorem nice_fprod {ι : Type} (T : Finset ι) (G : ι → ℂ → ℂ) (h : ∀ i ∈ T, Nice (G i)) : Nice fun z => ∏ i ∈ T, G i z := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using nice_const 1
  | insert i T hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self i T)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem nice_eval {σ : Type} (P : MvPolynomial σ ℂ) (G : σ → ℂ → ℂ) (h : ∀ j, Nice (G j)) :
    Nice fun z => MvPolynomial.eval (fun j => G j z) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using nice_const c
  | add p r hp hr => simpa using hp.add hr
  | mul_X p j hp => simpa using hp.mul (h j)

theorem nice_cpow {q : ℝ} (hq : 1 ≤ q) : Nice fun z => (q : ℂ) ^ z := by
  have q0 : 0 < q := by linarith
  refine ⟨fun z => (differentiableAt_id).const_cpow (Or.inl (by exact_mod_cast q0.ne')), fun R => ⟨q ^ R, fun z hz => ?_⟩⟩
  rw [Complex.norm_cpow_eq_rpow_re_of_pos q0]
  exact Real.rpow_le_rpow_of_exponent_le hq ((le_abs_self _).trans hz)

theorem nice_cpow' {q : ℝ} (hq : 1 ≤ q) : Nice fun z => (q : ℂ) ^ (-z) := by
  have q0 : 0 < q := by linarith
  refine ⟨fun z => (differentiableAt_id.neg).const_cpow (Or.inl (by exact_mod_cast q0.ne')), fun R => ⟨q ^ R, fun z hz => ?_⟩⟩
  rw [Complex.norm_cpow_eq_rpow_re_of_pos q0]
  exact Real.rpow_le_rpow_of_exponent_le hq (by rw [Complex.neg_re]; exact (neg_le_abs _).trans hz)

def az (a b : Multiset ℂ) (q : ℝ) (z : ℂ) : Multiset ℂ := a + b.map (· * (q : ℂ) ^ z)

theorem entireBoundedOnStrips_esymm_az (a b : Multiset ℂ) {q : ℝ} (hq : 1 ≤ q) (i : ℕ) : Nice fun z => (az a b q z).esymm i := by
  have : ∀ z, az a b q z = (a.map (fun (x : ℂ) (_ : ℂ) => x) + b.map (fun (x : ℂ) (z : ℂ) => x * (q : ℂ) ^ z) : Multiset (ℂ → ℂ)).map (· z) := fun z => by
    simp [az]
  simp only [this]
  refine nice_esymm _ (fun f hf => ?_) i
  rcases Multiset.mem_add.1 hf with h | h
  · obtain ⟨x, -, rfl⟩ := Multiset.mem_map.1 h; exact nice_const x
  · obtain ⟨x, -, rfl⟩ := Multiset.mem_map.1 h; exact (nice_const x).mul (nice_cpow hq)

theorem prod_az_eq (a b : Multiset ℂ) (q : ℝ) (z : ℂ) : (az a b q z).prod = a.prod * (b.prod * ((q : ℂ) ^ z) ^ b.card) := by
  unfold az
  rw [Multiset.prod_add, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, Multiset.map_id']

theorem prod_az_ne_zero {a b : Multiset ℂ} {q : ℝ} (hq : 1 ≤ q) (ha : (0 : ℂ) ∉ a) (hb : (0 : ℂ) ∉ b) (z : ℂ) : (az a b q z).prod ≠ 0 := by
  rw [prod_az_eq]
  have q0 : (q : ℂ) ≠ 0 := by have : 0 < q := by linarith
                              exact_mod_cast this.ne'
  exact mul_ne_zero (Multiset.prod_ne_zero ha) (mul_ne_zero (Multiset.prod_ne_zero hb) (pow_ne_zero _ (by simp [Complex.cpow_eq_zero_iff, q0])))

theorem entireBoundedOnStrips_inv_prod_az (a b : Multiset ℂ) {q : ℝ} (hq : 1 ≤ q) : Nice fun z => ((az a b q z).prod)⁻¹ := by
  have : (fun z => ((az a b q z).prod)⁻¹) = fun z => (a.prod * b.prod)⁻¹ * ((q : ℂ) ^ (-z)) ^ b.card := by
    funext z
    rw [prod_az_eq, Complex.cpow_neg, ← mul_assoc, mul_inv, inv_pow]
  rw [this]
  exact (nice_const _).mul ((nice_cpow' hq).pow _)

end GeneralLinearForms.Proofs₂.EisensteinShintaniFormula
