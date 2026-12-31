import Mathlib
section
open Matrix MeasureTheory
open scoped ENNReal
noncomputable section
namespace CellEstimates
variable {A : Type} [CommRing A] [Invertible (2 : A)] {n : ℕ}

def heis (ψ : AddChar A Circle) (v : Fin n ⊕ Fin n → A) (Φ : (Fin n → A) → ℂ) :
    (Fin n → A) → ℂ := fun x =>
  (ψ (x ⬝ᵥ (fun i => v (.inr i)) + ⅟2 * ((fun i => v (.inl i)) ⬝ᵥ fun i => v (.inr i))) : ℂ) *
    Φ (x + fun i => v (.inl i))
def cosetO (O : Subring A) (r : Fin n → A) (N : A) : Set (Fin n → A) :=
  {x | ∀ i, ∃ z ∈ O, x i = r i + N * z}
def cosetIndicator₄ (O : Subring A) (r : Fin n → A) (N : A) : (Fin n → A) → ℂ := (cosetO O r N).indicator 1

def StLemma43Abs : Prop :=
  ∀ (A : Type) [CommRing A] [Invertible (2 : A)] (n : ℕ) [MeasurableSpace (Fin n → A)]
    [MeasurableAdd (Fin n → A)] (μ : Measure (Fin n → A)) [μ.IsAddLeftInvariant]
    (O : Subring A) (ψ : AddChar A Circle) (𝒮 : Set ((Fin n → A) → ℂ))
    (U : ((Fin n → A) → ℂ) → (Fin n → A) → ℂ) (k k' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) A),
    (∀ z ∈ O, ψ z = 1) → (∀ r M, MeasurableSet (cosetO (n := n) O r M)) →
    (∀ i j, k i j ∈ O) → k * k' = 1 →
    (∀ Φ ∈ 𝒮, ∀ v, U (heis ψ v Φ) = heis ψ (v ᵥ* k') (U Φ)) →
    (∀ Φ ∈ 𝒮, ∫⁻ x, ‖U Φ x‖ₑ ^ 2 ∂μ = ∫⁻ x, ‖Φ x‖ₑ ^ 2 ∂μ) →
    ∀ (r' : Fin n → A) (N t : A), N ∈ O → t ∈ O → (∀ i, N * t * r' i ∈ O) → cosetIndicator₄ O r' N ∈ 𝒮 →
    ∀ x, (U (cosetIndicator₄ O r' N) x ≠ 0 → ∀ i, ∀ z ∈ O, ψ (2 * (N * t) * x i * z) = 1) ∧
      (∀ y ∈ cosetO O x (2 * (N * t)), U (cosetIndicator₄ O r' N) y = U (cosetIndicator₄ O r' N) x) ∧
      ‖U (cosetIndicator₄ O r' N) x‖ₑ ^ 2 * μ (cosetO O 0 (2 * (N * t))) ≤ μ (cosetO O 0 N)

omit [Invertible (2 : A)] in
theorem cosetO_add_iff (O : Subring A) (r x w : Fin n → A) (N : A) (hw : ∀ i, ∃ z ∈ O, w i = N * z) :
    x + w ∈ cosetO O r N ↔ x ∈ cosetO O r N := by
  refine forall_congr' fun i => ?_
  obtain ⟨z, hz, e⟩ := hw i
  rw [Pi.add_apply, e]
  constructor
  · rintro ⟨a, ha, h⟩
    exact ⟨a - z, sub_mem ha hz, by linear_combination h⟩
  · rintro ⟨a, ha, h⟩
    exact ⟨a + z, add_mem ha hz, by linear_combination h⟩

omit [Invertible (2 : A)] in
theorem cosetO_meas [MeasurableSpace (Fin n → A)] [MeasurableAdd (Fin n → A)]
    (μ : Measure (Fin n → A)) [μ.IsAddLeftInvariant] (O : Subring A) (r : Fin n → A) (N : A) :
    μ (cosetO O r N) = μ (cosetO O 0 N) := by
  rw [← measure_preimage_add μ r (cosetO O r N)]
  congr 1
  ext x
  simp [cosetO]

theorem heisenberg_cosetIndicator_eq (O : Subring A) (ψ : AddChar A Circle) (hψ : ∀ z ∈ O, ψ z = 1) (r' : Fin n → A)
    {N t : A} (hN : N ∈ O) (ht : t ∈ O) (hr : ∀ i, N * t * r' i ∈ O) (v : Fin n ⊕ Fin n → A)
    (hv : ∀ j, ∃ z ∈ O, v j = 2 * (N * t) * z) : heis ψ v (cosetIndicator₄ O r' N) = cosetIndicator₄ O r' N := by
  have h2 : (2 : A) ∈ O := ofNat_mem O 2
  funext x
  have hx := cosetO_add_iff O r' x (fun i => v (.inl i)) N fun i => by
    obtain ⟨z, hz, e⟩ := hv (.inl i)
    exact ⟨2 * t * z, mul_mem (mul_mem h2 ht) hz, by rw [e]; ring⟩
  unfold heis cosetIndicator₄
  by_cases h : x ∈ cosetO O r' N
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hx.2 h), hψ]
    · simp
    refine add_mem (sum_mem fun i _ => ?_) ?_
    · obtain ⟨z, hz, e⟩ := hv (.inr i)
      obtain ⟨a, ha, e'⟩ := h i
      have : x i * v (.inr i) = 2 * z * (N * t * r' i + N * N * t * a) := by rw [e, e']; ring
      rw [this]
      exact mul_mem (mul_mem h2 hz) (add_mem (hr i) (mul_mem (mul_mem (mul_mem hN hN) ht) ha))
    · rw [dotProduct, Finset.mul_sum]
      refine sum_mem fun i _ => ?_
      obtain ⟨z, hz, e⟩ := hv (.inr i)
      obtain ⟨a, ha, e'⟩ := hv (.inl i)
      have : ⅟2 * (v (.inl i) * v (.inr i)) = 2 * (N * t) * (N * t) * a * z := by
        rw [e, e']
        linear_combination (2 * (N * t) * (N * t) * a * z) * invOf_mul_self (2 : A)
      rw [this]
      exact mul_mem (mul_mem (mul_mem (mul_mem h2 (mul_mem hN ht)) (mul_mem hN ht)) ha) hz
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' => h (hx.1 h')), mul_zero]

theorem lemma43abs : StLemma43Abs := by
  intro A _ _ n _ _ μ _ O ψ 𝒮 U k k' hψ hm hk hkk hU hL r' N t hN ht hr hS x
  set Φ' := U (cosetIndicator₄ O r' N) with hΦ
  have fix : ∀ w : Fin n ⊕ Fin n → A, (∀ j, ∃ z ∈ O, w j = 2 * (N * t) * z) → heis ψ w Φ' = Φ' := by
    intro w hw
    have h := hU _ hS (w ᵥ* k)
    rw [vecMul_vecMul, hkk, vecMul_one, heisenberg_cosetIndicator_eq O ψ hψ r' hN ht hr] at h
    · exact h.symm
    intro j
    choose z hz e using hw
    refine ⟨∑ i, z i * k i j, sum_mem fun i _ => mul_mem (hz i) (hk i j), ?_⟩
    simp only [vecMul, dotProduct, Finset.mul_sum, e, mul_assoc]
  have inv : ∀ y ∈ cosetO O x (2 * (N * t)), Φ' y = Φ' x := by
    intro y hy
    have h := congrFun (fix (Sum.elim (y - x) 0) ?_) x
    · simpa [heis, show (fun i => y i - x i) = y - x from rfl] using h
    rintro (i | i)
    · obtain ⟨z, hz, e⟩ := hy i
      exact ⟨z, hz, by simp [e]⟩
    · exact ⟨0, zero_mem _, by simp⟩
  refine ⟨fun hx i z hz => ?_, inv, ?_⟩
  · have h := congrFun (fix (Sum.elim 0 (Pi.single i (2 * (N * t) * z))) ?_) x
    · have e : heis ψ (Sum.elim 0 (Pi.single i (2 * (N * t) * z))) Φ' x =
          (ψ (2 * (N * t) * x i * z) : ℂ) * Φ' x := by
        have e1 : (fun j => (Sum.elim 0 (Pi.single i (2 * (N * t) * z)) : Fin n ⊕ Fin n → A)
          (.inl j)) = 0 := rfl
        have e2 : (fun j => (Sum.elim 0 (Pi.single i (2 * (N * t) * z)) : Fin n ⊕ Fin n → A)
          (.inr j)) = Pi.single i (2 * (N * t) * z) := rfl
        rw [heis, e1, e2, zero_dotProduct, dotProduct_single, add_zero, mul_zero, add_zero]
        congr 3
        ring
      rw [e] at h
      exact Circle.ext ((mul_eq_right₀ hx).1 h)
    rintro (j | j)
    · exact ⟨0, zero_mem _, by simp⟩
    · by_cases hj : j = i
      · exact ⟨z, hz, by simp [hj]⟩
      · exact ⟨0, zero_mem _, by simp [hj]⟩
  · rw [← cosetO_meas μ O x, ← cosetO_meas μ O r' N, ← lintegral_indicator_const (hm _ _)]
    calc _ ≤ ∫⁻ y, ‖Φ' y‖ₑ ^ 2 ∂μ := lintegral_mono fun y => by
          by_cases hy : y ∈ cosetO O x (2 * (N * t))
          · rw [Set.indicator_of_mem hy, inv y hy]
          · simp [Set.indicator_of_notMem hy]
      _ = ∫⁻ y, (cosetO O r' N).indicator (fun _ => 1) y ∂μ := by
          rw [hΦ, hL _ hS]
          refine lintegral_congr fun y => ?_
          by_cases hy : y ∈ cosetO O r' N <;> simp [cosetIndicator₄, hy]
      _ = _ := by rw [lintegral_indicator_const (hm _ _), one_mul]
end CellEstimates
end
end
section
open Matrix MeasureTheory
noncomputable section
namespace CellEstimates
variable {A : Type} [CommRing A] [Invertible (2 : A)] {n : ℕ}

def omN (ψ : AddChar A Circle) (b : Matrix (Fin n) (Fin n) A) (Φ : (Fin n → A) → ℂ) :
    (Fin n → A) → ℂ := fun x => (ψ (⅟2 * (x ⬝ᵥ b *ᵥ x)) : ℂ) * Φ x
def omM (c : ℂ) (a : Matrix (Fin n) (Fin n) A) (Φ : (Fin n → A) → ℂ) : (Fin n → A) → ℂ :=
  fun x => c * Φ (x ᵥ* a)
def omW [MeasurableSpace (Fin n → A)] (μ : Measure (Fin n → A)) (ψ : AddChar A Circle) (γ₀ : ℂ)
    (Φ : (Fin n → A) → ℂ) : (Fin n → A) → ℂ := fun y => γ₀ * ∫ x, Φ x * ψ (x ⬝ᵥ y) ∂μ

theorem heis_elim (ψ : AddChar A Circle) (x₀ y₀ : Fin n → A) (Φ : (Fin n → A) → ℂ) (x : Fin n → A) :
    heis ψ (Sum.elim x₀ y₀) Φ x = (ψ (x ⬝ᵥ y₀ + ⅟2 * (x₀ ⬝ᵥ y₀)) : ℂ) * Φ (x + x₀) := rfl

omit [Invertible (2 : A)] in
theorem psi_mul (ψ : AddChar A Circle) {a b c d : A} (h : a + b = c + d) :
    (ψ a : ℂ) * ψ b = ψ c * ψ d := by
  rw [← Circle.coe_mul, ← Circle.coe_mul, ← ψ.map_add_eq_mul, ← ψ.map_add_eq_mul, h]

theorem weilUnipotent_heisenberg (ψ : AddChar A Circle) (b : Matrix (Fin n) (Fin n) A) (hb : b.IsSymm)
    (Φ : (Fin n → A) → ℂ) (v : Fin n ⊕ Fin n → A) :
    omN ψ b (heis ψ v Φ) = heis ψ (v ᵥ* fromBlocks 1 (-b) 0 1) (omN ψ b Φ) := by
  obtain ⟨x₀, y₀, rfl⟩ : ∃ x₀ y₀, v = Sum.elim x₀ y₀ := ⟨_, _, (Sum.elim_comp_inl_inr v).symm⟩
  funext x
  rw [vecMul_fromBlocks, omN, heis_elim, heis_elim, omN]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, vecMul_one, vecMul_zero, add_zero]
  rw [← mul_assoc, ← mul_assoc]
  congr 1
  apply psi_mul
  have e : x₀ ᵥ* b = b *ᵥ x₀ := by rw [← mulVec_transpose, hb.eq]
  have e2 : x₀ ⬝ᵥ b *ᵥ x = x ⬝ᵥ b *ᵥ x₀ := by rw [dotProduct_mulVec, e, dotProduct_comm]
  simp only [vecMul_neg, e, mulVec_add, dotProduct_add, add_dotProduct, dotProduct_neg, e2]
  linear_combination (-(x ⬝ᵥ b *ᵥ x₀)) * invOf_mul_self (2 : A)

theorem weilLevi_heisenberg (ψ : AddChar A Circle) (c : ℂ) (a a' : Matrix (Fin n) (Fin n) A) (ha : a' * a = 1)
    (Φ : (Fin n → A) → ℂ) (v : Fin n ⊕ Fin n → A) :
    omM c a (heis ψ v Φ) = heis ψ (v ᵥ* fromBlocks a' 0 0 aᵀ) (omM c a Φ) := by
  obtain ⟨x₀, y₀, rfl⟩ : ∃ x₀ y₀, v = Sum.elim x₀ y₀ := ⟨_, _, (Sum.elim_comp_inl_inr v).symm⟩
  funext x
  rw [vecMul_fromBlocks, omM, heis_elim, heis_elim, omM]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, vecMul_zero, add_zero, zero_add,
    vecMul_transpose, dotProduct_mulVec, add_vecMul, vecMul_vecMul, ha, vecMul_one]
  ring

theorem weilWeylElement_heisenberg [MeasurableSpace (Fin n → A)] [MeasurableAdd (Fin n → A)]
    (μ : Measure (Fin n → A)) [μ.IsAddRightInvariant] (ψ : AddChar A Circle) (γ₀ : ℂ)
    (Φ : (Fin n → A) → ℂ) (v : Fin n ⊕ Fin n → A) :
    omW μ ψ γ₀ (heis ψ v Φ) = heis ψ (v ᵥ* fromBlocks 0 (-1) 1 0) (omW μ ψ γ₀ Φ) := by
  obtain ⟨x₀, y₀, rfl⟩ : ∃ x₀ y₀, v = Sum.elim x₀ y₀ := ⟨_, _, (Sum.elim_comp_inl_inr v).symm⟩
  funext y
  rw [vecMul_fromBlocks, omW, heis_elim, omW, mul_left_comm]
  congr 1
  rw [← integral_const_mul]
  refine Eq.trans ?_ (integral_add_right_eq_self (μ := μ) _ x₀)
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [heis_elim, Sum.elim_comp_inl, Sum.elim_comp_inr, vecMul_one, vecMul_zero, add_zero,
    zero_add, vecMul_neg]
  rw [mul_right_comm, mul_left_comm, mul_comm (Φ _)]
  congr 1
  apply psi_mul
  simp only [dotProduct_add, add_dotProduct, dotProduct_neg, dotProduct_comm y x₀,
    dotProduct_comm y₀ x₀]
  linear_combination (x₀ ⬝ᵥ y₀) * invOf_mul_self (2 : A)
end CellEstimates
end
end
