import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.TestVector.ModulusProducts

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeckeFiniteTranslates
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.Proofs₂.TestVectorExistence

variable {Γ X : Type} [Group Γ] [Group X]

def op (ρ : Γ →* X) (μ : Γ →₀ ℂ) (F : X → ℂ) (g : X) : ℂ := μ.sum fun x c => c * F (g * ρ x)
def mass (μ : Γ →₀ ℂ) : ℝ := μ.sum fun _ c => ‖c‖

theorem op_single (ρ : Γ →* X) (y : Γ) (c : ℂ) (F : X → ℂ) (g : X) : op ρ (Finsupp.single y c) F g = c * F (g * ρ y) := by
  unfold op; rw [Finsupp.sum_single_index]; simp

theorem op_finset_sum₂ {ι : Type} (ρ : Γ →* X) (s : Finset ι) (f : ι → Γ →₀ ℂ) (F : X → ℂ) (g : X) : op ρ (∑ i ∈ s, f i) F g = ∑ i ∈ s, op ρ (f i) F g := by
  unfold op
  exact (Finsupp.sum_finsetSum_index (fun _ => by simp) (fun _ _ _ => by ring)).symm

theorem op_convolution (ρ : Γ →* X) (μ μ' : Γ →₀ ℂ) (F : X → ℂ) : op ρ (cv μ μ') F = op ρ μ (op ρ μ' F) := by
  funext g
  unfold cv
  rw [Finsupp.sum, op_finset_sum₂, show op ρ μ (op ρ μ' F) g = ∑ y ∈ μ.support, μ y * op ρ μ' F (g * ρ y) from rfl]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finsupp.sum, op_finset_sum₂, show op ρ μ' F (g * ρ y) = ∑ y' ∈ μ'.support, μ' y' * F (g * ρ y * ρ y') from rfl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y' _ => ?_
  rw [op_single, map_mul, mul_assoc g]; ring

theorem mass_nonneg (μ : Γ →₀ ℂ) : 0 ≤ mass μ := Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem mass_single (y : Γ) (c : ℂ) : mass (Finsupp.single y c) = ‖c‖ := by
  unfold mass; rw [Finsupp.sum_single_index]; simp

theorem mass_eq (μ : Γ →₀ ℂ) (s : Finset Γ) (h : μ.support ⊆ s) : mass μ = ∑ x ∈ s, ‖μ x‖ :=
  Finsupp.sum_of_support_subset μ h _ fun _ _ => norm_zero

theorem mass_add (μ μ' : Γ →₀ ℂ) : mass (μ + μ') ≤ mass μ + mass μ' := by
  rw [mass_eq (μ + μ') (μ.support ∪ μ'.support) Finsupp.support_add, mass_eq μ _ Finset.subset_union_left,
    mass_eq μ' _ Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun x _ => norm_add_le _ _

theorem mass_zero : mass (0 : Γ →₀ ℂ) = 0 := by simp [mass]

theorem mass_finset_sum_le {ι : Type} (s : Finset ι) (f : ι → Γ →₀ ℂ) : mass (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mass (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [mass_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact (mass_add _ _).trans (add_le_add_right ih _ |>.trans le_rfl)

theorem mass_convolution_le (μ μ' : Γ →₀ ℂ) : mass (cv μ μ') ≤ mass μ * mass μ' := by
  unfold cv
  rw [Finsupp.sum]
  refine (mass_finset_sum_le _ _).trans ?_
  rw [show mass μ = ∑ y ∈ μ.support, ‖μ y‖ from rfl, Finset.sum_mul]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [Finsupp.sum]
  refine (mass_finset_sum_le _ _).trans ?_
  rw [show mass μ' = ∑ y ∈ μ'.support, ‖μ' y‖ from rfl, Finset.mul_sum]
  exact Finset.sum_le_sum fun y' _ => by rw [mass_single, norm_mul]

theorem gen (ρ : Γ →* X) (K : Set (X → ℂ)) (e : ℕ → (X → ℂ) → X → ℂ) (m : ℕ) (ν : ℕ → Γ →₀ ℂ) (D : ℕ → Γ → Prop)
    (hK : ∀ i, i < m → ∀ F ∈ K, e (i + 1) F ∈ K ∧ e (i + 1) F = op ρ (ν (i + 1)) F)
    (hsum : ∀ (n : ℕ) (c : Fin n → ℂ) (F : Fin n → X → ℂ), (∀ i, F i ∈ K) → (fun g => ∑ i, c i * F i g) ∈ K)
    (hD1 : D 0 1) (hDm : ∀ i j x y, D i x → D j y → D (i + j) (x * y)) (hν : ∀ i, i < m → ∀ x ∈ (ν (i + 1)).support, D (i + 1) x)
    (C : ℝ) (hC1 : 1 ≤ C) (hm : ∑ i ∈ Finset.range m, mass (ν (i + 1)) ≤ C) (j : ℕ) :
    ∃ μ : Γ →₀ ℂ, (∀ x ∈ μ.support, D j x) ∧ mass μ ≤ C ^ j ∧ ∀ F ∈ K, hp e m j F ∈ K ∧ hp e m j F = op ρ μ F := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    cases j with
    | zero =>
      refine ⟨Finsupp.single 1 1, fun x hx => ?_, by rw [mass_single]; simp, fun F hF => ?_⟩
      · have : x = 1 := by simpa using Finsupp.support_single_subset hx
        exact this ▸ hD1
      · rw [hp]; exact ⟨hF, by funext g; rw [op_single, map_one, mul_one, one_mul]⟩
    | succ j =>
      choose! M hM1 hM2 hM3 using ih
      have lt : ∀ i : Fin (j + 1), j - i.val < j + 1 := fun i => by omega
      refine ⟨∑ i : Fin (j + 1), if i.val < m then cv (Finsupp.single 1 ((-1) ^ i.val)) (cv (ν (i.val + 1)) (M (j - i.val))) else 0, fun x hx => ?_, ?_, fun F hF => ?_⟩
      · have h1 := Finsupp.support_finsetSum hx
        rw [Finset.mem_biUnion] at h1
        obtain ⟨i, _, h1⟩ := h1
        by_cases hi : i.val < m
        · rw [if_pos hi] at h1
          obtain ⟨a, ha, b, hb, rfl⟩ := mem_support_convolution h1
          obtain ⟨c, hc, d, hd, rfl⟩ := mem_support_convolution hb
          have : a = 1 := by simpa using Finsupp.support_single_subset ha
          rw [this, one_mul]
          have := hDm _ _ _ _ (hν i.val hi c hc) (hM1 _ (lt i) d hd)
          rwa [show i.val + 1 + (j - i.val) = j + 1 by have := i.isLt; omega] at this
        · rw [if_neg hi] at h1; simp at h1
      · refine (mass_finset_sum_le _ _).trans ?_
        have C0 : 0 ≤ C := zero_le_one.trans hC1
        have b1 : ∀ i : Fin (j + 1), mass (if i.val < m then cv (Finsupp.single 1 ((-1) ^ i.val)) (cv (ν (i.val + 1)) (M (j - i.val))) else 0) ≤
            (if i.val < m then mass (ν (i.val + 1)) else 0) * C ^ j := fun i => by
          by_cases hi : i.val < m
          · rw [if_pos hi, if_pos hi]
            refine (mass_convolution_le _ _).trans ?_
            rw [mass_single, norm_pow, norm_neg, norm_one, one_pow, one_mul]
            refine (mass_convolution_le _ _).trans (mul_le_mul_of_nonneg_left ((hM2 _ (lt i)).trans (pow_le_pow_right₀ hC1 (Nat.sub_le _ _))) (mass_nonneg _))
          · rw [if_neg hi, if_neg hi, mass_zero, zero_mul]
        refine (Finset.sum_le_sum fun i _ => b1 i).trans ?_
        rw [← Finset.sum_mul, pow_succ, mul_comm (C ^ j)]
        refine mul_le_mul_of_nonneg_right (le_trans ?_ hm) (pow_nonneg C0 j)
        rw [Fin.sum_univ_eq_sum_range (fun i => if i < m then mass (ν (i + 1)) else 0) (j + 1), ← Finset.sum_filter]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun _ _ _ => mass_nonneg _
        exact Finset.mem_range.2 (Finset.mem_filter.1 hi).2
      · have e1 : hp e m (j + 1) F = fun g => ∑ i : Fin (j + 1), (if i.val < m then (-1) ^ i.val else 0) *
            (if i.val < m then e (i.val + 1) (hp e m (j - i.val) F) else F) g := by
          rw [hp]; funext g
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs <;> simp
        refine ⟨?_, ?_⟩
        · rw [e1]
          refine hsum _ _ _ fun i => ?_
          by_cases hi : i.val < m
          · rw [if_pos hi]; exact (hK i.val hi _ (hM3 _ (lt i) F hF).1).1
          · rw [if_neg hi]; exact hF
        · rw [hp]; funext g
          rw [op_finset_sum₂]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : i.val < m
          · rw [if_pos hi, if_pos hi, op_convolution, op_single, map_one, mul_one, op_convolution, ← (hM3 _ (lt i) F hF).2, ← (hK i.val hi _ (hM3 _ (lt i) F hF).1).2]
          · rw [if_neg hi, if_neg hi]; simp [op]

end GeneralLinearForms.Proofs₂.HeckeFiniteTranslates
