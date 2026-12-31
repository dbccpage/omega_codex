import Gln.AutomorphicForms.GeneralLinear.Proofs.IwahoriForms.HeckeOperators.BlockProductIdentity
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.SupercuspidalType.IwahoriMatrices

open Matrix RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwahoriOperatorCommutation₃
open GeneralLinearForms.Proofs₂.TypeSubgroup

section alg
variable {K : Type} [Field K] {n : ℕ}

theorem sc_lo {i j : ℕ} (hij : i ≤ j) (τ : Kˣ) (γ : Blk n j → K) (p : Blk n j) :
    sc i τ γ p = (if p.1.1.val < i then (τ : K) else 1) * γ p := by
  have : ¬ p.1.2.val < i := by have := p.2.2; omega
  simp [sc, this]

theorem sc_hi {i j : ℕ} (hij : i ≤ j) (τ : Kˣ) (x : Blk n i → K) (p : Blk n i) :
    sc j τ x p = τ * x p * (if p.1.2.val < j then (↑τ⁻¹ : K) else 1) := by
  have : p.1.1.val < j := by have := p.2.1; omega
  simp [sc, this]

theorem sc_self {i : ℕ} (τ : Kˣ) (x : Blk n i → K) (p : Blk n i) : sc i τ x p = τ * x p := by
  rw [sc_lo le_rfl, if_pos p.2.1]

theorem blk_mul_blk_eq_zero_of_col_lt {i j : ℕ} (β : Blk n i → K) (γ : Blk n j → K) {a e : Fin n} (h : e.val < j) : (blk β * blk γ) a e = 0 := by
  rw [mul_apply]; exact Finset.sum_eq_zero fun c _ => by rw [blk_not γ (by omega), mul_zero]

theorem blk_mul_blk_eq_zero_of_le_row {i j : ℕ} (β : Blk n i → K) (γ : Blk n j → K) {a e : Fin n} (h : i ≤ a.val) : (blk β * blk γ) a e = 0 := by
  rw [mul_apply]; exact Finset.sum_eq_zero fun c _ => by rw [blk_not β (by omega), zero_mul]

theorem blockUnipotent_mul_congr {i j : ℕ} (β β' : Blk n i → K) (γ γ' : Blk n j → K) (h1 : ∀ p, p.1.2.val < j → β p = β' p)
    (h2 : ∀ p, i ≤ p.1.1.val → γ p = γ' p) : blk β * blk γ = blk β' * blk γ' := by
  ext a e; rw [mul_apply, mul_apply]; refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : c.val < j
  · by_cases h : a.val < i ∧ i ≤ c.val
    · rw [blk_of _ h, blk_of _ h, h1 _ hc]
      by_cases h' : c.val < j ∧ j ≤ e.val
      · rw [blk_of _ h', blk_of _ h', h2 _ h.2]
      · rw [blk_not _ h', blk_not _ h']
    · rw [blk_not _ h, blk_not _ h, zero_mul, zero_mul]
  · rw [blk_not γ (by omega), blk_not γ' (by omega), mul_zero, mul_zero]

theorem block_product_entry {i j : ℕ} (hij : i ≤ j) (τ : Kˣ) (β : Blk n i → K) (γ : Blk n j → K) {a e : Fin n} (ha : a.val < i) (he : j ≤ e.val) :
    Z i τ β γ a e = β ⟨(a, e), ha, hij.trans he⟩ + τ * γ ⟨(a, e), ha.trans_le hij, he⟩ + (blk β * blk (sc i τ γ)) a e := by
  unfold Z
  rw [Matrix.add_apply, Matrix.add_apply, blk_of _ (⟨ha, by omega⟩ : a.val < i ∧ i ≤ e.val),
    blk_of _ (⟨by omega, he⟩ : a.val < j ∧ j ≤ e.val), sc_lo hij, if_pos ha]

theorem digit_expansion_entry {i j : ℕ} (hij : i ≤ j) (τ : Kˣ) (β δ : Blk n i → K) (γ : Blk n j → K) {a e : Fin n} (ha : a.val < i) (he : j ≤ e.val) :
    (blk γ + blk (sc j τ (β + sc i τ δ))) a e =
      γ ⟨(a, e), ha.trans_le hij, he⟩ + τ * (β ⟨(a, e), ha, hij.trans he⟩ + τ * δ ⟨(a, e), ha, hij.trans he⟩) := by
  rw [Matrix.add_apply, blk_of _ (⟨ha, by omega⟩ : a.val < i ∧ i ≤ e.val),
    blk_of _ (⟨by omega, he⟩ : a.val < j ∧ j ≤ e.val), sc_hi hij, if_neg (by simpa using he), Pi.add_apply, sc_self, mul_one]
end alg

variable {K : Type} [NormedField K] [IsUltrametricDist K] {n : ℕ}

theorem norm_add_le_one_of_le_one₂ {x y : K} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x + y‖ ≤ 1 :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)

theorem norm_sub_le_one_of_le_one₂ {x y : K} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x - y‖ ≤ 1 := by
  rw [sub_eq_add_neg]; exact norm_add_le_one_of_le_one₂ hx (by rwa [norm_neg])

theorem integral_block_of_forall_norm_le_one {i : ℕ} {x : Blk n i → K} (h : ∀ p, ‖x p‖ ≤ 1) : IsIntegralMatrix₁₄ (blk x) := fun a e => by
  by_cases h' : a.val < i ∧ i ≤ e.val
  · rw [blk_of _ h']; exact h _
  · rw [blk_not _ h']; simp

theorem integral_blockProduct_of_norm_le_one {i j : ℕ} (hij : i ≤ j) (τ : Kˣ) (hτ : ‖(τ : K)‖ ≤ 1) {β : Blk n i → K} {γ : Blk n j → K}
    (hβ : ∀ p, ‖β p‖ ≤ 1) (hγ : ∀ p, ‖γ p‖ ≤ 1) : IsIntegralMatrix₁₄ (Z i τ β γ) := by
  have h2 : IsIntegralMatrix₁₄ (blk (sc i τ γ)) := integral_block_of_forall_norm_le_one fun p => by
    rw [sc_lo hij, norm_mul]
    refine mul_le_one₀ ?_ (norm_nonneg _) (hγ p)
    split_ifs
    · exact hτ
    · simp
  intro a e
  exact norm_add_le_one_of_le_one₂ (norm_add_le_one_of_le_one₂ (integral_block_of_forall_norm_le_one hβ a e) (h2 a e)) (isIntegralMatrix_mul (integral_block_of_forall_norm_le_one hβ) h2 a e)

theorem scal {ρ : Type} (r : ρ → K) (ex : ∀ x : K, ‖x‖ ≤ 1 → ∃ o, ‖x - r o‖ < 1) (τ : Kˣ)
    (hs : ∀ x : K, ‖x‖ < 1 → ‖x‖ ≤ ‖(τ : K)‖) (z : K) (hz : ‖z‖ ≤ 1) :
    ∃ x y d, ‖d‖ ≤ 1 ∧ z = r x + τ * (r y + τ * d) := by
  have hτ0 : (0 : ℝ) < ‖(τ : K)‖ := norm_pos_iff.2 τ.ne_zero
  have dv : ∀ w : K, ‖w‖ < 1 → ‖w / τ‖ ≤ 1 := fun w hw => by
    rw [norm_div]; exact div_le_one_of_le₀ (hs w hw) hτ0.le
  obtain ⟨x, hx⟩ := ex z hz
  obtain ⟨y, hy⟩ := ex _ (dv _ hx)
  refine ⟨x, y, _, dv _ hy, ?_⟩
  have := τ.ne_zero
  field_simp; ring

end GeneralLinearForms.Proofs₂.IwahoriOperatorCommutation₃
