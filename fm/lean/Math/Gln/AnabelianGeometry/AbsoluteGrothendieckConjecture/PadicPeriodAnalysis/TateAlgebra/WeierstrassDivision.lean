import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.TateAlgebra.PolynomialDivision

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.TateAlgebraProperties₂ MvPowerSeries Filter Topology

noncomputable section

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]

def truncDegreeLe (s : ℕ) (g : MvPowerSeries (Fin 1) F) : MvPowerSeries (Fin 1) F :=
  fun t => if t 0 ≤ s then coeff t g else 0

def truncDegreeLt (N : ℕ) (f : MvPowerSeries (Fin 1) F) : MvPowerSeries (Fin 1) F :=
  fun t => if t 0 < N then coeff t f else 0

theorem coeff_truncDegreeLe (s : ℕ) (g : MvPowerSeries (Fin 1) F) (t : Fin 1 →₀ ℕ) :
    coeff t (truncDegreeLe s g) = if t 0 ≤ s then coeff t g else 0 := rfl

theorem coeff_truncDegreeLt (N : ℕ) (f : MvPowerSeries (Fin 1) F) (t : Fin 1 →₀ ℕ) :
    coeff t (truncDegreeLt N f) = if t 0 < N then coeff t f else 0 := rfl

theorem weierstrass_division_one_step {s : ℕ} {g : MvPowerSeries (Fin 1) F} {δ : ℝ}
    (hg : g ∈ polyradiusTateAlgebra F 1 (fun _ => 1)) (hg1 : coeff (Finsupp.single 0 s) g = 1)
    (hgb : ∀ t, ‖coeff t g‖ ≤ 1) (hgδ : ∀ t : Fin 1 →₀ ℕ, s < t 0 → ‖coeff t g‖ ≤ δ)
    (hδ0 : 0 < δ) {f : MvPowerSeries (Fin 1) F} (hf : f ∈ polyradiusTateAlgebra F 1 (fun _ => 1))
    {b : ℝ} (hb : 0 ≤ b) (hfb : ∀ t, ‖coeff t f‖ ≤ b) :
    ∃ x : MvPowerSeries (Fin 1) F × MvPowerSeries (Fin 1) F × MvPowerSeries (Fin 1) F,
      x.1 ∈ polyradiusTateAlgebra F 1 (fun _ => 1) ∧ x.2.1 ∈ polyradiusTateAlgebra F 1 (fun _ => 1) ∧
      x.2.2 ∈ polyradiusTateAlgebra F 1 (fun _ => 1) ∧ (∀ t : Fin 1 →₀ ℕ, s ≤ t 0 → coeff t x.2.1 = 0) ∧
      (∀ t, ‖coeff t x.1‖ ≤ b) ∧ (∀ t, ‖coeff t x.2.1‖ ≤ b) ∧
      (∀ t, ‖coeff t x.2.2‖ ≤ b * δ) ∧ f = x.1 * g + x.2.1 + x.2.2 := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ t : Fin 1 →₀ ℕ, N ≤ t 0 → ‖coeff t f‖ ≤ b * δ := by
    rcases hb.eq_or_lt with hb0 | hb0
    · refine ⟨0, fun t _ => ?_⟩
      rw [← hb0, zero_mul]; simpa [← hb0] using hfb t
    · obtain ⟨N, hN⟩ := exists_norm_coeff_lt_of_mem_tateAlgebra hf (mul_pos hb0 hδ0)
      exact ⟨N, fun t ht => (hN t ht).le⟩
  set P := truncDegreeLe s g with hPdef
  have hP1 : coeff (Finsupp.single 0 s) P = 1 := by
    rw [coeff_truncDegreeLe, if_pos (by simp), hg1]
  have hPhi : ∀ t : Fin 1 →₀ ℕ, s < t 0 → coeff t P = 0 := fun t ht => by
    rw [coeff_truncDegreeLe, if_neg (by omega)]
  have hPb : ∀ t, ‖coeff t P‖ ≤ 1 := fun t => by
    rw [coeff_truncDegreeLe]; split_ifs
    · exact hgb t
    · simp
  set φ := truncDegreeLt N f with hφdef
  have hφN : ∀ t : Fin 1 →₀ ℕ, N ≤ t 0 → coeff t φ = 0 := fun t ht => by
    rw [coeff_truncDegreeLt, if_neg (by omega)]
  have hφb : ∀ t, ‖coeff t φ‖ ≤ b := fun t => by
    rw [coeff_truncDegreeLt]; split_ifs
    · exact hfb t
    · simpa using hb
  obtain ⟨q, r, hqN, hrs, hqb, hrb, hqr⟩ := exists_polynomial_division_norm_le s P hP1 hPhi hPb N φ b hb hφN hφb
  set H := g - P with hHdef
  have hHb : ∀ t, ‖coeff t H‖ ≤ δ := fun t => by
    rw [hHdef, map_sub, coeff_truncDegreeLe]
    split_ifs with h
    · simpa using hδ0.le
    · simpa using hgδ t (by omega)
  set τ := f - φ with hτdef
  have hτb : ∀ t, ‖coeff t τ‖ ≤ b * δ := fun t => by
    rw [hτdef, map_sub, coeff_truncDegreeLt]
    split_ifs with h
    · simpa using mul_nonneg hb hδ0.le
    · simpa using hN t (by omega)
  have hqT : q ∈ polyradiusTateAlgebra F 1 (fun _ => 1) := restr_of_low hqN
  have hrT : r ∈ polyradiusTateAlgebra F 1 (fun _ => 1) := restr_of_low hrs
  have hPT : P ∈ polyradiusTateAlgebra F 1 (fun _ => 1) := restr_of_low (N := s + 1)
    fun t ht => hPhi t (by omega)
  have hφT : φ ∈ polyradiusTateAlgebra F 1 (fun _ => 1) := restr_of_low hφN
  have hHT : H ∈ polyradiusTateAlgebra F 1 (fun _ => 1) := sub_mem hg hPT
  have hτT : τ ∈ polyradiusTateAlgebra F 1 (fun _ => 1) := sub_mem hf hφT
  have hqHb : ∀ t, ‖coeff t (q * H)‖ ≤ b * δ := fun t => by
    classical
    rw [MvPowerSeries.coeff_mul]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hb hδ0.le)
      fun p _ => ?_
    rw [norm_mul]
    exact mul_le_mul (hqb _) (hHb _) (norm_nonneg _) hb
  refine ⟨(q, r, τ - q * H), hqT, hrT, sub_mem hτT (mul_mem hqT hHT), hrs, hqb, hrb,
    fun t => ?_, ?_⟩
  · rw [map_sub]
    exact (ultrametric_norm_sub_le_max₆ _ _).trans (max_le (hτb t) (hqHb t))
  · simp only
    rw [hτdef, hHdef, hqr]
    ring

def isWeierstrassDivisionStep (s : ℕ) (g : MvPowerSeries (Fin 1) F) (c c' : ℝ) (φ : MvPowerSeries (Fin 1) F)
    (x : MvPowerSeries (Fin 1) F × MvPowerSeries (Fin 1) F × MvPowerSeries (Fin 1) F) : Prop :=
  x.1 ∈ polyradiusTateAlgebra F 1 (fun _ => 1) ∧ x.2.1 ∈ polyradiusTateAlgebra F 1 (fun _ => 1) ∧
    x.2.2 ∈ polyradiusTateAlgebra F 1 (fun _ => 1) ∧ (∀ t : Fin 1 →₀ ℕ, s ≤ t 0 → coeff t x.2.1 = 0) ∧
    (∀ t, ‖coeff t x.1‖ ≤ c) ∧ (∀ t, ‖coeff t x.2.1‖ ≤ c) ∧ (∀ t, ‖coeff t x.2.2‖ ≤ c') ∧
    φ = x.1 * g + x.2.1 + x.2.2

open Classical in
def chosenDivisionStep (s : ℕ) (g : MvPowerSeries (Fin 1) F) (b δ : ℝ) (k : ℕ)
    (φ : MvPowerSeries (Fin 1) F) :
    MvPowerSeries (Fin 1) F × MvPowerSeries (Fin 1) F × MvPowerSeries (Fin 1) F :=
  if h : ∃ x, isWeierstrassDivisionStep s g (b * δ ^ k) (b * δ ^ (k + 1)) φ x then h.choose else 0

def divisionErrorSeq (s : ℕ) (g : MvPowerSeries (Fin 1) F) (b δ : ℝ) (f : MvPowerSeries (Fin 1) F) :
    ℕ → MvPowerSeries (Fin 1) F
  | 0 => f
  | k + 1 => (chosenDivisionStep s g b δ k (divisionErrorSeq s g b δ f k)).2.2

theorem divisionErrorSeq_good {s : ℕ} {g : MvPowerSeries (Fin 1) F} {δ : ℝ}
    (hg : g ∈ polyradiusTateAlgebra F 1 (fun _ => 1)) (hg1 : coeff (Finsupp.single 0 s) g = 1)
    (hgb : ∀ t, ‖coeff t g‖ ≤ 1) (hgδ : ∀ t : Fin 1 →₀ ℕ, s < t 0 → ‖coeff t g‖ ≤ δ)
    (hδ0 : 0 < δ) {f : MvPowerSeries (Fin 1) F} (hf : f ∈ polyradiusTateAlgebra F 1 (fun _ => 1))
    {b : ℝ} (hb : 0 ≤ b) (hfb : ∀ t, ‖coeff t f‖ ≤ b) (k : ℕ) :
    (divisionErrorSeq s g b δ f k ∈ polyradiusTateAlgebra F 1 (fun _ => 1) ∧
      ∀ t, ‖coeff t (divisionErrorSeq s g b δ f k)‖ ≤ b * δ ^ k) ∧
    isWeierstrassDivisionStep s g (b * δ ^ k) (b * δ ^ (k + 1)) (divisionErrorSeq s g b δ f k)
      (chosenDivisionStep s g b δ k (divisionErrorSeq s g b δ f k)) := by
  have hex : ∀ k, (divisionErrorSeq s g b δ f k ∈ polyradiusTateAlgebra F 1 (fun _ => 1) ∧
      ∀ t, ‖coeff t (divisionErrorSeq s g b δ f k)‖ ≤ b * δ ^ k) →
      ∃ x, isWeierstrassDivisionStep s g (b * δ ^ k) (b * δ ^ (k + 1)) (divisionErrorSeq s g b δ f k) x := by
    intro k hk
    obtain ⟨x, hx⟩ := weierstrass_division_one_step hg hg1 hgb hgδ hδ0 hk.1
      (mul_nonneg hb (pow_nonneg hδ0.le k)) hk.2
    refine ⟨x, ?_⟩
    rw [pow_succ, ← mul_assoc]
    exact hx
  have hgood : ∀ k, (divisionErrorSeq s g b δ f k ∈ polyradiusTateAlgebra F 1 (fun _ => 1) ∧
      ∀ t, ‖coeff t (divisionErrorSeq s g b δ f k)‖ ≤ b * δ ^ k) →
      isWeierstrassDivisionStep s g (b * δ ^ k) (b * δ ^ (k + 1)) (divisionErrorSeq s g b δ f k)
        (chosenDivisionStep s g b δ k (divisionErrorSeq s g b δ f k)) := by
    intro k hk
    have h := hex k hk
    rw [chosenDivisionStep, dif_pos h]
    exact h.choose_spec
  have hinv : ∀ k, divisionErrorSeq s g b δ f k ∈ polyradiusTateAlgebra F 1 (fun _ => 1) ∧
      ∀ t, ‖coeff t (divisionErrorSeq s g b δ f k)‖ ≤ b * δ ^ k := by
    intro k
    induction k with
    | zero => exact ⟨hf, fun t => by simp only [divisionErrorSeq, pow_zero, mul_one]; exact hfb t⟩
    | succ k ih =>
      have h := hgood k ih
      exact ⟨h.2.2.1, h.2.2.2.2.2.2.1⟩
  exact ⟨hinv k, hgood k (hinv k)⟩

theorem div_normalised [CompleteSpace F] {s : ℕ} {g : MvPowerSeries (Fin 1) F} {δ : ℝ}
    (hg : g ∈ polyradiusTateAlgebra F 1 (fun _ => 1)) (hg1 : coeff (Finsupp.single 0 s) g = 1)
    (hgb : ∀ t, ‖coeff t g‖ ≤ 1) (hgδ : ∀ t : Fin 1 →₀ ℕ, s < t 0 → ‖coeff t g‖ ≤ δ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) {f : MvPowerSeries (Fin 1) F}
    (hf : f ∈ polyradiusTateAlgebra F 1 (fun _ => 1)) :
    ∃ q ∈ polyradiusTateAlgebra F 1 (fun _ => 1), ∃ r ∈ polyradiusTateAlgebra F 1 (fun _ => 1),
      (∀ t : Fin 1 →₀ ℕ, s ≤ t 0 → coeff t r = 0) ∧ f = q * g + r := by
  set b := polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) f
  have hb : 0 ≤ b := polyradiusGaussNorm_nonneg _ f
  have hfb : ∀ t, ‖coeff t f‖ ≤ b := fun t => by
    simpa [fin_one_prod_one_pow] using norm_coeff_mul_le_polyradiusGaussNorm hf t
  have G := divisionErrorSeq_good hg hg1 hgb hgδ hδ0 hf hb hfb
  set S := divisionErrorSeq s g b δ f with hS
  set Q : ℕ → MvPowerSeries (Fin 1) F := fun k => (chosenDivisionStep s g b δ k (S k)).1 with hQ
  set R : ℕ → MvPowerSeries (Fin 1) F := fun k => (chosenDivisionStep s g b δ k (S k)).2.1 with hR
  have hQb : ∀ k t, ‖coeff t (Q k)‖ ≤ b * δ ^ k := fun k => (G k).2.2.2.2.2.1
  have hRb : ∀ k t, ‖coeff t (R k)‖ ≤ b * δ ^ k := fun k => (G k).2.2.2.2.2.2.1
  refine ⟨coeffwiseTsum Q, coeffwiseTsum_mem hb hδ0.le hδ1 hQb (fun k => (G k).2.1),
    coeffwiseTsum R, coeffwiseTsum_mem hb hδ0.le hδ1 hRb (fun k => (G k).2.2.1), fun t ht => ?_, ?_⟩
  · rw [coeff_coeffwiseTsum]
    have : ∀ k, coeff t (R k) = 0 := fun k => (G k).2.2.2.2.1 t ht
    simp [this]
  · ext t
    have hsum : HasSum (fun k => coeff t (Q k * g + R k))
        (coeff t (coeffwiseTsum Q * g + coeffwiseTsum R)) := by
      simp only [map_add]
      exact (hasSum_coeff_mul_right (coeffwiseTsum_hasSum hδ0.le hδ1 hQb) t).add
        (coeffwiseTsum_hasSum hδ0.le hδ1 hRb t)
    have hfun : (fun k => coeff t (Q k * g + R k)) =
        fun k => coeff t (S k) - coeff t (S (k + 1)) := by
      funext k
      have e : S k = Q k * g + R k + S (k + 1) := (G k).2.2.2.2.2.2.2.2
      rw [e]
      simp only [map_add, add_sub_cancel_right]
    rw [hfun] at hsum
    have hlim : Tendsto (fun k => coeff t (S k)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k => (G k).1.2 t) ?_
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hδ0.le hδ1).const_mul b
    exact (eq_of_hasSum_telescope hsum hlim).symm

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm
