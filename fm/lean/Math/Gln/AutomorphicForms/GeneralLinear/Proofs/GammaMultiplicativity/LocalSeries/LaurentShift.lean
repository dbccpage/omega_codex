import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.ZariskiDensityLaurent
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.LaurentExpansion.DeterminantUnit

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalSizeInequality
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.Proofs₂.TorusLaurentExpansion

theorem exponent_lower_bound (m : ℕ) (C : ℕ) (L : Fin (m + 1) → ℤ) (h0 : L (Fin.last m) = 0)
    (h : ∀ i j : Fin (m + 1), i.val + 1 = j.val → -(C : ℤ) ≤ L i - L j) (a : Fin (m + 1)) : -((m * C : ℕ) : ℤ) ≤ L a := by
  have key : ∀ t : ℕ, ∀ a : Fin (m + 1), a.val + t = m → -((t * C : ℕ) : ℤ) ≤ L a := by
    intro t
    induction t with
    | zero =>
      intro a ha
      have : a = Fin.last m := Fin.ext (by simpa using ha)
      rw [this, h0]; simp
    | succ t ih =>
      intro a ha
      have h1 := ih ⟨a.val + 1, by omega⟩ (by simp only []; omega)
      have h2 := h a ⟨a.val + 1, by omega⟩ rfl
      push_cast at h1 ⊢
      linarith
  have h1 := key (m - a.val) a (by have := a.2; omega)
  have h2 : ((m - a.val) * C : ℕ) ≤ m * C := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have h3 : (((m - a.val) * C : ℕ) : ℤ) ≤ ((m * C : ℕ) : ℤ) := by exact_mod_cast h2
  linarith

theorem upb {m : ℕ} (D : ℕ) (l : Fin m → ℤ) (h : ∀ i, -(D : ℤ) ≤ l i) (i : Fin m) : l i ≤ ∑ i, l i + ((m * D : ℕ) : ℤ) := by
  have h1 := Finset.single_le_sum (f := fun i => l i + D) (fun i _ => by linarith [h i]) (Finset.mem_univ i)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at h1
  simp only [nsmul_eq_mul] at h1
  push_cast
  have : (0 : ℤ) ≤ D := Int.natCast_nonneg _
  linarith

theorem neg_mul_le_sum_of_neg_le {m : ℕ} (D : ℕ) (l : Fin m → ℤ) (h : ∀ i, -(D : ℤ) ≤ l i) : -((m * D : ℕ) : ℤ) ≤ ∑ i, l i := by
  have h1 := Finset.card_nsmul_le_sum Finset.univ l (-(D : ℤ)) fun i _ => h i
  rw [Finset.card_univ, Fintype.card_fin] at h1
  simp only [nsmul_eq_mul] at h1
  push_cast
  linarith

theorem rho_le {m : ℕ} (N : ℕ) (l : Fin m → ℤ) (h : ∀ i, |l i| ≤ N) : twoRhoPairing l ≤ ((m * m * N : ℕ) : ℤ) := by
  unfold twoRhoPairing
  have h1 : ∀ i ∈ (Finset.univ : Finset (Fin m)), ((m : ℤ) - 1 - 2 * i.val) * l i ≤ (m : ℤ) * N := by
    intro i _
    have a1 : |(m : ℤ) - 1 - 2 * i.val| ≤ m := by
      have := i.2
      rw [abs_le]; constructor <;> omega
    calc ((m : ℤ) - 1 - 2 * i.val) * l i ≤ |((m : ℤ) - 1 - 2 * i.val) * l i| := le_abs_self _
      _ = |(m : ℤ) - 1 - 2 * i.val| * |l i| := abs_mul _ _
      _ ≤ (m : ℤ) * N := mul_le_mul a1 (h i) (abs_nonneg _) (Int.natCast_nonneg _)
  have h2 := Finset.sum_le_card_nsmul _ _ _ h1
  rw [Finset.card_univ, Fintype.card_fin] at h2
  simp only [nsmul_eq_mul] at h2
  push_cast
  linarith

theorem fs_bound {α : Type} (T : α → ℂ) (s : Finset α) (hs : ∀ a, T a ≠ 0 → a ∈ s) (M : ℝ) (hM : ∀ a ∈ s, ‖T a‖ ≤ M) :
    ‖∑ᶠ a, T a‖ ≤ s.card * M := by
  rw [finsum_eq_sum_of_support_subset T (s := s) fun a ha => Finset.mem_coe.2 (hs a ha)]
  have := norm_sum_le_of_le s hM
  rwa [Finset.sum_const, nsmul_eq_mul] at this

theorem box_card (m D ν : ℕ) : (Fintype.piFinset fun _ : Fin m => Finset.Icc (-(D : ℤ)) ν).card = (ν + D + 1) ^ m := by
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
  congr 1
  omega

theorem geo (a : ℕ → ℂ) (A B : ℝ) (hB : 0 < B) (h : ∀ ν, ‖a ν‖ ≤ A * B ^ ν) (x : ℂ) (hx : ‖x‖ < 1 / B) : Summable fun ν => a ν * x ^ ν := by
  have h1 : B * ‖x‖ < 1 := by rw [lt_div_iff₀ hB] at hx; linarith
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (mul_nonneg hB.le (norm_nonneg _)) h1).mul_left A) fun ν => ?_
  rw [norm_mul, norm_pow, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h ν) (pow_nonneg (norm_nonneg _) _)

theorem shift (a : ℤ → ℂ) (K : ℕ) (h : ∀ j : ℤ, j < -(K : ℤ) → a j = 0) (x : ℂ) (hx : x ≠ 0) :
    ∑' j : ℤ, a j * x ^ j = (x ^ K)⁻¹ * ∑' ν : ℕ, a ((ν : ℤ) - K) * x ^ ν := by
  have hi : Function.Injective fun ν : ℕ => (ν : ℤ) - K := fun a b e => by simpa using e
  rw [← hi.tsum_eq (f := fun j : ℤ => a j * x ^ j), ← tsum_mul_left]
  · congr 1
    funext ν
    rw [zpow_sub₀ hx, zpow_natCast, zpow_natCast]
    field_simp
  · intro j hj
    by_contra hn
    apply hj
    have : j < -(K : ℤ) := by
      by_contra h2
      exact hn ⟨(j + K).toNat, by simp only []; omega⟩
    show a j * x ^ j = 0
    rw [h j this, zero_mul]

end GeneralLinearForms.Proofs₂.LocalSizeInequality
