import Mathlib
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.AdditiveCharacterCongruences.RiemannRochLargeDegree

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem LSp_mono {D D' : B.HDiv ka K} (h : D ≤ D') : B.LSp D ≤ B.LSp D' := by
  intro f hf
  rw [mem_LSp_iff_inL₂] at hf ⊢
  intro V t ht
  have hV := Finsupp.le_def.1 h V
  exact (hf V t ht).trans (zpow_le_zpow_right_of_le_one₀
    (zero_lt_iff.2 (B.Voc_unif_ne_zero V ht)) ht.1.le (by omega))

theorem pow_mem_LSp_smul {D : B.HDiv ka K} {b : K} (hb : b ∈ B.LSp D) (k : ℕ) :
    b ^ k ∈ B.LSp (k • D) := by
  rw [mem_LSp_iff_inL₂] at hb ⊢
  intro V t ht
  rw [map_pow]
  calc V.1.valuation b ^ k ≤ (V.1.valuation t ^ (-(D V))) ^ k :=
        pow_le_pow_left₀ zero_le (hb V t ht) k
    _ = V.1.valuation t ^ (-((k • D) V)) := by
        rw [← zpow_natCast, ← zpow_mul, Finsupp.smul_apply, nsmul_eq_mul]
        congr 1
        ring

theorem divisor_single_le_single (x : B.HPlace ka K) {a b : ℤ} (h : a ≤ b) :
    (Finsupp.single x a : B.HDiv ka K) ≤ Finsupp.single x b := by
  rw [Finsupp.le_def]
  intro V
  rw [Finsupp.single_apply, Finsupp.single_apply]
  split_ifs <;> omega

theorem nsmul_single (x : B.HPlace ka K) (k M : ℕ) :
    k • (Finsupp.single x (M : ℤ) : B.HDiv ka K) = Finsupp.single x ((k * M : ℕ) : ℤ) := by
  rw [Finsupp.smul_single, nsmul_eq_mul]
  push_cast
  rfl

theorem sum_single_apply_eq_one_of_injective {n : ℕ} (xs : Fin n → B.HPlace ka K) (hinj : Function.Injective xs) (k : Fin n) :
    (∑ j, (Finsupp.single (xs j) (1 : ℤ) : B.HDiv ka K)) (xs k) = 1 := by
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    rw [Finsupp.single_apply, if_neg (fun h => hj (hinj h))]
  · simp

theorem single_le_sum_single_place {n : ℕ} (xs : Fin n → B.HPlace ka K) (i : Fin n) :
    (Finsupp.single (xs i) (1 : ℤ) : B.HDiv ka K) ≤ ∑ j, Finsupp.single (xs j) (1 : ℤ) := by
  rw [Finsupp.le_def]
  intro V
  rw [Finsupp.finsetSum_apply]
  exact Finset.single_le_sum (f := fun j => (Finsupp.single (xs j) (1 : ℤ) : B.HDiv ka K) V)
    (fun j _ => by rw [Finsupp.single_apply]; split_ifs <;> omega) (Finset.mem_univ i)

theorem exists_unit_at_place_vanishing_at_others [Finite ka] {g : ℤ} {K0 : B.HDiv ka K} {om : (B.HPlace ka K → K) →ₗ[ka] ka}
    (hW : WeilDifferentialData ka K g K0 om) (hb : FunctionFieldBasicProperties ka K) {x0 : B.HPlace ka K} (hx0 : x0.deg = 1) {n : ℕ}
    (xs : Fin n → B.HPlace ka K) (hinj : Function.Injective xs) (hne : ∀ i, xs i ≠ x0) :
    ∃ M : ℕ, 2 * g - 2 < (M : ℤ) ∧ ∀ i, ∃ b : K, b ∈ B.LSp (Finsupp.single x0 (M : ℤ)) ∧
      (xs i).1.valuation b = 1 ∧ ∀ j, j ≠ i → (xs j).1.valuation b < 1 := by
  set T : B.HDiv ka K := ∑ j, Finsupp.single (xs j) (1 : ℤ) with hTdef
  have hT0 : 0 ≤ T.deg := by
    rw [hTdef, divisor_deg_sum₂]
    exact Finset.sum_nonneg (fun j _ => by rw [divisor_deg_single₄]; positivity)
  refine ⟨(2 * g - 2 + T.deg + 1).toNat, by omega, fun i => ?_⟩
  set M : ℕ := (2 * g - 2 + T.deg + 1).toNat with hM
  have hM' : 2 * g - 2 + T.deg + 1 ≤ (M : ℤ) := Int.self_le_toNat _
  set A : B.HDiv ka K := Finsupp.single x0 (M : ℤ) - T + Finsupp.single (xs i) 1 with hA
  have hA1 : A - Finsupp.single (xs i) 1 = Finsupp.single x0 (M : ℤ) - T := by
    rw [hA]; abel
  have hdeg : 2 * g - 2 < (A - Finsupp.single (xs i) 1).deg := by
    rw [hA1, divisor_deg_sub₅, divisor_deg_single₄, hx0]
    push_cast
    omega
  obtain ⟨b, hb1, hb2⟩ := exists_mem_LSp_not_mem_sub_single hW hb A (xs i) hdeg
  have hx0k : ∀ k, (Finsupp.single x0 (M : ℤ) : B.HDiv ka K) (xs k) = 0 := fun k => by
    rw [Finsupp.single_apply, if_neg (fun h => hne k h.symm)]
  have hAi : A (xs i) = 0 := by
    rw [hA, Finsupp.add_apply, Finsupp.sub_apply, hx0k, sum_single_apply_eq_one_of_injective xs hinj, Finsupp.single_eq_same]
    norm_num
  have hAle : A ≤ Finsupp.single x0 (M : ℤ) := by
    rw [Finsupp.le_def]
    intro V
    have h0 : Finsupp.single (xs i) (1 : ℤ) ≤ T := single_le_sum_single_place xs i
    have h1 := Finsupp.le_def.1 h0 V
    rw [hA, Finsupp.add_apply, Finsupp.sub_apply]
    omega
  refine ⟨b, LSp_mono hAle hb1, valuation_eq_one_of_not_mem_LSp_sub_single hb hAi hb1 hb2, fun j hj => ?_⟩
  apply valuation_lt_one_of_mem_LSp hb _ hb1
  have hz : (Finsupp.single (xs i) (1 : ℤ) : B.HDiv ka K) (xs j) = 0 := by
    rw [Finsupp.single_apply, if_neg (fun h => hj (hinj h).symm)]
  rw [hA, Finsupp.add_apply, Finsupp.sub_apply, hx0k, sum_single_apply_eq_one_of_injective xs hinj, hz]
  norm_num

theorem exists_separating_family_mem_LSp_single [Finite ka] {g : ℤ} {K0 : B.HDiv ka K} {om : (B.HPlace ka K → K) →ₗ[ka] ka}
    (hW : WeilDifferentialData ka K g K0 om) (hb : FunctionFieldBasicProperties ka K) {x0 : B.HPlace ka K} (hx0 : x0.deg = 1) {n : ℕ}
    (xs : Fin n → B.HPlace ka K) (hinj : Function.Injective xs) (hne : ∀ i, xs i ≠ x0) :
    ∃ m : ℕ, 2 * g - 2 < (m : ℤ) ∧ ∃ e : Fin n → K, ∀ i,
      e i ∈ B.LSp (Finsupp.single x0 (m : ℤ)) ∧ (xs i).1.valuation (e i - 1) < 1 ∧
        ∀ j, j ≠ i → (xs j).1.valuation (e i) < 1 := by
  obtain ⟨M, hM, hbe⟩ := exists_unit_at_place_vanishing_at_others hW hb hx0 xs hinj hne
  choose b hbL hb1 hbj using hbe
  set Q : Fin n → ℕ := fun i => Nat.card (PlaceResidueField ka K (xs i)) - 1 with hQdef
  have hQ : ∀ i, 1 ≤ Q i := by
    intro i
    have hq : 1 < Nat.card ka := Finite.one_lt_card
    have h1 := hb.2.2.2.2.2.2.1 (xs i)
    have h2 : Nat.card ka ≤ Nat.card ka ^ (xs i).deg := Nat.le_self_pow (by omega) _
    simp only [hQdef]
    omega
  refine ⟨M * (1 + ∑ i, Q i), ?_, fun i => b i ^ Q i, fun i => ⟨?_, ?_, ?_⟩⟩
  · have : M ≤ M * (1 + ∑ i, Q i) := Nat.le_mul_of_pos_right _ (by omega)
    have : (M : ℤ) ≤ ((M * (1 + ∑ i, Q i) : ℕ) : ℤ) := by exact_mod_cast this
    omega
  · have h1 := pow_mem_LSp_smul (hbL i) (Q i)
    rw [nsmul_single] at h1
    refine LSp_mono (divisor_single_le_single x0 ?_) h1
    have hs : Q i ≤ ∑ j, Q j := Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    have : Q i * M ≤ M * (1 + ∑ i, Q i) := by nlinarith
    exact_mod_cast this
  · exact valuation_pow_card_residue_sub_one_lt_one hb (xs i) (hb1 i)
  · intro j hj
    rw [map_pow]
    exact pow_lt_one₀ zero_le (hbj i j hj) (by have := hQ i; omega)

end FunctionFieldLFunctionRoots
end G
end PadicSections
