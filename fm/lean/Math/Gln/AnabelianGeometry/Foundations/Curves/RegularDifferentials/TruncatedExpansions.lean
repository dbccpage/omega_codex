import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ThetaSetProper.ThetaNonzero

noncomputable section
namespace PadicSections
namespace G
namespace TruncatedSeriesEntries
open PadicSections.B PadicSections.O MvPowerSeries

variable {k : Type} [Field k] {g : ℕ}

theorem coeff_psEnt (p : ℕ) (j : Fin g) (s : ℕ) (α : ℕ → k) (μ : Fin g →₀ ℕ) :
    coeff μ (HPsEnt p j s α) = if μ = Finsupp.single j (μ j) then α (p * μ j + s) else 0 := rfl

theorem X_mem (j : Fin g) : (X j : MvPowerSeries (Fin g) k) ∈ VariablesIdeal₂ k g :=
  Ideal.subset_span ⟨j, rfl⟩

theorem quotient_mk_X_pow_eq_zero (I : Ideal (MvPowerSeries (Fin g) k)) (N : ℕ) (hI : VariablesIdeal₂ k g ^ (N + 1) ≤ I)
    (j : Fin g) {m : ℕ} (hm : N + 1 ≤ m) : Ideal.Quotient.mk I (X j) ^ m = 0 := by
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact hI (Ideal.pow_le_pow_right hm (Ideal.pow_mem_pow (X_mem j) m))

theorem trunc (p : ℕ) (j : Fin g) (s : ℕ) (α : ℕ → k) (M : ℕ) :
    HPsEnt p j s α - ∑ m ∈ Finset.range M, C (α (p * m + s)) * (X j) ^ m ∈ VariablesIdeal₂ k g ^ M := by
  classical
  have hd : (X j : MvPowerSeries (Fin g) k) ^ M ∣
      HPsEnt p j s α - ∑ m ∈ Finset.range M, C (α (p * m + s)) * (X j) ^ m := by
    refine X_pow_dvd_iff.2 fun μ hμ => ?_
    rw [map_sub, map_sum, coeff_psEnt]
    simp only [coeff_C_mul, coeff_X_pow]
    by_cases h : μ = Finsupp.single j (μ j)
    · rw [if_pos h, Finset.sum_eq_single (μ j)]
      · rw [if_pos h, mul_one, sub_self]
      · intro m _ hm
        rw [if_neg, mul_zero]
        intro h'
        apply hm
        have := congrArg (fun f => f j) h'
        simp only [Finsupp.single_eq_same] at this
        exact this.symm
      · intro h'; exact absurd (Finset.mem_range.2 hμ) h'
    · rw [if_neg h]
      rw [Finset.sum_eq_zero, sub_zero]
      intro m _
      rw [if_neg, mul_zero]
      intro h'
      apply h
      have := congrArg (fun f => f j) h'
      simp only [Finsupp.single_eq_same] at this
      rw [this]; exact h'
  obtain ⟨q, hq⟩ := hd
  rw [hq]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (X_mem j) M)

variable (I : Ideal (MvPowerSeries (Fin g) k))

theorem sum_ext (N : ℕ) (hI : VariablesIdeal₂ k g ^ (N + 1) ≤ I) (j : Fin g) (c : ℕ → k) {K : ℕ}
    (hK : N + 1 ≤ K) :
    ∑ i ∈ Finset.range K, c i • Ideal.Quotient.mk I (X j) ^ i =
      ∑ i ∈ Finset.range (N + 1), c i • Ideal.Quotient.mk I (X j) ^ i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hK
  rw [Finset.sum_range_add, Finset.sum_eq_zero (s := Finset.range d), add_zero]
  intro i _
  rw [quotient_mk_X_pow_eq_zero I N hI j (by omega), smul_zero]

theorem mk_trunc (N : ℕ) (hI : VariablesIdeal₂ k g ^ (N + 1) ≤ I) (p : ℕ) (j : Fin g) (s : ℕ)
    (α : ℕ → k) :
    Ideal.Quotient.mk I (HPsEnt p j s α) =
      ∑ m ∈ Finset.range (N + 1), α (p * m + s) • Ideal.Quotient.mk I (X j) ^ m := by
  have h := hI (trunc p j s α (N + 1))
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero] at h
  rw [h, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, map_pow, c_eq_algebraMap, Ideal.Quotient.mk_algebraMap, Algebra.smul_def]

theorem E_zero (p : ℕ) (hp : 0 < p) (N K : ℕ) (hI : VariablesIdeal₂ k g ^ (N + 1) ≤ I) (hK : N + 1 ≤ K)
    {ι : Type} [Fintype ι] (j : Fin g) (σ : ι → MvPowerSeries (Fin g) k ⧸ I) (α : ι → ℕ → k)
    (Φc : ι → ℤ → k) (hneg : ∀ r m, m < 0 → Φc r m = 0) (hnat : ∀ r (m : ℕ), Φc r m = α r m)
    (H : ∀ s : Fin p, Ideal.Quotient.mk I (CoordinateSeriesVector (k := k) (g := g) (p := p) (j, s)) =
      ∑ r, σ r * Ideal.Quotient.mk I (HPsEnt p j s (α r)))
    (n : ℤ) (hn : n < 0) :
    (∑ i ∈ Finset.range K, if n = -((p : ℤ) * (i : ℤ)) then Ideal.Quotient.mk I (X j) ^ i else 0) -
      ∑ r, ∑ i ∈ Finset.range K,
        Φc r (n + (p : ℤ) * ((i : ℤ) + 1)) • (σ r * Ideal.Quotient.mk I (X j) ^ i) = 0 := by
  set x := Ideal.Quotient.mk I (X j : MvPowerSeries (Fin g) k) with hx
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  have e1 := Int.emod_add_mul_ediv n p
  have e2 := Int.emod_nonneg n hp'.ne'
  have e3 := Int.emod_lt_of_pos n hp'
  have hq : n / p < 0 := by
    by_contra h
    push Not at h
    have := mul_nonneg hp'.le h
    linarith
  obtain ⟨s, hs⟩ := Int.eq_ofNat_of_zero_le e2
  obtain ⟨A, hA⟩ : ∃ A : ℕ, (A : ℤ) = -(n / p) := ⟨(-(n / p)).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hA1 : 1 ≤ A := by omega
  have hsp : s < p := by omega
  have hn' : n = (s : ℤ) - (p : ℤ) * A := by linear_combination -e1 + hs + (p : ℤ) * hA
  have key : ∀ i : ℕ, n = -((p : ℤ) * (i : ℤ)) ↔ (s = 0 ∧ i = A) := by
    intro i
    rw [hn']
    constructor
    · intro h
      have h2 : (s : ℤ) = p * ((A : ℤ) - i) := by linarith
      have h3 : (A : ℤ) - i = 0 := by
        rcases lt_trichotomy ((A : ℤ) - i) 0 with h4 | h4 | h4
        · nlinarith
        · exact h4
        · nlinarith
      have h5 : (s : ℤ) = 0 := by rw [h2, h3, mul_zero]
      exact ⟨by omega, by omega⟩
    · rintro ⟨rfl, rfl⟩
      push_cast; ring
  have P1 : (∑ i ∈ Finset.range K, if n = -((p : ℤ) * (i : ℤ)) then x ^ i else 0) =
      Ideal.Quotient.mk I (CoordinateSeriesVector (k := k) (g := g) (p := p) (j, ⟨s, hsp⟩)) * x ^ (A - 1) := by
    have hE : Ideal.Quotient.mk I (CoordinateSeriesVector (k := k) (g := g) (p := p) (j, ⟨s, hsp⟩)) =
        if s = 0 then x else 0 := by
      unfold CoordinateSeriesVector
      dsimp only
      split_ifs with h
      · rfl
      · exact map_zero _
    rw [hE]
    by_cases hs0 : s = 0
    · rw [if_pos hs0, ← pow_succ', Nat.sub_add_cancel hA1]
      by_cases hAK : A < K
      · rw [Finset.sum_eq_single A]
        · rw [if_pos ((key A).2 ⟨hs0, rfl⟩)]
        · intro i _ hi; rw [if_neg fun h => hi ((key i).1 h).2]
        · intro h; exact absurd (Finset.mem_range.2 hAK) h
      · rw [quotient_mk_X_pow_eq_zero I N hI j (by omega), Finset.sum_eq_zero]
        intro i hi
        rw [if_neg]
        intro h
        have := ((key i).1 h).2
        have := Finset.mem_range.1 hi
        omega
    · rw [if_neg hs0, zero_mul, Finset.sum_eq_zero]
      intro i _
      rw [if_neg fun h => hs0 ((key i).1 h).1]
  have P2 : ∀ r, ∑ i ∈ Finset.range K, Φc r (n + (p : ℤ) * ((i : ℤ) + 1)) • (σ r * x ^ i) =
      σ r * (x ^ (A - 1) * Ideal.Quotient.mk I (HPsEnt p j s (α r))) := by
    intro r
    have h1 : ∑ i ∈ Finset.range K, Φc r (n + (p : ℤ) * ((i : ℤ) + 1)) • (σ r * x ^ i) =
        σ r * ∑ i ∈ Finset.range K, Φc r (n + (p : ℤ) * ((i : ℤ) + 1)) • x ^ i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => (mul_smul_comm _ _ _).symm
    rw [h1]
    congr 1
    rw [sum_ext I N hI j (fun i => Φc r (n + (p : ℤ) * ((i : ℤ) + 1))) hK,
      ← sum_ext I N hI j (fun i => Φc r (n + (p : ℤ) * ((i : ℤ) + 1))) (K := A - 1 + (N + 1))
        (by omega),
      Finset.sum_range_add, Finset.sum_eq_zero (s := Finset.range (A - 1)), zero_add,
      mk_trunc I N hI, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun m _ => ?_
      have hc : n + (p : ℤ) * (((A - 1 + m : ℕ) : ℤ) + 1) = ((p * m + s : ℕ) : ℤ) := by
        rw [hn']; push_cast [Nat.cast_sub hA1]; ring
      try dsimp only
      rw [hc, hnat, pow_add, mul_smul_comm]
    · intro i hi
      have hi' := Finset.mem_range.1 hi
      have h2 : (i : ℤ) + 2 ≤ A := by omega
      rw [hneg r _ (by rw [hn']; nlinarith), zero_smul]
  rw [P1, H ⟨s, hsp⟩]
  simp only [P2]
  rw [Finset.sum_mul, sub_eq_zero]
  exact Finset.sum_congr rfl fun r _ => by ring

end TruncatedSeriesEntries
end G
end PadicSections
