import Mathlib

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Cauchy

open MvPowerSeries Finset

noncomputable section

abbrev oneVarExponent (n : ℕ) : Fin 1 →₀ ℕ := Finsupp.single 0 n

lemma oneVarExponent_apply (t : Fin 1 →₀ ℕ) : oneVarExponent (t 0) = t := by
  refine Finsupp.ext fun i => ?_
  fin_cases i
  simp [oneVarExponent]

lemma oneVarExponent_add (a b : ℕ) : oneVarExponent (a + b) = oneVarExponent a + oneVarExponent b := by
  simp [oneVarExponent]

@[simp] lemma oneVarExponent_zero_apply (n : ℕ) : oneVarExponent n 0 = n := by simp [oneVarExponent]

lemma sum_antidiag {M : Type*} [AddCommMonoid M] (t : Fin 1 →₀ ℕ)
    (F : (Fin 1 →₀ ℕ) → (Fin 1 →₀ ℕ) → M) :
    ∑ p ∈ antidiagonal t, F p.1 p.2 =
      ∑ q ∈ antidiagonal (t 0), F (oneVarExponent q.1) (oneVarExponent q.2) := by
  apply Finset.sum_nbij' (fun p => (p.1 0, p.2 0)) (fun q => (oneVarExponent q.1, oneVarExponent q.2))
  · intro p hp
    simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
    rw [← hp]
    simp
  · intro q hq
    simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hq ⊢
    rw [← oneVarExponent_add, hq, oneVarExponent_apply]
  · intro p _
    simp [oneVarExponent_apply]
  · intro q _
    simp
  · intro p _
    simp [oneVarExponent_apply]

variable {R : Type*} [CommRing R]

def seriesHasseDerivFun (m : ℕ) (f : MvPowerSeries (Fin 1) R) : MvPowerSeries (Fin 1) R :=
  fun t => ((t 0 + m).choose m : R) * coeff (t + oneVarExponent m) f

def seriesHasseDeriv (m : ℕ) : MvPowerSeries (Fin 1) R →ₗ[R] MvPowerSeries (Fin 1) R where
  toFun := seriesHasseDerivFun m
  map_add' f g := by
    ext t
    show ((t 0 + m).choose m : R) * coeff (t + oneVarExponent m) (f + g) =
      ((t 0 + m).choose m : R) * coeff (t + oneVarExponent m) f +
        ((t 0 + m).choose m : R) * coeff (t + oneVarExponent m) g
    rw [map_add, mul_add]
  map_smul' a f := by
    ext t
    show ((t 0 + m).choose m : R) * coeff (t + oneVarExponent m) (a • f) =
      a • (((t 0 + m).choose m : R) * coeff (t + oneVarExponent m) f)
    rw [map_smul, smul_eq_mul, smul_eq_mul]
    ring

lemma seriesHasseDeriv_coeff (m : ℕ) (f : MvPowerSeries (Fin 1) R) (t : Fin 1 →₀ ℕ) :
    coeff t (seriesHasseDeriv m f) = ((t 0 + m).choose m : R) * coeff (t + oneVarExponent m) f := rfl

lemma seriesHasseDeriv_zero (f : MvPowerSeries (Fin 1) R) : seriesHasseDeriv 0 f = f := by
  ext t
  rw [seriesHasseDeriv_coeff]
  simp [oneVarExponent]

lemma seriesHasseDeriv_one_pos (m : ℕ) (hm : 0 < m) :
    seriesHasseDeriv m (1 : MvPowerSeries (Fin 1) R) = 0 := by
  ext t
  rw [seriesHasseDeriv_coeff, coeff_one]
  have : t + oneVarExponent m ≠ 0 := by
    intro h
    have := congrArg (fun s : Fin 1 →₀ ℕ => s 0) h
    simp at this
    omega
  simp [this]

lemma oneVarExponent_inj (a b : ℕ) : oneVarExponent a = oneVarExponent b ↔ a = b :=
  (Finsupp.single_injective 0).eq_iff

theorem seriesHasseDeriv_monomial (m k : ℕ) (a : R) :
    seriesHasseDeriv m (monomial (oneVarExponent k) a) = monomial (oneVarExponent (k - m)) ((k.choose m : R) * a) := by
  ext t
  obtain ⟨n, rfl⟩ : ∃ n, t = oneVarExponent n := ⟨t 0, (oneVarExponent_apply t).symm⟩
  rw [seriesHasseDeriv_coeff, coeff_monomial, coeff_monomial, ← oneVarExponent_add, oneVarExponent_zero_apply]
  simp only [oneVarExponent_inj]
  by_cases h : n + m = k
  · subst h
    simp
  · rw [if_neg h]
    by_cases h2 : n = k - m
    · rw [if_pos h2, Nat.choose_eq_zero_of_lt (show k < m by omega)]
      simp
    · rw [if_neg h2]
      simp

def natPairShift (i j : ℕ) : ℕ × ℕ ↪ ℕ × ℕ :=
  ⟨fun q => (q.1 + i, q.2 + j), fun a b h => by
    simp only [Prod.mk.injEq] at h
    ext <;> omega⟩

@[simp] lemma natPairShift_apply (i j : ℕ) (q : ℕ × ℕ) :
    natPairShift i j q = (q.1 + i, q.2 + j) := rfl

lemma leibniz_nat (F G : ℕ → R) (m n : ℕ) :
    ∑ ij ∈ antidiagonal m, ∑ q ∈ antidiagonal n,
        ((q.1 + ij.1).choose ij.1 : R) * F (q.1 + ij.1) *
          (((q.2 + ij.2).choose ij.2 : R) * G (q.2 + ij.2)) =
      ((n + m).choose m : R) * ∑ q ∈ antidiagonal (n + m), F q.1 * G q.2 := by
  have hA : ∀ ij ∈ antidiagonal m, ∑ q ∈ antidiagonal n,
        ((q.1 + ij.1).choose ij.1 : R) * F (q.1 + ij.1) *
          (((q.2 + ij.2).choose ij.2 : R) * G (q.2 + ij.2)) =
      ∑ p ∈ antidiagonal (n + m),
        ((p.1.choose ij.1 : R) * (p.2.choose ij.2 : R)) * (F p.1 * G p.2) := by
    intro ij hij
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    let emb := natPairShift ij.1 ij.2
    have hsub : (antidiagonal n).map emb ⊆ antidiagonal (n + m) := by
      intro p hp
      simp only [Finset.mem_map, Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
      obtain ⟨q, hq, rfl⟩ := hp
      simp only [emb, natPairShift_apply]
      omega
    have hzero : ∀ p ∈ antidiagonal (n + m), p ∉ (antidiagonal n).map emb →
        ((p.1.choose ij.1 : R) * (p.2.choose ij.2 : R)) * (F p.1 * G p.2) = 0 := by
      intro p hp hnot
      simp only [Finset.mem_map, Finset.HasAntidiagonal.mem_antidiagonal, not_exists,
        not_and] at hp hnot
      by_cases h1 : ij.1 ≤ p.1
      · by_cases h2 : ij.2 ≤ p.2
        · exfalso
          refine hnot (p.1 - ij.1, p.2 - ij.2) (by simp only; omega) ?_
          simp only [emb, natPairShift_apply]
          ext <;> simp <;> omega
        · rw [Nat.choose_eq_zero_of_lt (by omega : p.2 < ij.2)]
          simp
      · rw [Nat.choose_eq_zero_of_lt (by omega : p.1 < ij.1)]
        simp
    rw [← Finset.sum_subset hsub hzero, Finset.sum_map]
    apply Finset.sum_congr rfl
    intro q _
    simp only [emb, natPairShift_apply]
    ring
  rw [Finset.sum_congr rfl hA, Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [← Finset.sum_mul, ← hp]
  congr 1
  rw [Nat.add_choose_eq]
  push_cast
  rfl

theorem seriesHasseDeriv_mul (m : ℕ) (f g : MvPowerSeries (Fin 1) R) :
    seriesHasseDeriv m (f * g) =
      ∑ ij ∈ antidiagonal m, seriesHasseDeriv ij.1 f * seriesHasseDeriv ij.2 g := by
  ext t
  rw [seriesHasseDeriv_coeff, coeff_mul, map_sum,
    sum_antidiag (t + oneVarExponent m) (fun a b => coeff a f * coeff b g)]
  have h1 : ∀ ij : ℕ × ℕ, coeff t (seriesHasseDeriv ij.1 f * seriesHasseDeriv ij.2 g) =
      ∑ q ∈ antidiagonal (t 0), ((q.1 + ij.1).choose ij.1 : R) * coeff (oneVarExponent (q.1 + ij.1)) f *
        (((q.2 + ij.2).choose ij.2 : R) * coeff (oneVarExponent (q.2 + ij.2)) g) := by
    intro ij
    rw [coeff_mul, sum_antidiag t
      (fun a b => coeff a (seriesHasseDeriv ij.1 f) * coeff b (seriesHasseDeriv ij.2 g))]
    simp only [seriesHasseDeriv_coeff, oneVarExponent_zero_apply, oneVarExponent_add]
  simp only [h1, Finsupp.add_apply, oneVarExponent_zero_apply]
  exact (leibniz_nat (fun a => coeff (oneVarExponent a) f) (fun b => coeff (oneVarExponent b) g) m (t 0)).symm

end

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Cauchy
