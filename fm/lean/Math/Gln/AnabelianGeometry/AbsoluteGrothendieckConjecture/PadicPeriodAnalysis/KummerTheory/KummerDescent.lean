import Mathlib

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory

open Polynomial

noncomputable section

variable {K : Type*} [Field K] {p : ℕ} [hp : Fact p.Prime]

abbrev pthRootAdjoin (p : ℕ) (c : K) := AdjoinRoot (X ^ p - C c)

lemma adjoinRoot_root_pow_prime (c : K) :
    (AdjoinRoot.root (X ^ p - C c)) ^ p = algebraMap K (pthRootAdjoin p c) c := by
  have h := AdjoinRoot.eval₂_root (X ^ p - C c)
  simp only [eval₂_sub, eval₂_X_pow, eval₂_C] at h
  rw [AdjoinRoot.algebraMap_eq]
  exact sub_eq_zero.mp h

def pthRootTwist (c ζ : K) (hζ : ζ ^ p = 1) : pthRootAdjoin p c →ₐ[K] pthRootAdjoin p c :=
  AdjoinRoot.liftAlgHom (X ^ p - C c) (Algebra.ofId K _)
    (algebraMap K _ ζ * AdjoinRoot.root _) (by
      simp only [eval₂_sub, eval₂_X_pow, eval₂_C, mul_pow, adjoinRoot_root_pow_prime]
      rw [← map_pow, hζ, map_one, one_mul]
      simp [Algebra.ofId_apply])

lemma pthRootTwist_root (c ζ : K) (hζ : ζ ^ p = 1) :
    pthRootTwist c ζ hζ (AdjoinRoot.root _) = algebraMap K _ ζ * AdjoinRoot.root _ :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

lemma pthRootTwist_iter_root (c ζ : K) (hζ : ζ ^ p = 1) (n : ℕ) :
    (pthRootTwist c ζ hζ)^[n] (AdjoinRoot.root _) =
      algebraMap K _ (ζ ^ n) * AdjoinRoot.root (X ^ p - C c) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_mul, AlgHom.commutes, pthRootTwist_root, pow_succ,
      map_mul]
    ring

lemma pthRootTwist_pow (c ζ : K) (hζ : ζ ^ p = 1) : (pthRootTwist c ζ hζ) ^ p = 1 := by
  apply AdjoinRoot.algHom_ext
  rw [AlgHom.coe_pow, pthRootTwist_iter_root, hζ, map_one, one_mul]
  rfl

lemma pthRootTwist_fixed (c ζ : K) (hζ : IsPrimitiveRoot ζ p) (x : pthRootAdjoin p c)
    (hx : pthRootTwist c ζ (hζ.pow_eq_one) x = x) : ∃ k : K, x = algebraMap K _ k := by
  have hf : (X ^ p - C c : K[X]) ≠ 0 := X_pow_sub_C_ne_zero hp.out.pos c
  set pb := AdjoinRoot.powerBasis hf with hpb
  have hdim : pb.dim = p := by rw [hpb]; exact natDegree_X_pow_sub_C
  set B := pb.basis with hB
  have hgen : pb.gen = AdjoinRoot.root (X ^ p - C c) := AdjoinRoot.powerBasis_gen hf
  have hBi : ∀ i, B i = AdjoinRoot.root (X ^ p - C c) ^ (i : ℕ) := by
    intro i; rw [hB, pb.basis_eq_pow, hgen]
  set σ := pthRootTwist c ζ (hζ.pow_eq_one) with hσ
  have hσB : ∀ i, σ (B i) = ζ ^ (i : ℕ) • B i := by
    intro i
    rw [hBi, map_pow, hσ, pthRootTwist_root, mul_pow, ← map_pow, Algebra.smul_def]
  have hsum := B.sum_repr x
  have hdiff : ∑ i, (B.repr x i * ζ ^ (i : ℕ) - B.repr x i) • B i = 0 := by
    have h1 : σ x = ∑ i, (B.repr x i * ζ ^ (i : ℕ)) • B i := by
      conv_lhs => rw [← hsum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, hσB, smul_smul]
    simp only [sub_smul, Finset.sum_sub_distrib, ← h1, hsum, hx, sub_self]
  have hcoef := Fintype.linearIndependent_iff.mp B.linearIndependent _ hdiff
  have hzero : ∀ i : Fin pb.dim, (i : ℕ) ≠ 0 → B.repr x i = 0 := by
    intro i hi
    have h := hcoef i
    have hne : ζ ^ (i : ℕ) ≠ 1 := hζ.pow_ne_one_of_pos_of_lt hi (by have := i.isLt; omega)
    have : B.repr x i * (ζ ^ (i : ℕ) - 1) = 0 := by rw [mul_sub, mul_one]; exact h
    rcases mul_eq_zero.mp this with h2 | h2
    · exact h2
    · exact absurd (sub_eq_zero.mp h2) hne
  have hpos : 0 < pb.dim := by have := hp.out.pos; omega
  refine ⟨B.repr x ⟨0, hpos⟩, ?_⟩
  conv_lhs => rw [← hsum]
  rw [Finset.sum_eq_single ⟨0, hpos⟩]
  · rw [hBi, pow_zero, Algebra.smul_def, mul_one]
  · intro i _ hi
    have : (i : ℕ) ≠ 0 := fun h0 => hi (Fin.ext h0)
    rw [hzero i this, zero_smul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma kummer_descent_pthRootAdjoin (c : K) (hc : c ≠ 0) [Fact (Irreducible (X ^ p - C c))]
    (ω : K) (hω : IsPrimitiveRoot ω (p ^ 2)) (β : pthRootAdjoin p c) (l : K) (hl : l ≠ 0)
    (i : ℕ) (hi : i < p) (hβ : β ^ p = algebraMap K _ l * AdjoinRoot.root _ ^ i) :
    i = 0 ∧ ∃ (μ : K) (j : ℕ), β = algebraMap K _ μ * AdjoinRoot.root (X ^ p - C c) ^ j := by
  have hp0 : 0 < p := hp.out.pos
  haveI : NeZero p := ⟨hp0.ne'⟩
  obtain ⟨ζ, hζdef⟩ : ∃ ζ : K, ζ = ω ^ p := ⟨_, rfl⟩
  have hζ : IsPrimitiveRoot ζ p := hζdef ▸ hω.pow (by positivity) (by ring)
  have hinj : Function.Injective (algebraMap K (pthRootAdjoin p c)) := (algebraMap K _).injective
  have hω0 : ω ≠ 0 := hω.ne_zero (pow_ne_zero 2 hp0.ne')
  obtain ⟨σ, hσα, hσp, hσfix⟩ : ∃ σ : pthRootAdjoin p c →ₐ[K] pthRootAdjoin p c,
      σ (AdjoinRoot.root _) = algebraMap K _ ζ * AdjoinRoot.root _ ∧ σ ^ p = 1 ∧
      ∀ x, σ x = x → ∃ k : K, x = algebraMap K _ k :=
    ⟨pthRootTwist c ζ hζ.pow_eq_one, pthRootTwist_root _ _ _, pthRootTwist_pow _ _ _, pthRootTwist_fixed c ζ hζ⟩
  have hαp := adjoinRoot_root_pow_prime (p := p) c
  set α := AdjoinRoot.root (X ^ p - C c) with hα
  have hα0 : α ≠ 0 := by
    intro h; rw [h, zero_pow hp0.ne', eq_comm, map_eq_zero_iff _ hinj] at hαp; exact hc hαp
  have hβ0 : β ≠ 0 := by
    intro h
    rw [h, zero_pow hp0.ne', eq_comm, mul_eq_zero, map_eq_zero_iff _ hinj] at hβ
    rcases hβ with h1 | h1
    · exact hl h1
    · exact pow_ne_zero i hα0 h1
  have hσβp : (σ β) ^ p = algebraMap K _ (ζ ^ i) * β ^ p := by
    have h1 : σ (β ^ p) = algebraMap K _ (ζ ^ i) * (algebraMap K _ l * α ^ i) := by
      rw [hβ, map_mul, AlgHom.commutes, map_pow, hσα, mul_pow, ← map_pow]; ring
    rw [← map_pow, h1, hβ]
  have hζK1 : IsPrimitiveRoot (algebraMap K (pthRootAdjoin p c) ζ) p := hζ.map_of_injective hinj
  have hωβ : algebraMap K _ (ω ^ i) * β ≠ 0 :=
    mul_ne_zero ((map_ne_zero_iff _ hinj).mpr (pow_ne_zero _ hω0)) hβ0
  have hθ : (σ β / (algebraMap K _ (ω ^ i) * β)) ^ p = 1 := by
    have e : (ω ^ i) ^ p = ζ ^ i := by rw [hζdef]; ring
    rw [div_pow, hσβp, mul_pow, ← map_pow, e]
    exact div_self (mul_ne_zero ((map_ne_zero_iff _ hinj).mpr (pow_ne_zero _ (hζ.ne_zero hp0.ne')))
      (pow_ne_zero _ hβ0))
  obtain ⟨m, -, hmθ⟩ := hζK1.eq_pow_of_pow_eq_one hθ
  have hση : σ β = algebraMap K _ (ω ^ i * ζ ^ m) * β := by
    have : σ β = (algebraMap K _ ζ) ^ m * (algebraMap K _ (ω ^ i) * β) := by
      rw [hmθ, div_mul_cancel₀ _ hωβ]
    rw [this]; simp only [map_mul, map_pow]; ring
  have hiter : ∀ n : ℕ, (σ ^ n) β = algebraMap K _ ((ω ^ i * ζ ^ m) ^ n) * β := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, AlgHom.mul_apply, hση, map_mul, AlgHom.commutes, ih]
      simp only [map_mul, map_pow]
      ring
  have hηp : (ω ^ i * ζ ^ m) ^ p = 1 := by
    have h := hiter p
    rw [hσp, AlgHom.one_apply] at h
    have h2 : (algebraMap K _ ((ω ^ i * ζ ^ m) ^ p) - 1) * β = 0 := by
      rw [sub_mul, one_mul, ← h, sub_self]
    rcases mul_eq_zero.mp h2 with h3 | h3
    · rw [sub_eq_zero, ← map_one (algebraMap K (pthRootAdjoin p c))] at h3; exact hinj h3
    · exact absurd h3 hβ0
  have hi0 : i = 0 := by
    have e : (ω ^ i * ζ ^ m) ^ p = ζ ^ i * (ζ ^ p) ^ m := by rw [hζdef]; ring
    rw [hζ.pow_eq_one, one_pow, mul_one, hηp] at e
    exact Nat.eq_zero_of_dvd_of_lt (hζ.dvd_of_pow_eq_one i e.symm) hi
  subst hi0
  refine ⟨rfl, ?_⟩
  have hfix : σ (β / α ^ m) = β / α ^ m := by
    rw [map_div₀, map_pow, hσα, hση, mul_pow, ← map_pow, pow_zero, one_mul]
    exact mul_div_mul_left _ _ ((map_ne_zero_iff _ hinj).mpr (pow_ne_zero _ (hζ.ne_zero hp0.ne')))
  obtain ⟨μ, hμ⟩ := hσfix _ hfix
  exact ⟨μ, m, by rw [div_eq_iff (pow_ne_zero _ hα0)] at hμ; exact hμ⟩

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory
