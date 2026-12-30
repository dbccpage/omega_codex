import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlgebraLatticeStatements

open Polynomial

namespace AbsoluteGrothendieck

section Basic

variable {F : Type} [NontriviallyNormedField F]

theorem coeff_le_gaussP (q : F[X]) (i : ℕ) : ‖q.coeff i‖₊ ≤ abGaussP q := by
  by_cases hi : i ∈ q.support
  · exact Finset.le_sup (f := fun i => ‖q.coeff i‖₊) hi
  · rw [Polynomial.notMem_support_iff.1 hi, nnnorm_zero]; exact zero_le

theorem exists_coeff_eq_gaussP (q : F[X]) : ∃ i, ‖q.coeff i‖₊ = abGaussP q := by
  by_cases hq : q = 0
  · subst hq; exact ⟨0, by simp [abGaussP]⟩
  · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup q.support (Polynomial.support_nonempty.2 hq)
      (fun i => ‖q.coeff i‖₊)
    exact ⟨i, hi.symm⟩

theorem gaussP_le_iff (q : F[X]) (r : NNReal) :
    abGaussP q ≤ r ↔ ∀ i, ‖q.coeff i‖₊ ≤ r := by
  exact ⟨fun h i => (coeff_le_gaussP q i).trans h, fun h => Finset.sup_le fun i _ => h i⟩

theorem gaussP_eq_zero_iff (q : F[X]) : abGaussP q = 0 ↔ q = 0 := by
  constructor
  · intro h
    by_contra hq
    have h1 := coeff_le_gaussP q q.natDegree
    rw [h, nonpos_iff_eq_zero, nnnorm_eq_zero] at h1
    exact hq (leadingCoeff_eq_zero.1 h1)
  · rintro rfl; simp [abGaussP]

theorem gaussP_C (c : F) : abGaussP (C c) = ‖c‖₊ := by
  apply le_antisymm
  · rw [gaussP_le_iff]; intro i; rw [coeff_C]; split_ifs <;> simp
  · simpa using coeff_le_gaussP (C c) 0

theorem gaussP_C_mul (c : F) (q : F[X]) : abGaussP (C c * q) = ‖c‖₊ * abGaussP q := by
  apply le_antisymm
  · rw [gaussP_le_iff]; intro i
    rw [coeff_C_mul, nnnorm_mul]
    exact mul_le_mul_of_nonneg_left (coeff_le_gaussP q i) zero_le
  · obtain ⟨i, hi⟩ := exists_coeff_eq_gaussP q
    rw [← hi, ← nnnorm_mul, ← coeff_C_mul]; exact coeff_le_gaussP _ i

theorem gaussP_neg (q : F[X]) : abGaussP (-q) = abGaussP q := by
  unfold abGaussP; rw [support_neg]; simp only [coeff_neg, nnnorm_neg]

theorem one_le_gaussP_of_monic (q : F[X]) (hq : q.Monic) : 1 ≤ abGaussP q := by
  have h := coeff_le_gaussP q q.natDegree
  rwa [hq.coeff_natDegree, nnnorm_one] at h

noncomputable def gaussReducedDegree (p : F[X]) : ℕ :=
  Nat.findGreatest (fun i => ‖p.coeff i‖₊ = abGaussP p) p.natDegree

theorem gaussReducedDegree_le_natDegree (p : F[X]) : gaussReducedDegree p ≤ p.natDegree := by
  exact Nat.findGreatest_le _

theorem gaussReducedDegree_spec (p : F[X]) (hp : p ≠ 0) :
    ‖p.coeff (gaussReducedDegree p)‖₊ = abGaussP p ∧
      ∀ i, gaussReducedDegree p < i → ‖p.coeff i‖₊ < abGaussP p := by
  have hpos : 0 < abGaussP p :=
    pos_iff_ne_zero.2 (fun h => hp ((gaussP_eq_zero_iff p).1 h))
  obtain ⟨i, hi⟩ := exists_coeff_eq_gaussP p
  have hin : i ≤ p.natDegree := by
    by_contra h
    rw [coeff_eq_zero_of_natDegree_lt (not_le.1 h), nnnorm_zero] at hi
    exact hpos.ne hi
  unfold gaussReducedDegree
  refine ⟨Nat.findGreatest_spec (P := fun i => ‖p.coeff i‖₊ = abGaussP p) hin hi, ?_⟩
  intro k hk
  by_cases hkn : k ≤ p.natDegree
  · exact lt_of_le_of_ne (coeff_le_gaussP p k) (Nat.findGreatest_is_greatest hk hkn)
  · rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hkn), nnnorm_zero]; exact hpos

theorem gaussReducedDegree_eq (p : F[X]) (d : ℕ) (h1 : ‖p.coeff d‖₊ = abGaussP p)
    (h2 : ∀ i, d < i → ‖p.coeff i‖₊ < abGaussP p) : gaussReducedDegree p = d := by
  have hp : p ≠ 0 := by
    rintro rfl
    have := h2 (d + 1) (Nat.lt_succ_self d)
    simp [abGaussP] at this
  obtain ⟨s1, s2⟩ := gaussReducedDegree_spec p hp
  rcases lt_trichotomy (gaussReducedDegree p) d with h | h | h
  · exact absurd h1 (s2 d h).ne
  · exact h
  · exact absurd s1 (h2 _ h).ne

theorem gaussReducedDegree_C_mul (c : F) (hc : c ≠ 0) (p : F[X]) :
    gaussReducedDegree (C c * p) = gaussReducedDegree p := by
  by_cases hp : p = 0
  · rw [hp, mul_zero]
  obtain ⟨h1, h2⟩ := gaussReducedDegree_spec p hp
  have hc' : 0 < ‖c‖₊ := nnnorm_pos.2 hc
  apply gaussReducedDegree_eq
  · rw [coeff_C_mul, nnnorm_mul, h1, gaussP_C_mul]
  · intro i hi
    rw [coeff_C_mul, nnnorm_mul, gaussP_C_mul]
    exact mul_lt_mul_of_pos_left (h2 i hi) hc'

theorem gaussReducedDegree_zero (p : F[X]) (hp : p ≠ 0) (h : gaussReducedDegree p = 0) :
    ∃ c : F, c ≠ 0 ∧ ∃ h : F[X], abGaussP h < 1 ∧ p = C c * (1 + h) := by
  obtain ⟨h1, h2⟩ := gaussReducedDegree_spec p hp
  rw [h] at h1 h2
  have hpos : 0 < abGaussP p :=
    pos_iff_ne_zero.2 (fun h => hp ((gaussP_eq_zero_iff p).1 h))
  have hc : p.coeff 0 ≠ 0 := by
    intro h0; rw [h0, nnnorm_zero] at h1; exact hpos.ne h1
  refine ⟨p.coeff 0, hc, C (p.coeff 0)⁻¹ * p - 1, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := exists_coeff_eq_gaussP (C (p.coeff 0)⁻¹ * p - 1)
    rw [← hi, coeff_sub, coeff_C_mul, coeff_one]
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [if_pos rfl, inv_mul_cancel₀ hc, sub_self, nnnorm_zero]; exact zero_lt_one
    · rw [if_neg hi0.ne', sub_zero, nnnorm_mul, nnnorm_inv]
      have h3 := h2 i hi0
      rw [← h1] at h3
      calc ‖p.coeff 0‖₊⁻¹ * ‖p.coeff i‖₊ < ‖p.coeff 0‖₊⁻¹ * ‖p.coeff 0‖₊ :=
            mul_lt_mul_of_pos_left h3 (inv_pos.2 (nnnorm_pos.2 hc))
        _ = 1 := inv_mul_cancel₀ (nnnorm_ne_zero_iff.2 hc)
  · rw [show (1 : F[X]) + (C (p.coeff 0)⁻¹ * p - 1) = C (p.coeff 0)⁻¹ * p by ring,
      ← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul]

end Basic

section Ultra

variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F]

theorem gaussP_add_le (p q : F[X]) :
    abGaussP (p + q) ≤ max (abGaussP p) (abGaussP q) := by
  rw [gaussP_le_iff]; intro i
  rw [coeff_add]
  exact (IsUltrametricDist.nnnorm_add_le_max _ _).trans
    (max_le_max (coeff_le_gaussP p i) (coeff_le_gaussP q i))

theorem gaussP_sub_le (p q : F[X]) :
    abGaussP (p - q) ≤ max (abGaussP p) (abGaussP q) := by
  rw [sub_eq_add_neg, ← gaussP_neg q]; exact gaussP_add_le p (-q)

theorem nnnorm_coeff_mul_coeff_lt_gaussNorm (p q : F[X]) (hp : p ≠ 0) (hq : q ≠ 0) (i j : ℕ)
    (h : gaussReducedDegree p < i ∨ gaussReducedDegree q < j) :
    ‖p.coeff i * q.coeff j‖₊ < abGaussP p * abGaussP q := by
  have hp0 : 0 < abGaussP p := pos_iff_ne_zero.2 fun h => hp ((gaussP_eq_zero_iff p).1 h)
  have hq0 : 0 < abGaussP q := pos_iff_ne_zero.2 fun h => hq ((gaussP_eq_zero_iff q).1 h)
  rw [nnnorm_mul]
  rcases h with h | h
  · calc ‖p.coeff i‖₊ * ‖q.coeff j‖₊ ≤ ‖p.coeff i‖₊ * abGaussP q :=
          mul_le_mul_of_nonneg_left (coeff_le_gaussP q j) zero_le
      _ < abGaussP p * abGaussP q := mul_lt_mul_of_pos_right ((gaussReducedDegree_spec p hp).2 i h) hq0
  · calc ‖p.coeff i‖₊ * ‖q.coeff j‖₊ ≤ abGaussP p * ‖q.coeff j‖₊ :=
          mul_le_mul_of_nonneg_right (coeff_le_gaussP p i) zero_le
      _ < abGaussP p * abGaussP q := mul_lt_mul_of_pos_left ((gaussReducedDegree_spec q hq).2 j h) hp0

theorem nnnorm_sum_lt_of_forall_lt {ι : Type} (s : Finset ι) (f : ι → F) (N : NNReal) (hN : 0 < N)
    (h : ∀ x ∈ s, ‖f x‖₊ < N) : ‖∑ x ∈ s, f x‖₊ < N := by
  rcases Finset.eq_empty_or_nonempty s with he | hne
  · rw [he, Finset.sum_empty, nnnorm_zero]; exact hN
  · obtain ⟨x, hx, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hne f
    have hle' : ‖∑ x ∈ s, f x‖₊ ≤ ‖f x‖₊ := by
      rw [← NNReal.coe_le_coe, coe_nnnorm, coe_nnnorm]; exact hle
    exact lt_of_le_of_lt hle' (h x hx)

theorem nnnorm_coeff_mul_gaussReducedDegree (p q : F[X]) (hp : p ≠ 0) (hq : q ≠ 0) :
    (∀ n, ‖(p * q).coeff n‖₊ ≤ abGaussP p * abGaussP q) ∧
    ‖(p * q).coeff (gaussReducedDegree p + gaussReducedDegree q)‖₊ = abGaussP p * abGaussP q ∧
    ∀ n, gaussReducedDegree p + gaussReducedDegree q < n → ‖(p * q).coeff n‖₊ < abGaussP p * abGaussP q := by
  have hp0 : 0 < abGaussP p := pos_iff_ne_zero.2 fun h => hp ((gaussP_eq_zero_iff p).1 h)
  have hq0 : 0 < abGaussP q := pos_iff_ne_zero.2 fun h => hq ((gaussP_eq_zero_iff q).1 h)
  have hN : 0 < abGaussP p * abGaussP q := mul_pos hp0 hq0
  refine ⟨fun n => ?_, ?_, fun n hn => ?_⟩
  · rw [coeff_mul]
    refine IsUltrametricDist.nnnorm_sum_le_of_forall_le fun x _ => ?_
    rw [nnnorm_mul]
    exact mul_le_mul' (coeff_le_gaussP p _) (coeff_le_gaussP q _)
  · rw [coeff_mul]
    set a := gaussReducedDegree p
    set b := gaussReducedDegree q
    have hmem : (a, b) ∈ Finset.HasAntidiagonal.antidiagonal (a + b) := Finset.HasAntidiagonal.mem_antidiagonal.2 rfl
    rw [← Finset.add_sum_erase _ _ hmem]
    have hmain : ‖p.coeff a * q.coeff b‖₊ = abGaussP p * abGaussP q := by
      rw [nnnorm_mul, (gaussReducedDegree_spec p hp).1, (gaussReducedDegree_spec q hq).1]
    have hrest := nnnorm_sum_lt_of_forall_lt ((Finset.HasAntidiagonal.antidiagonal (a + b)).erase (a, b))
      (fun x => p.coeff x.1 * q.coeff x.2) _ hN (fun x hx => by
        have hx' := Finset.mem_erase.1 hx
        have hsum := Finset.HasAntidiagonal.mem_antidiagonal.1 hx'.2
        apply nnnorm_coeff_mul_coeff_lt_gaussNorm p q hp hq
        by_contra hc
        push Not at hc
        exact hx'.1 (Prod.ext_iff.2 ⟨by omega, by omega⟩))
    rw [IsUltrametricDist.nnnorm_add_eq_max_of_nnnorm_ne_nnnorm (by rw [hmain]; exact hrest.ne'),
      hmain]
    exact max_eq_left hrest.le
  · rw [coeff_mul]
    refine nnnorm_sum_lt_of_forall_lt _ _ _ hN fun x hx => ?_
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    apply nnnorm_coeff_mul_coeff_lt_gaussNorm p q hp hq
    by_contra hc
    push Not at hc
    omega

theorem gaussP_mul (p q : F[X]) : abGaussP (p * q) = abGaussP p * abGaussP q := by
  by_cases hp : p = 0
  · subst hp; simp [abGaussP]
  by_cases hq : q = 0
  · subst hq; simp [abGaussP]
  obtain ⟨a1, a2, -⟩ := nnnorm_coeff_mul_gaussReducedDegree p q hp hq
  apply le_antisymm
  · exact (gaussP_le_iff _ _).2 a1
  · rw [← a2]; exact coeff_le_gaussP _ _

theorem gaussReducedDegree_mul (p q : F[X]) (hp : p ≠ 0) (hq : q ≠ 0) :
    gaussReducedDegree (p * q) = gaussReducedDegree p + gaussReducedDegree q := by
  obtain ⟨-, a2, a3⟩ := nnnorm_coeff_mul_gaussReducedDegree p q hp hq
  apply gaussReducedDegree_eq
  · rw [gaussP_mul]; exact a2
  · intro i hi; rw [gaussP_mul]; exact a3 i hi

theorem gaussReducedDegree_eq_natDegree_of_monic (ρ : F[X]) (hρ : ρ.Monic) (h1 : abGaussP ρ ≤ 1) :
    abGaussP ρ = 1 ∧ gaussReducedDegree ρ = ρ.natDegree := by
  have h2 : abGaussP ρ = 1 := le_antisymm h1 (one_le_gaussP_of_monic ρ hρ)
  refine ⟨h2, gaussReducedDegree_eq ρ _ ?_ ?_⟩
  · rw [hρ.coeff_natDegree, nnnorm_one, h2]
  · intro i hi; rw [coeff_eq_zero_of_natDegree_lt hi, nnnorm_zero, h2]; exact zero_lt_one

theorem monic_factor_le (ρ σ : F[X]) (hρ : ρ.Monic) (h1 : abGaussP ρ ≤ 1)
    (hσ : σ.Monic) (hdvd : σ ∣ ρ) : abGaussP σ ≤ 1 := by
  obtain ⟨τ, hτ⟩ := hdvd
  have hτm : τ.Monic := Polynomial.Monic.of_mul_monic_left hσ (by rw [← hτ]; exact hρ)
  have hτ1 := one_le_gaussP_of_monic τ hτm
  calc abGaussP σ ≤ abGaussP σ * abGaussP τ := le_mul_of_one_le_right zero_le hτ1
    _ = abGaussP ρ := by rw [hτ, gaussP_mul]
    _ ≤ 1 := h1

theorem divByMonic_le (f ρ : F[X]) (hρ : ρ.Monic) (h1 : abGaussP ρ ≤ 1) :
    abGaussP (f /ₘ ρ) ≤ abGaussP f ∧ abGaussP (f %ₘ ρ) ≤ abGaussP f := by
  obtain ⟨hρ1, hρr⟩ := gaussReducedDegree_eq_natDegree_of_monic ρ hρ h1
  have hsum := modByMonic_add_div f ρ
  have hQ : abGaussP (f /ₘ ρ) ≤ abGaussP f := by
    by_cases hQ0 : f /ₘ ρ = 0
    · rw [hQ0, (gaussP_eq_zero_iff (0 : F[X])).2 rfl]; exact zero_le
    have hn := gaussReducedDegree_spec (ρ * (f /ₘ ρ)) (mul_ne_zero hρ.ne_zero hQ0)
    rw [gaussReducedDegree_mul _ _ hρ.ne_zero hQ0, hρr, gaussP_mul, hρ1, one_mul] at hn
    have hR : (f %ₘ ρ).coeff (ρ.natDegree + gaussReducedDegree (f /ₘ ρ)) = 0 := by
      apply coeff_eq_zero_of_degree_lt
      refine lt_of_lt_of_le (degree_modByMonic_lt f hρ) ?_
      rw [degree_eq_natDegree hρ.ne_zero]
      exact_mod_cast Nat.le_add_right _ _
    have hcf : f.coeff (ρ.natDegree + gaussReducedDegree (f /ₘ ρ)) =
        (ρ * (f /ₘ ρ)).coeff (ρ.natDegree + gaussReducedDegree (f /ₘ ρ)) := by
      have h5 := congrArg (fun p => p.coeff (ρ.natDegree + gaussReducedDegree (f /ₘ ρ))) hsum
      simp only [coeff_add, hR, zero_add] at h5
      exact h5.symm
    rw [← hn.1, ← hcf]
    exact coeff_le_gaussP _ _
  refine ⟨hQ, ?_⟩
  have hR : f %ₘ ρ = f - ρ * (f /ₘ ρ) := eq_sub_of_add_eq hsum
  rw [hR]
  refine (gaussP_sub_le _ _).trans (max_le le_rfl ?_)
  rw [gaussP_mul, hρ1, one_mul]; exact hQ

end Ultra

end AbsoluteGrothendieck
