import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.ResidueField.UnramifiedCompletion

noncomputable section

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Res

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Polynomial

section General

variable {F : Type*} [NormedField F] [IsUltrametricDist F]

theorem norm_pow_sub_pow_le_of_norm_le_one {y z : F} (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ 1) (k : ℕ) :
    ‖y ^ k - z ^ k‖ ≤ ‖y - z‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : y ^ (k + 1) - z ^ (k + 1) = y * (y ^ k - z ^ k) + (y - z) * z ^ k := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      calc ‖y‖ * ‖y ^ k - z ^ k‖ ≤ 1 * ‖y - z‖ := by
            gcongr
        _ = ‖y - z‖ := one_mul _
    · rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)

theorem norm_monic_eval_lt_one_of_near_root (n : ℕ) (b : ℕ → F) (hb : ∀ i, ‖b i‖ ≤ 1) {z y : F} (hz : ‖z‖ ≤ 1)
    (hy : ‖y‖ ≤ 1) (hzy : ‖z - y‖ < 1)
    (hroot : z ^ n + ∑ i ∈ Finset.range n, b i * z ^ i = 0) :
    ‖y ^ n + ∑ i ∈ Finset.range n, b i * y ^ i‖ < 1 := by
  have e : y ^ n + ∑ i ∈ Finset.range n, b i * y ^ i =
      (y ^ n - z ^ n) + ∑ i ∈ Finset.range n, b i * (y ^ i - z ^ i) := by
    rw [← sub_zero (y ^ n + _), ← hroot]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  have hyz : ‖y - z‖ < 1 := by rwa [norm_sub_rev]
  rw [e]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
  · exact lt_of_le_of_lt (norm_pow_sub_pow_le_of_norm_le_one hy hz n) hyz
  · refine lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (norm_nonneg (y - z)) fun i _ => ?_) hyz
    rw [norm_mul]
    exact (mul_le_mul (hb i) (norm_pow_sub_pow_le_of_norm_le_one hy hz i) (norm_nonneg _) zero_le_one).trans (one_mul _).le

theorem norm_root_monic_le_one (n : ℕ) (hn : 0 < n) (b : ℕ → F) (hb : ∀ i, ‖b i‖ ≤ 1) {z : F}
    (hroot : z ^ n + ∑ i ∈ Finset.range n, b i * z ^ i = 0) : ‖z‖ ≤ 1 := by
  by_contra h0
  have h := not_le.1 h0
  have h1 : z ^ n = -∑ i ∈ Finset.range n, b i * z ^ i := eq_neg_of_add_eq_zero_left hroot
  obtain ⟨i, hi, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
    (Finset.nonempty_range_iff.2 hn.ne') (fun i => b i * z ^ i)
  have h2 : ‖z‖ ^ n ≤ ‖z‖ ^ i := by
    calc ‖z‖ ^ n = ‖z ^ n‖ := (norm_pow _ _).symm
      _ = ‖∑ i ∈ Finset.range n, b i * z ^ i‖ := by rw [h1, norm_neg]
      _ ≤ ‖b i * z ^ i‖ := hle
      _ ≤ ‖z‖ ^ i := by
        rw [norm_mul, norm_pow]; exact mul_le_of_le_one_left (by positivity) (hb i)
  have h3 : ‖z‖ ^ i < ‖z‖ ^ n := pow_lt_pow_right₀ h (Finset.mem_range.1 hi)
  linarith

end General

variable (p : ℕ) [hp : Fact (Nat.Prime p)]

def teichmullerResidueLifting : Prop :=
  ∀ z : PadicAlgCl p, ‖z‖ ≤ 1 → ∃ ζ ∈ maxUnramified p, ‖ζ‖ ≤ 1 ∧ ‖z - ζ‖ < 1

variable {p}

theorem resK0_of (hT : teichmullerResidueLifting p) : unramifiedResidueAlgClosed p := by
  intro n hn a ha han
  have hex : ∀ i, ∃ c ∈ maxUnramified p, algebraMap (PadicAlgCl p) ℂ_[p] c = a i := fun i => by
    obtain ⟨c, hc, e⟩ := Subfield.mem_map.1 (ha i)
    exact ⟨c, hc, e⟩
  choose b hbK hba using hex
  have hbn : ∀ i, ‖b i‖ ≤ 1 := by
    intro i
    rw [← PadicComplex.norm_extends, PadicComplex.coe_eq, hba]; exact han i
  set Q0 : Polynomial (PadicAlgCl p) := X ^ n + ∑ i ∈ Finset.range n, C (b i) * X ^ i with hQ0
  have hq : degree (∑ i ∈ Finset.range n, C (b i) * X ^ i) < n := by
    have := degree_sum_fin_lt (fun i : Fin n => b i)
    rwa [Fin.sum_univ_eq_sum_range (fun i => C (b i) * X ^ i) n] at this
  have hdeg : Q0.degree = n := by
    rw [hQ0, degree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact hq), degree_X_pow]
  have hne : Q0.degree ≠ 0 := by rw [hdeg]; exact_mod_cast hn.ne'
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root Q0 hne
  have hroot : z ^ n + ∑ i ∈ Finset.range n, b i * z ^ i = 0 := by
    simpa [hQ0, eval_finsetSum] using hz
  have hz1 := norm_root_monic_le_one n hn b hbn hroot
  obtain ⟨ζ, hζK, hζ1, hzζ⟩ := hT z hz1
  refine ⟨algebraMap (PadicAlgCl p) ℂ_[p] ζ, Subfield.mem_map.2 ⟨ζ, hζK, rfl⟩, ?_, ?_⟩
  · rw [← PadicComplex.coe_eq, PadicComplex.norm_extends]; exact hζ1
  · have e : (algebraMap (PadicAlgCl p) ℂ_[p] ζ) ^ n +
        ∑ i ∈ Finset.range n, a i * (algebraMap (PadicAlgCl p) ℂ_[p] ζ) ^ i =
        algebraMap (PadicAlgCl p) ℂ_[p] (ζ ^ n + ∑ i ∈ Finset.range n, b i * ζ ^ i) := by
      simp only [← hba, map_add, map_sum, map_mul, map_pow]
    rw [e, ← PadicComplex.coe_eq, PadicComplex.norm_extends]
    exact norm_monic_eval_lt_one_of_near_root n b hbn hz1 hζ1 hzζ hroot

theorem completedUnramified_exists_residue_root (hT : teichmullerResidueLifting p) (P : Polynomial (completedMaxUnramified p)) (hP : P.Monic)
    (hn : 0 < P.natDegree) (hc : ∀ i, ‖(P.coeff i : ℂ_[p])‖ ≤ 1) :
    ∃ x ∈ completedMaxUnramified p, ‖x‖ ≤ 1 ∧ ‖Polynomial.aeval x P‖ < 1 :=
  exists_norm_aeval_lt_one_of_maxUnramifiedImage (resK0_of hT) P hP hn hc

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Res
