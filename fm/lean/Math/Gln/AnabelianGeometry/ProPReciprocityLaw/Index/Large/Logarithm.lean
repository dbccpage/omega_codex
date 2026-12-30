import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Index.Large
open Filter Topology IsUltrametricDist

section ring
variable {A : Type} [NormedRing A] [IsUltrametricDist A] {u v : A} {ε : ℝ}

theorem norm_pow_sub_one_le (hε : ε ≤ 1) (hu : ‖u - 1‖ ≤ ε) (n : ℕ) : ‖u ^ n - 1‖ ≤ ε := by
  induction n with
  | zero => simpa using (norm_nonneg _).trans hu
  | succ n ih =>
    rw [show u ^ (n + 1) - 1 = (u ^ n - 1) * (u - 1) + (u ^ n - 1) + (u - 1) by rw [pow_succ]; noncomm_ring]
    refine (norm_add_le_max ..).trans (max_le ((norm_add_le_max ..).trans (max_le ?_ ih)) hu)
    simpa using norm_mul_le_of_le ih (hu.trans hε)

theorem norm_pow_sub_nsmul_le (hε : ε ≤ 1) (hu : ‖u - 1‖ ≤ ε) (hv : ‖v - 1‖ ≤ ε) (Y : A) (n : ℕ) :
    ‖u ^ n * Y - Y * v ^ n - n • (u * Y - Y * v)‖ ≤ ε * ‖u * Y - Y * v‖ := by
  set d := u * Y - Y * v
  induction n with
  | zero => simpa using mul_nonneg ((norm_nonneg _).trans hu) (norm_nonneg d)
  | succ n ih =>
    have size : ‖u ^ n * Y - Y * v ^ n‖ ≤ ‖d‖ := by
      rw [← sub_add_cancel (_ - _) (n • d)]
      exact (norm_add_le_max ..).trans (max_le (ih.trans (mul_le_of_le_one_left (norm_nonneg _) hε))
        (IsUltrametricDist.norm_nsmul_le ..))
    have : u ^ (n + 1) * Y - Y * v ^ (n + 1) - (n + 1) • d =
        (u ^ n - 1) * d + (u ^ n * Y - Y * v ^ n) * (v - 1) + (u ^ n * Y - Y * v ^ n - n • d) := by
      rw [pow_succ, pow_succ, succ_nsmul]
      generalize n • d = x
      simp only [d]
      noncomm_ring
    rw [this]
    refine (norm_add_le_max ..).trans (max_le ((norm_add_le_max ..).trans (max_le ?_ ?_)) ih)
    · exact norm_mul_le_of_le (norm_pow_sub_one_le hε hu n) le_rfl
    · exact (norm_mul_le_of_le size hv).trans (mul_comm ..).le

variable {k : Type} [NormedField k] [NormedAlgebra k A] {p : ℕ}

theorem norm_pow_mul_sub (hp : ‖(p : k)‖ < 1) (hε : ε < ‖(p : k)‖) (hu : ‖u - 1‖ ≤ ε) (hv : ‖v - 1‖ ≤ ε)
    (Y : A) (n : ℕ) : ‖u ^ p ^ n * Y - Y * v ^ p ^ n‖ = ‖(p : k)‖ ^ n * ‖u * Y - Y * v‖ := by
  have le := (hε.trans hp).le
  induction n with
  | zero => simp
  | succ n ih =>
    have := norm_pow_sub_nsmul_le le (norm_pow_sub_one_le le hu (p ^ n)) (norm_pow_sub_one_le le hv (p ^ n)) Y p
    rw [← pow_mul, ← pow_mul, ← pow_succ, ← Nat.cast_smul_eq_nsmul k] at this
    rw [pow_succ' ‖_‖, mul_assoc, ← ih, ← norm_smul]
    generalize u ^ p ^ n * Y - Y * v ^ p ^ n = d at this
    obtain rfl | hd := eq_or_ne d 0
    · simpa using this
    have lt := this.trans_lt (mul_lt_mul_of_pos_right hε (norm_pos_iff.2 hd))
    rw [← norm_smul] at lt
    simpa [lt.le] using norm_add_eq_max_of_norm_ne_norm lt.ne

theorem exists_logarithm [CompleteSpace A] (hp : ‖(p : k)‖ < 1) (hu : ‖u - 1‖ < ‖(p : k)‖) :
    ∃ X : A, Tendsto (fun n => ((p : k) ^ n)⁻¹ • (u ^ p ^ n - 1)) atTop (𝓝 X) ∧
      ∀ Y, Commute X Y → Commute u Y := by
  have pos : 0 < ‖(p : k)‖ := (norm_nonneg _).trans_lt hu
  have ne := norm_pos_iff.1 pos
  let L (n : ℕ) := ((p : k) ^ n)⁻¹ • (u ^ p ^ n - 1)
  have cauchy : CauchySeq L := cauchySeq_of_le_geometric _ (‖u - 1‖ ^ 2 / ‖(p : k)‖) hp fun n => by
    have size := norm_pow_mul_sub (v := 1) hp hu le_rfl (by simp) 1 n
    have error := norm_pow_sub_nsmul_le (v := 1) (norm_pow_sub_one_le le_rfl (hu.trans hp).le (p ^ n))
      le_rfl (by simp) 1 p
    simp only [one_pow, mul_one] at size error
    have : L (n + 1) - L n = ((p : k) ^ (n + 1))⁻¹ • ((u ^ p ^ n) ^ p - 1 - p • (u ^ p ^ n - 1)) := by
      simp only [L, pow_succ, pow_mul]
      match_scalars <;> field_simp
    rw [dist_comm, dist_eq_norm, this, norm_smul]
    refine (mul_le_mul_of_nonneg_left error (norm_nonneg _)).trans (le_of_eq ?_)
    rw [size, norm_inv, norm_pow, pow_succ]
    field_simp
  obtain ⟨X, hX⟩ := cauchySeq_tendsto_of_complete cauchy
  refine ⟨X, hX, fun Y hY => ?_⟩
  have constant (n) : ‖L n * Y - Y * L n‖ = ‖u * Y - Y * u‖ := by
    simp only [L, smul_mul_assoc, mul_smul_comm, ← smul_sub, sub_mul, mul_sub, one_mul, mul_one,
      sub_sub_sub_cancel_right, norm_smul, norm_pow_mul_sub hp hu le_rfl le_rfl]
    simp [ne]
  simpa [constant, hY.eq, sub_eq_zero, commute_iff_eq] using ((hX.mul_const Y).sub (hX.const_mul Y)).norm

end ring

variable {p r : ℕ} [Fact p.Prime]

theorem norm_natCast_prime_lt_one : ‖(p : ℂ_[p])‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']
  exact Padic.norm_p_lt_one

def HasLogarithm (u : Matrix (Fin r) (Fin r) ℂ_[p]) : Prop :=
  ∃ X, Tendsto (fun n => ((p : ℂ_[p]) ^ n)⁻¹ • (u ^ p ^ n - 1)) atTop (𝓝 X) ∧ ∀ Y, Commute X Y → Commute u Y

open scoped Matrix.Norms.Elementwise in
theorem eventually_hasLogarithm : ∀ᶠ u : Matrix (Fin r) (Fin r) ℂ_[p] in 𝓝 1, HasLogarithm u := by
  let _ : NormedRing (Matrix (Fin r) (Fin r) ℂ_[p]) :=
    { Matrix.normedAddCommGroup, Matrix.instRing with
      norm_mul_le := fun X Y => (Matrix.norm_le_iff (by positivity)).2 fun a b =>
        norm_sum_le_of_forall_le_of_nonneg (by positivity) fun c _ =>
          norm_mul_le_of_le (Matrix.norm_entry_le_entrywise_sup_norm X) (Matrix.norm_entry_le_entrywise_sup_norm Y) }
  let _ : NormedAlgebra ℂ_[p] (Matrix (Fin r) (Fin r) ℂ_[p]) := ⟨Matrix.normedSpace.norm_smul_le⟩
  have ultra : IsUltrametricDist (Fin r → Fin r → ℂ_[p]) := inferInstance
  have complete : CompleteSpace (Fin r → Fin r → ℂ_[p]) := inferInstance
  have pos : 0 < ‖(p : ℂ_[p])‖ := by simpa using NeZero.ne p
  exact (eventually_norm_sub_lt (1 : Matrix (Fin r) (Fin r) ℂ_[p]) pos).mono fun u hu =>
    @exists_logarithm (Matrix (Fin r) (Fin r) ℂ_[p]) _ ultra u ℂ_[p] _ _ p complete norm_natCast_prime_lt_one hu

end MainClauses.AnabelianReciprocity.ProP.Index.Large
