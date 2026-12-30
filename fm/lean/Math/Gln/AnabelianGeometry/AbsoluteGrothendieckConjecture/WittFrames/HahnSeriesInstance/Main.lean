import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WittFrames.InstanceStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WittFrames.FrameKeyLemma.Main

namespace AbsoluteGrothendieck.WittFrames.In
noncomputable section
open WittVector AbsoluteGrothendieck.WittFrames.IntegralWittVectors
variable {p : ℕ} [Fact p.Prime]

theorem frob_teich {K : Type} [CommRing K] [CharP K p] (a : K) :
    frobenius (teichmuller p a) = teichmuller p a ^ p := by
  rw [frobenius_eq_map_frobenius, map_teichmuller, frobenius_def, map_pow]

theorem isIntegralWittMatrix_scalar {K : Type} [NormedField K] [IsUltrametricDist K] {x : WittVector p K}
    (hx : x ∈ WittSubringOfCoeffs p (OO K)) : IsIntegralWittMatrix p (Matrix.scalar (Fin 1) x) := fun a b n => by
  rw [Subsingleton.elim a b, Matrix.scalar_apply, Matrix.diagonal_apply_eq]
  exact mem_wittSubringOfCoeffs.1 hx n

theorem scalar_frob {K : Type} [CommRing K] (x : WittVector p K) :
    (Matrix.scalar (Fin 1) x).map frobenius = Matrix.scalar (Fin 1) (frobenius x) :=
  Matrix.ext fun a b => by
    rw [Subsingleton.elim a b, Matrix.map_apply, Matrix.scalar_apply, Matrix.scalar_apply,
      Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]

theorem smul_scalar {A : Type} [CommRing A] (c x : A) :
    c • Matrix.scalar (Fin 1) x = Matrix.scalar (Fin 1) (c * x) :=
  Matrix.ext fun a b => by
    rw [Subsingleton.elim a b, Matrix.smul_apply, Matrix.scalar_apply, Matrix.scalar_apply,
      Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, smul_eq_mul]

theorem in_of (p : ℕ) [Fact p.Prime] (hH : HahnSeriesFieldExistence) (hA : SphericallyCompleteAlgClosedCriterion) : ExistsCompleteCurveInstance p := by
  have hp : p.Prime := Fact.out
  obtain ⟨K, iK, u, cp, sp, fu, ι, h1, h2⟩ := hH (AlgebraicClosure (ZMod p))
  have al : IsAlgClosed K := hA _ K ι sp fu h1 h2
  have ch : CharP K p := charP_of_injective_ringHom ι.injective p
  obtain ⟨t₀, ht₀⟩ := fu (1 / 2) (by norm_num)
  choose rt hrt using fun a : K => IsAlgClosed.exists_pow_nat_eq a hp.pos
  let t : ℕ → K := fun j => rt^[j] t₀
  have ht : ∀ j : ℕ, t (j + 1) ^ p = t j := fun j => by
    simp only [t, Function.iterate_succ_apply', hrt]
  have htn : ∀ j : ℕ, ‖t j‖ = (1 / 2 : ℝ) ^ ((p : ℝ)⁻¹ ^ j) := fun j => by
    induction j with
    | zero => rw [pow_zero, Real.rpow_one]; exact ht₀
    | succ j ih =>
      rw [pow_succ, Real.rpow_mul (by norm_num), ← ih, ← ht j, norm_pow,
        Real.pow_rpow_inv_natCast (norm_nonneg _) hp.ne_zero]
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hlt : ∀ j : ℕ, ‖t j‖ < 1 := fun j => by
    rw [htn]; exact Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have hne : ∀ j : ℕ, t j ≠ 0 := fun j => by
    rw [← norm_pos_iff, htn]; positivity
  have hO : ∀ j : ℕ, 1 + t j ∈ OO K := fun j => add_mem (one_mem _) (hlt j).le
  let e : ℕ → WittVector p K := fun j => teichmuller p (1 + t j)
  have heW : ∀ j : ℕ, e j ∈ WittSubringOfCoeffs p (OO K) := fun j => teichmuller_mem_wittSubringOfCoeffs (hO j)
  have hep : ∀ j : ℕ, e (j + 1) ^ p = e j := fun j => by
    simp only [e]; rw [← map_pow, add_pow_char, one_pow, ht]
  let μ : ℕ → WittVector p K := fun j => e j - 1
  have hμW : ∀ j : ℕ, μ j ∈ WittSubringOfCoeffs p (OO K) := fun j => sub_mem (heW j) (one_mem _)
  have hμ0 : ∀ j : ℕ, (μ j).coeff 0 = t j := fun j => by
    change constantCoeff (e j - 1) = _
    rw [map_sub, map_one]; exact add_sub_cancel_left 1 (t j)
  have hφ : ∀ j : ℕ, frobenius (μ j) = e j ^ p - 1 := fun j => by
    simp only [μ, e, map_sub, map_one, frob_teich]
  have hφ1 : ∀ j : ℕ, frobenius (μ (j + 1)) = μ j := fun j => by rw [hφ, hep]
  let x : ℕ → WittVector p K := fun j => ∑ i ∈ Finset.range p, e j ^ i
  have hxW : ∀ j : ℕ, x j ∈ WittSubringOfCoeffs p (OO K) := fun j => sum_mem fun i _ => pow_mem (heW j) i
  have hx : ∀ j : ℕ, x j * μ j = frobenius (μ j) := fun j => by rw [hφ]; exact geom_sum_mul _ _
  have hinv : ∀ j : ℕ, ∃ v : WittVector p K, μ j * v = 1 := fun j =>
    (isUnit_of_coeff_zero_ne_zero _ (by rw [hμ0]; exact hne j)).exists_right_inv
  choose v hv using hinv
  have hφv : ∀ j : ℕ, frobenius (v (j + 1)) = v j := fun j => by
    have := congrArg frobenius (hv (j + 1))
    rw [map_mul, map_one, hφ1] at this
    linear_combination (v j) * this - frobenius (v (j + 1)) * hv j
  have hdiv : ∀ i d : ℕ, μ i * v (i + d) ∈ WittSubringOfCoeffs p (OO K) := fun i d => by
    induction d with
    | zero => rw [add_zero, hv]; exact one_mem _
    | succ d ih =>
      have h3 := hx (i + d + 1)
      rw [hφ1] at h3
      have : μ i * v (i + (d + 1)) = μ i * v (i + d) * x (i + d + 1) := by
        rw [← add_assoc]
        linear_combination (μ i * v (i + d) * v (i + d + 1)) * (-h3) - (μ i * v (i + d + 1)) * hv (i + d)
          + (μ i * v (i + d) * x (i + d + 1)) * hv (i + d + 1)
      rw [this]; exact mul_mem ih (hxW _)
  refine ⟨K, iK, u, cp, al, ch, μ, x 0, fun j => Matrix.scalar (Fin 1) (μ 0 * v j),
    fun j => Matrix.scalar (Fin 1) (μ j * v 0), fun j n => mem_wittSubringOfCoeffs.1 (hμW j) n,
    fun j => by rw [hμ0]; exact hne j, ?_, fun n => ?_, hφ1, by simp only [hv, map_one], fun j => ?_,
    fun i j hij => ⟨?_, ?_⟩, fun j => ⟨?_, ?_⟩, fun hI => ?_⟩
  · simp only [hμ0, htn]
    have := (tendsto_const_nhds (x := (1 / 2 : ℝ)) (f := Filter.atTop (α := ℕ))).rpow
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (p : ℝ)⁻¹) (by positivity) (inv_lt_one_of_one_lt₀ hp1))
      (Or.inl (by norm_num))
    rwa [Real.rpow_zero] at this
  · obtain ⟨κ, _, _, _, r, -, hr0⟩ := FrameKeyLemma.exists_res p K
    let y : WittVector p (OO K) := ∑ i ∈ Finset.range p, teichmuller p (⟨1 + t 0, hO 0⟩ : OO K) ^ i - p
    have hy : WittVector.map (OO K).subtype y = x 0 - p := by
      simp only [y, x, e, map_sub, map_sum, map_pow, map_natCast, map_teichmuller]; rfl
    have hr1 : r ⟨1 + t 0, hO 0⟩ = 1 := by
      rw [← sub_eq_zero, ← map_one r, ← map_sub, hr0]
      simpa using hlt 0
    have hy0 : WittVector.map r y = 0 := by
      simp only [y, map_sub, map_sum, map_pow, map_natCast, map_teichmuller, hr1, map_one, one_pow,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, sub_self]
    rw [← hy, map_coeff]
    refine (hr0 _).1 ?_
    rw [← map_coeff, hy0, zero_coeff]
  · rw [← map_mul, show μ 0 * v j * (μ j * v 0) = 1 by linear_combination (μ j * v j) * hv 0 + hv j, map_one]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    rw [← map_mul, show μ i * v 0 * (μ 0 * v (i + d)) = μ i * v (i + d) by
      linear_combination (μ i * v (i + d)) * hv 0]
    exact isIntegralWittMatrix_scalar (hdiv i d)
  · rw [← map_mul, smul_scalar, show μ i * (μ j * v 0 * (μ 0 * v i)) = μ j by
      linear_combination (μ i * μ j * v i) * hv 0 + μ j * hv i]
    exact isIntegralWittMatrix_scalar (hμW j)
  · rw [scalar_frob, ← map_mul, map_mul WittVector.frobenius, hφv, ← hx,
      show μ j * v 0 * (x 0 * μ 0 * v j) = x 0 by linear_combination (μ j * v j * x 0) * hv 0 + x 0 * hv j]
    exact isIntegralWittMatrix_scalar (hxW 0)
  · have h4 := congrArg frobenius (hv 0)
    rw [map_mul, map_one, ← hx] at h4
    rw [scalar_frob, ← map_mul, smul_scalar, map_mul WittVector.frobenius, hφ1,
      show x 0 * (μ j * frobenius (v 0) * (μ 0 * v j)) = 1 by
        linear_combination (μ j * v j) * h4 + hv j]
    exact isIntegralWittMatrix_scalar (one_mem _)
  · have h5 := hI 0 0 0
    beta_reduce at h5
    rw [Matrix.scalar_apply, Matrix.diagonal_apply_eq, mul_coeff_zero, hμ0, norm_mul] at h5
    have h6 := congrArg (fun z : WittVector p K => ‖z.coeff 0‖) (hv 0)
    simp only [mul_coeff_zero, hμ0, norm_mul, one_coeff_zero, norm_one] at h6
    have h7 : ‖t 0‖ < ‖t 1‖ := by
      rw [← ht 0, norm_pow]
      exact pow_lt_self_of_lt_one₀ (norm_pos_iff.2 (hne _)) (hlt _) hp.one_lt
    have h8 : 0 < ‖(v 0).coeff 0‖ := by
      by_contra h9
      have : ‖(v 0).coeff 0‖ = 0 := le_antisymm (not_lt.1 h9) (norm_nonneg _)
      rw [this, mul_zero] at h6; exact zero_ne_one h6
    nlinarith

end
end AbsoluteGrothendieck.WittFrames.In
