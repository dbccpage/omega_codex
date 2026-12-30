import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.OrdinaryPlaces.Statements

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem norm_root_le_one_of_monic_of_norm_coeff_le_one {F : Type} [NormedField F] [IsUltrametricDist F] (P : Polynomial F)
    (hm : P.Monic) (hc : ∀ i, ‖P.coeff i‖ ≤ 1) (y : F) (hy : P.eval y = 0) : ‖y‖ ≤ 1 := by
  by_contra hlt
  rw [not_le] at hlt
  rcases Nat.eq_zero_or_pos P.natDegree with h0 | hpos
  · have : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hm h0
    rw [this] at hy; simp at hy
  obtain ⟨k, hk⟩ : ∃ k, P.natDegree = k + 1 := ⟨P.natDegree - 1, by omega⟩
  rw [Polynomial.eval_eq_sum_range, hk, Finset.sum_range_succ] at hy
  have hlead : P.coeff (k + 1) = 1 := by rw [← hk]; exact hm.coeff_natDegree
  rw [hlead, one_mul] at hy
  have hyk : y ^ (k + 1) = -∑ i ∈ Finset.range (k + 1), P.coeff i * y ^ i := by
    linear_combination hy
  have hbound : ‖∑ i ∈ Finset.range (k + 1), P.coeff i * y ^ i‖ ≤ ‖y‖ ^ k := by
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    intro i hi
    rw [norm_mul, norm_pow]
    have hi' : i ≤ k := by simp at hi; omega
    calc ‖P.coeff i‖ * ‖y‖ ^ i ≤ 1 * ‖y‖ ^ k :=
          mul_le_mul (hc i) (pow_le_pow_right₀ hlt.le hi') (by positivity) zero_le_one
      _ = ‖y‖ ^ k := one_mul _
  have : ‖y‖ ^ (k + 1) ≤ ‖y‖ ^ k := by
    rw [← norm_pow, hyk, norm_neg]; exact hbound
  have h2 : ‖y‖ ^ k < ‖y‖ ^ (k + 1) := pow_lt_pow_right₀ hlt (Nat.lt_succ_self k)
  linarith

theorem norm_algebraMap_padicInt_le_one (l : ℕ) [Fact l.Prime] (z : ℤ_[l]) :
    ‖(algebraMap ℚ_[l] (EllAdicAlgClosure l) (z : ℚ_[l]))‖ ≤ 1 := by
  rw [norm_algebraMap']; exact PadicInt.norm_le_one z

theorem norm_le_pow_of_inPowMulIntegralClosure (l : ℕ) [Fact l.Prime] (k : ℕ) {E : Type} [Field E] [Algebra ℚ_[l] E]
    (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l) (x : E) (hx : InPowMulIntegralClosure l k x) : ‖j x‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ k := by
  obtain ⟨f, hfm, hf⟩ := hx
  set φ : ℤ_[l] →+* EllAdicAlgClosure l := (algebraMap ℚ_[l] (EllAdicAlgClosure l)).comp PadicInt.Coe.ringHom with hφ
  have hroot : (f.map φ).eval (j x / (l : EllAdicAlgClosure l) ^ k) = 0 := by
    have := congrArg (j : E →+* EllAdicAlgClosure l) hf
    rw [map_zero, Polynomial.eval_map, Polynomial.hom_eval₂] at this
    rw [Polynomial.eval_map]
    have e1 : ((j : E →+* EllAdicAlgClosure l).comp ((algebraMap ℚ_[l] E).comp PadicInt.Coe.ringHom)) = φ := by
      ext z; simp [hφ]
    have e2 : (j : E →+* EllAdicAlgClosure l) (x / (l : E) ^ k) = j x / (l : EllAdicAlgClosure l) ^ k := by
      simp [map_div₀, map_pow, map_natCast]
    rw [e1, e2] at this
    exact this
  have hle := norm_root_le_one_of_monic_of_norm_coeff_le_one (f.map φ) (hfm.map φ) (fun i => by
    rw [Polynomial.coeff_map]; exact norm_algebraMap_padicInt_le_one l _) _ hroot
  have hl0 : (0 : ℝ) < ‖(l : EllAdicAlgClosure l)‖ ^ k := by
    apply pow_pos; rw [norm_pos_iff]; exact_mod_cast (Fact.out : l.Prime).ne_zero
  rw [norm_div, norm_pow, div_le_one hl0] at hle
  exact hle

theorem norm_eq_one_of_pow_eq_one_of_pos {F : Type} [NormedField F] (u : F) (n : ℕ) (hn : 0 < n) (hu : u ^ n = 1) :
    ‖u‖ = 1 := by
  have : ‖u‖ ^ n = 1 := by rw [← norm_pow, hu, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').1 this

theorem ellAdicAlgClosure_norm_natCast_le_one (l : ℕ) [Fact l.Prime] (n : ℕ) : ‖(n : EllAdicAlgClosure l)‖ ≤ 1 := by
  have : (n : EllAdicAlgClosure l) = algebraMap ℚ_[l] (EllAdicAlgClosure l) ((n : ℤ_[l]) : ℚ_[l]) := by simp
  rw [this]; exact norm_algebraMap_padicInt_le_one l _

theorem norm_prime_ellAdicAlgClosure_eq_inv (l : ℕ) [Fact l.Prime] : ‖(l : EllAdicAlgClosure l)‖ = (l : ℝ)⁻¹ := by
  have : (l : EllAdicAlgClosure l) = algebraMap ℚ_[l] (EllAdicAlgClosure l) (l : ℚ_[l]) := by simp
  rw [this, norm_algebraMap', Padic.norm_p]

theorem ellAdicAlgClosure_norm_prime_lt_one (l : ℕ) [Fact l.Prime] : ‖(l : EllAdicAlgClosure l)‖ < 1 := by
  rw [norm_prime_ellAdicAlgClosure_eq_inv]; apply inv_lt_one_of_one_lt₀; exact_mod_cast (Fact.out : l.Prime).one_lt

theorem ellAdicAlgClosure_norm_prime_pos (l : ℕ) [Fact l.Prime] : 0 < ‖(l : EllAdicAlgClosure l)‖ := by
  rw [norm_prime_ellAdicAlgClosure_eq_inv]; have := (Fact.out : l.Prime).pos; positivity

end FunctionFieldLFunctionRoots
end G
end PadicSections
