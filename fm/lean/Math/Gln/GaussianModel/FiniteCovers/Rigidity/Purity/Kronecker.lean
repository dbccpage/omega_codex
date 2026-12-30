import Gln.GaussianModel.FiniteCovers.Rigidity.Defs
import Gln.GaussianModel.Foundations.SlidingFunctions.RationalRelations.Automorphisms
import Gln.GaussianModel.Foundations.SlidingFunctions.RationalRelations.Kronecker
import Gln.GaussianModel.Foundations.SlidingFunctions.RationalRelations.Liouville

noncomputable section
namespace FiniteCoverTheory.Rigid.Purity
open GaussianFoundations.SlidingFunctions.Relations Filter NumberField Finset

theorem exists_aut {K : Type} [Field K] [NumberField K] (ι φ : K →+* ℂ) : ∃ τ : ℂ ≃+* ℂ, ∀ x, τ (ι x) = φ x := by
  let e := ι.rangeRestrictFieldEquiv
  have := NumberField.of_ringEquiv _ _ e
  obtain ⟨τ, h⟩ := exists_automorphism (φ.comp e.symm.toRingHom)
  exact ⟨τ, fun x => (h (e x)).trans (by simp)⟩

theorem exists_coordinates (E : Subfield ℝ) [NumberField E] : ∃ (J : Type) (_ : Fintype J) (w : J → ℝ) (c : ℝ), (∀ j, IsAlgebraic ℚ (w j)) ∧
    ∀ H g, Small E H g → ∃ m : J → ℤ, g = ∑ j, m j * w j ∧ ∀ j, |(m j : ℝ)| ≤ c * H := by
  let e := (canonicalEmbedding.latticeBasis E).equivFunL.toContinuousLinearMap
  refine ⟨_, inferInstance, fun j => integralBasis E j, ‖e‖, fun j => (Algebra.IsAlgebraic.isAlgebraic _).algHom E.subtype.toRatAlgHom, fun H g h => ?_⟩
  let y : E := ⟨g, h.mem⟩
  let x : 𝓞 E := ⟨y, (isIntegral_algHom_iff E.subtype.toIntAlgHom Subtype.val_injective).1 h.integral⟩
  have k (j) : (integralBasis E).repr y j = (RingOfIntegers.basis E).repr x j := integralBasis_repr_apply E x j
  refine ⟨(RingOfIntegers.basis E).repr x, ?_, fun j => ?_⟩
  · simpa [k, Rat.smul_def] using congrArg E.subtype ((integralBasis E).sum_repr y).symm
  · have : ‖canonicalEmbedding E y‖ ≤ H := (canonicalEmbedding.norm_le_iff _ _).2 fun φ => by
      obtain ⟨τ, t⟩ := exists_aut (Complex.ofRealHom.comp E.subtype) φ
      exact t y ▸ h.le τ
    refine le_trans (le_of_eq ?_) ((norm_le_pi_norm _ j).trans (e.le_opNorm_of_le this))
    simp [e, canonicalEmbedding.integralBasis_repr_apply, k]

theorem exists_near {J : Type} [Fintype J] {w : J → ℝ} (a : ∀ j, IsAlgebraic ℚ (w j)) : ∃ C : ℕ, ∀ᶠ G : ℕ in atTop,
    ∀ χ : ℝ →+ UnitAddCircle, ∃ s : ℝ, |s| ≤ G ^ C ∧ ∀ j, G * dist ((s * w j : ℝ) : UnitAddCircle) (χ (w j)) ≤ 1 := by
  obtain ⟨C, l⟩ := normalised_complex.liouville fun j => (a j).algHom Complex.ofRealHom.toRatAlgHom
  have t := tendsto_natCast_atTop_atTop (R := ℝ)
  refine ⟨3 * C + 1 + 4 * Fintype.card J, ?_⟩
  filter_upwards [kronecker Unit J, t.eventually ((tendsto_pow_atTop three_ne_zero).eventually l), t.eventually_ge_atTop 2,
    t.eventually_ge_atTop (2 * ∑ j, |w j|), eventually_gt_atTop 0] with G k l two big pos χ
  obtain ⟨q, b, n⟩ := k (fun _ j => (w j / G ^ 4 : ℝ)) (fun j => χ (w j)) (G ^ (3 * C) * G ^ 4) (by positivity) fun m b n => by
    have b (j) : |(m j : ℝ)| ≤ G ^ 3 := mod_cast b j
    have s : |∑ j, m j * w j| ≤ G ^ 3 * ∑ j, |w j| := by
      grw [abs_sum_le_sum_abs, mul_sum]
      gcongr with j
      grw [abs_mul, b]
    have e : ∑ j, m j • ((w j / G ^ 4 : ℝ) : UnitAddCircle) = ((∑ j, m j * w j) / G ^ 4 : ℝ) := by
      simp only [sum_div, mul_div_assoc, QuotientAddGroup.mk_sum, ← zsmul_eq_mul, smul_div_assoc, QuotientAddGroup.mk_zsmul]
    specialize n ()
    have p : (0 : ℝ) < G ^ 4 := by positivity
    rw [e, (AddCircle.norm_coe_eq_abs_iff _ one_ne_zero).2, abs_div, abs_of_pos p] at n
    · have z : ((∑ j, m j * w j : ℝ) : ℂ) = ∑ j, m j * Complex.ofRealHom.toRatAlgHom (w j) := by simp
      have := l m b (by rw [← z, Complex.norm_real, Real.norm_eq_abs, ← pow_mul]; convert n using 1; push_cast; field_simp)
      rw [← z, Complex.ofReal_eq_zero] at this
      simp only [← map_zsmul, ← map_sum, zsmul_eq_mul, this, map_zero]
    · rw [abs_div, abs_of_pos p, div_le_iff₀ p, abs_one]
      nlinarith [show (0 : ℝ) < G ^ 3 by positivity]
  refine ⟨q () / G ^ 4, ?_, fun j => ?_⟩
  · have b : |(q () : ℝ)| ≤ G ^ (3 * C) * G ^ 4 * (2 * G ^ (4 * Fintype.card J)) := mod_cast b ()
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < G ^ 4), div_le_iff₀ (by positivity)]
    calc _ ≤ (G : ℝ) ^ (3 * C) * G ^ 4 * (G * G ^ (4 * Fintype.card J)) := b.trans (by gcongr)
      _ = _ := by ring
  · rw [div_mul_eq_mul_div, mul_div_assoc, ← zsmul_eq_mul, QuotientAddGroup.mk_zsmul]
    simpa using n j

end FiniteCoverTheory.Rigid.Purity
