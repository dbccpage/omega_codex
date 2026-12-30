import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.Lemmas

open Filter Matrix ComplexConjugate MeasureTheory Topology
open ModelCorollaries.Statement (HasMean)
open SteinbergRankThree.Full.Input (Mean)

noncomputable section
namespace GeneralLinearForms.Link.ST

theorem mixedFourthMoments_holds {J : Type} [Fintype J] (n : J → ℕ) (K : Type) [Field K] [NumberField K] : JointFourthMomentBound n K := by
  rintro α G ⟨cpt, g, hg, eq⟩ four apart
  borelize ↥G
  obtain ⟨μ, _, _⟩ := exists_haar G
  set x : J → G → ℝ := fun i u => ‖(u.1 i).1.trace‖ ^ 2 with hx
  have xs i (u : G) : traceNormSq (u.1 i) = x i u := by simp [traceNormSq_eq_norm_trace_sq, hx]
  have xc i : Continuous (x i) := 
    (continuous_subtype_val.comp ((continuous_apply i).comp continuous_subtype_val)).matrix_trace.norm.pow 2
  have cs i j : Continuous fun u : G => traceNormSq (u.1 i) * traceNormSq (u.1 j) := by
    have := xc i; have := xc j
    simp only [xs]; fun_prop
  have cast i j : ∫ u : G, traceNormSq (u.1 i) * traceNormSq (u.1 j) ∂μ = (∫ u, x i u * x j u ∂μ : ℝ) := by
    simp only [xs, ← Complex.ofReal_mul, integral_complex_ofReal]
  have two i : ∫ u, x i u * x i u ∂μ = 2 := by
    have l := eq.law μ _ (cs i i) fun u v => by
      have : traceNormSq ((u * v * u⁻¹).1 i) = traceNormSq (v.1 i) := traceNormSq_conj ..
      simp only [this]
    have l' := ModelCorollaries.Statement.SatoTateLaw₂.mean_congr (b := fun v => (‖(α i v).sum‖ : ℂ) ^ 4) l (hg.mono fun v h => by
      rw [eq_roots, h]; ring)
    have := tendsto_nhds_unique l' (four i)
    rw [cast] at this
    exact_mod_cast this
  intro i j m hm
  have e : ∫ u, x i u * x j u ∂μ = m := by
    have := ModelCorollaries.Statement.SatoTateLaw₂.integral_of_mean μ (cs i j) hm
    rw [cast] at this
    exact_mod_cast this
  split_ifs with ij
  · subst ij
    rw [two] at e
    exact_mod_cast e.ge
  · have I a b : Integrable (fun u => x a u * x b u) μ := ((xc a).mul (xc b)).integrable_of_hasCompactSupport (.of_compactSpace _)
    have v : ∫ u, (x i u - x j u) ^ 2 ∂μ = 4 - 2 * m := by
      have : (fun u => (x i u - x j u) ^ 2) = fun u => x i u * x i u + x j u * x j u - 2 * (x i u * x j u) := by funext u; ring
      rw [this, integral_sub (f := fun u => x i u * x i u + x j u * x j u) ((I i i).add (I j j)) ((I i j).const_mul 2), integral_add (I i i) (I j j), integral_const_mul, two, two, e]
      ring
    obtain ⟨w, ne, h⟩ := ((apart ij).and_eventually hg).exists
    have pos : 0 < ∫ u, (x i u - x j u) ^ 2 ∂μ := by
      refine (integral_nonneg fun u => sq_nonneg _).lt_of_ne fun z => ne ?_
      have := eq_zero_of_integral μ (((xc i).sub (xc j)).pow 2) (fun u => sq_nonneg _) z.symm (g w)
      have := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
      simp only [hx, trace_eq_sum_roots_charpoly, h] at this
      exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this
    have : (m : ℝ) < 2 := by linarith
    have : m < 2 := by exact_mod_cast this
    omega

end GeneralLinearForms.Link.ST
