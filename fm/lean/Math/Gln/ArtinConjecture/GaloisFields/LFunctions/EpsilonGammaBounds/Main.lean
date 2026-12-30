import Gln.ArtinConjecture.GaloisFields.Statements.RelativeTraceFormula.FunctionalEquationWeights
import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonGammaBounds.GammaFactor
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.EpsilonGammaBounds
open ArtinGalois.FieldTowers DworkFamily.St ArtinGalois.PW

theorem main : ArtinGalois.BaseChangeLemmaOfInputs.GlobalEpsilonOfLocalConstants := by
  intro hloc _ hT hK k _ _ k' L K _ _ hS T gc _ R Tw hR x₀
  refine ⟨fun i => ?_, ?_⟩
  · obtain ⟨t, ht, f, hf⟩ := fam_mem hT i
    have ex : ∃ t ∈ i.2.1, ∃ f, Tw.Member i.1 t f := ⟨t, ht, f, hf⟩
    set f₀ := ex.choose_spec.2.choose with hf₀
    have hf₀' := ex.choose_spec.2.choose_spec
    let d : ℝ := ((|discr k| : ℤ) : ℝ)
    have hd : 1 ≤ d := by
      show (1 : ℝ) ≤ ((|discr k| : ℤ) : ℝ)
      exact_mod_cast Int.one_le_abs (discr_ne_zero k)
    let E : ℝ := d ^ (f₀.n * R) * cF f₀ ^ R
    have hE : 1 ≤ E := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd) (one_le_pow₀ (one_le_cF f₀))
    refine ⟨(f₀.n : ℝ) * |x₀|, E ^ |x₀|, Real.rpow_pos_of_pos (by linarith) _, fun π u hπ hu => ?_⟩
    change π.out.1.n ≤ R at hπ
    change (E ^ |x₀|)⁻¹ * ArtinGalois.AutomorphicAnalyticInputs.cond π.out.1 ^ (-((f₀.n : ℝ) * |x₀|)) ≤ _ ∧
      _ ≤ E ^ |x₀| * ArtinGalois.AutomorphicAnalyticInputs.cond π.out.1 ^ ((f₀.n : ℝ) * |x₀|)
    obtain ⟨Q, q1, q2, q3⟩ := exists_norm_epsilon_eq_rpow hT hK hloc.2.2 (f := f₀) (g := π.out.1) (member_sph hf₀') π.out.2.1
    have he : ArtinGalois.AsaiFamilyMasses.eps Tw i π u = ArtinGalois.AsaiFamilyMasses.epsF f₀ π.out.1 (1 / 2 + u) := by
      rw [ArtinGalois.AsaiFamilyMasses.eps, dif_pos ex]
    rw [he, q3]
    set C := ArtinGalois.AutomorphicAnalyticInputs.cond π.out.1 with hC
    have hC1 : 1 ≤ C := ArtinGaloisProofs.a12_ht.cond_one_le _
    have hQ : Q ≤ E * C ^ f₀.n := by
      refine q2.trans ?_
      have a1 : ((|discr k| : ℤ) : ℝ) ^ (f₀.n * π.out.1.n) ≤ d ^ (f₀.n * R) :=
        pow_le_pow_right₀ hd (Nat.mul_le_mul le_rfl hπ)
      have a2 : cF f₀ ^ π.out.1.n ≤ cF f₀ ^ R := pow_le_pow_right₀ (one_le_cF f₀) hπ
      have a3 : cF π.out.1 ^ f₀.n ≤ C ^ f₀.n := pow_le_pow_left₀ (zero_le_one.trans (one_le_cF _)) (finite_conductor_le_cond _) _
      have p0 := zero_le_one.trans (one_le_cF f₀)
      have p1 := zero_le_one.trans (one_le_cF π.out.1)
      calc _ ≤ d ^ (f₀.n * R) * (cF f₀ ^ R * C ^ f₀.n) := by gcongr
        _ = _ := by simp only [E]; ring
    have hQ0 : 0 < Q := by linarith
    have hu' := abs_le.1 (hu.trans (le_abs_self x₀))
    have up : Q ^ |x₀| ≤ E ^ |x₀| * C ^ ((f₀.n : ℝ) * |x₀|) := by
      refine (Real.rpow_le_rpow hQ0.le hQ (abs_nonneg _)).trans (le_of_eq ?_)
      rw [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_natCast C, ← Real.rpow_mul (by linarith)]
    refine ⟨?_, (Real.rpow_le_rpow_of_exponent_le q1 (by linarith)).trans up⟩
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le q1 (show -|x₀| ≤ -u.re by linarith))
    rw [Real.rpow_neg hQ0.le, Real.rpow_neg (by linarith), ← mul_inv]
    exact inv_anti₀ (Real.rpow_pos_of_pos hQ0 _) up
  · exact gam_facts hT Tw R x₀

end ArtinGaloisProofs.EpsilonGammaBounds

theorem ArtinGalois.BaseChangeLemmaOfInputs.family_epsilon_gamma_bounds_holds : ArtinGalois.BaseChangeLemmaOfInputs.GlobalEpsilonOfLocalConstants := ArtinGaloisProofs.EpsilonGammaBounds.main
