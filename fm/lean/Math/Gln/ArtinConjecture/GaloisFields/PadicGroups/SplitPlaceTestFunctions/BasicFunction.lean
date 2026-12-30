import Gln.ArtinConjecture.GaloisFields.PadicGroups.SplitPlaceTestFunctions.IntegralCongruence
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitUnramifiedTestFunctions
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicHeckeAnalysis.Sx ArtinGalois.AutomorphicHeckeAnalysis.HeckeMeanIdentity ArtinGaloisProofs.PrincipalSeriesFixedDimension
open ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace (conjugateMaximalCompactTestFunction phiNu cocharacterDiagonal casselmanShalikaValue₂ FamHyp)

section phi
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k}
variable (Q : QS G) (n : ℕ) (t : GL (Fin (2 * n + 1)) Q.x.K) (c : ℂ) (ω : Q.x.Kˣ →* ℂˣ)

abbrev ConjugatedMatrix₃ (s : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) Q.x.K) : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) Q.x.K :=
  (t⁻¹ : GL (Fin (2 * n + 1)) Q.x.K).val * s * t.val

variable {Q n t c ω}

theorem basicFunction_eq_of_congruent (hω : IsUnramifiedLocalCharacter ω) {s : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) Q.x.K} {z : Q.x.Kˣ}
    (hz : IsPrincipalCongruent ((z : Q.x.K)⁻¹ • ConjugatedMatrix₃ Q n t s) 0) : conjugateMaximalCompactTestFunction Q n t c ω s = c * ω z := by
  have h : ∃ z : Q.x.Kˣ, IsPrincipalCongruent ((z : Q.x.K)⁻¹ • ConjugatedMatrix₃ Q n t s) 0 := ⟨z, hz⟩
  unfold conjugateMaximalCompactTestFunction
  rw [dif_pos h]
  congr 1
  have hz' := h.choose_spec
  have e : ((h.choose : Q.x.K))⁻¹ • ConjugatedMatrix₃ Q n t s = (((h.choose⁻¹ * z : Q.x.Kˣ)) : Q.x.K) • ((z : Q.x.K)⁻¹ • ConjugatedMatrix₃ Q n t s) := by
    rw [smul_smul]; congr 1; simp [Units.val_mul]
  rw [e] at hz'
  have hn1 := norm_eq_one_of_congruent_zero_smul (by omega) hz hz'
  have h1 := hω _ hn1
  rw [map_mul, map_inv, inv_mul_eq_one] at h1
  rw [h1]

theorem basicFunction_eq_zero_of_not_exists {s : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) Q.x.K}
    (h : ¬ ∃ z : Q.x.Kˣ, IsPrincipalCongruent ((z : Q.x.K)⁻¹ • ConjugatedMatrix₃ Q n t s) 0) : conjugateMaximalCompactTestFunction Q n t c ω s = 0 := by
  unfold conjugateMaximalCompactTestFunction; rw [dif_neg h, mul_zero]

theorem exists_congruent_of_basicFunction_ne_zero {s : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) Q.x.K} (h : conjugateMaximalCompactTestFunction Q n t c ω s ≠ 0) :
    ∃ z : Q.x.Kˣ, IsPrincipalCongruent ((z : Q.x.K)⁻¹ • ConjugatedMatrix₃ Q n t s) 0 := by
  by_contra h'; exact h (basicFunction_eq_zero_of_not_exists h')

theorem basicFunction_smul (hω : IsUnramifiedLocalCharacter ω) (y : Q.x.Kˣ) (s : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) Q.x.K) :
    conjugateMaximalCompactTestFunction Q n t c ω ((y : Q.x.K) • s) = ω y * conjugateMaximalCompactTestFunction Q n t c ω s := by
  have eT : ConjugatedMatrix₃ Q n t ((y : Q.x.K) • s) = (y : Q.x.K) • ConjugatedMatrix₃ Q n t s := by
    simp only [ConjugatedMatrix₃, Matrix.mul_smul, Matrix.smul_mul]
  by_cases h : ∃ z : Q.x.Kˣ, IsPrincipalCongruent ((z : Q.x.K)⁻¹ • ConjugatedMatrix₃ Q n t s) 0
  · obtain ⟨z, hz⟩ := h
    have hz2 : IsPrincipalCongruent (((z * y : Q.x.Kˣ) : Q.x.K)⁻¹ • ConjugatedMatrix₃ Q n t ((y : Q.x.K) • s)) 0 := by
      rw [eT, smul_smul]
      convert hz using 2
      simp only [Units.val_mul, _root_.mul_inv_rev]
      field_simp
    rw [basicFunction_eq_of_congruent hω hz2, basicFunction_eq_of_congruent hω hz, map_mul, Units.val_mul]; ring
  · have h2 : ¬ ∃ z : Q.x.Kˣ, IsPrincipalCongruent ((z : Q.x.K)⁻¹ • ConjugatedMatrix₃ Q n t ((y : Q.x.K) • s)) 0 := by
      rintro ⟨z, hz⟩
      refine h ⟨z * y⁻¹, ?_⟩
      rw [eT, smul_smul] at hz
      convert hz using 2
      simp only [Units.val_mul, Units.val_inv_eq_inv_val, _root_.mul_inv_rev, inv_inv]
      field_simp
    rw [basicFunction_eq_zero_of_not_exists h2, basicFunction_eq_zero_of_not_exists h, mul_zero]

theorem basicFunction_congr_integralGL (hω : IsUnramifiedLocalCharacter ω) {s s' : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) Q.x.K}
    {k₁ k₂ : Q.x.G (2 * n + 1)} (h₁ : k₁ ∈ RamanujanSelberg.KO Q.w _) (h₂ : k₂ ∈ RamanujanSelberg.KO Q.w _)
    (e : ConjugatedMatrix₃ Q n t s' = k₁.val * ConjugatedMatrix₃ Q n t s * k₂.val) : conjugateMaximalCompactTestFunction Q n t c ω s' = conjugateMaximalCompactTestFunction Q n t c ω s := by
  have key : ∀ z : Q.x.Kˣ, IsPrincipalCongruent ((z : Q.x.K)⁻¹ • ConjugatedMatrix₃ Q n t s') 0 ↔ IsPrincipalCongruent ((z : Q.x.K)⁻¹ • ConjugatedMatrix₃ Q n t s) 0 := by
    intro z
    rw [e, show ((z : Q.x.K)⁻¹ • (k₁.val * ConjugatedMatrix₃ Q n t s * k₂.val)) = k₁.val * ((z : Q.x.K)⁻¹ • ConjugatedMatrix₃ Q n t s) * k₂.val by
      rw [Matrix.mul_smul, Matrix.smul_mul]]
    exact congruent_zero_integralGL_mul_mul_iff (x := Q.x) (N := 2 * n + 1) h₁ h₂ _
  by_cases h : ∃ z : Q.x.Kˣ, IsPrincipalCongruent ((z : Q.x.K)⁻¹ • ConjugatedMatrix₃ Q n t s) 0
  · obtain ⟨z, hz⟩ := h
    rw [basicFunction_eq_of_congruent hω hz, basicFunction_eq_of_congruent hω ((key z).2 hz)]
  · rw [basicFunction_eq_zero_of_not_exists h, basicFunction_eq_zero_of_not_exists fun ⟨z, hz⟩ => h ⟨z, (key z).1 hz⟩]

theorem basicFunction_conj_integralGL_invariant (hω : IsUnramifiedLocalCharacter ω) (s : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) Q.x.K)
    (x₁ x₂ : GL (Fin (2 * n + 1)) Q.x.K) (h₁ : x₁ ∈ RamanujanSelberg.KO Q.w _) (h₂ : x₂ ∈ RamanujanSelberg.KO Q.w _) :
    conjugateMaximalCompactTestFunction Q n t c ω ((t * x₁ * t⁻¹).val⁻¹ * s * (t * x₂ * t⁻¹).val) = conjugateMaximalCompactTestFunction Q n t c ω s := by
  refine basicFunction_congr_integralGL hω (inv_mem h₁) h₂ ?_
  simp only [ConjugatedMatrix₃]
  rw [← Matrix.coe_units_inv]
  have e1 : (t⁻¹ : GL (Fin (2 * n + 1)) Q.x.K) * (t * x₁ * t⁻¹)⁻¹ = x₁⁻¹ * t⁻¹ := by group
  have e2 : (t * x₂ * t⁻¹) * t = t * x₂ := by group
  calc (t⁻¹ : GL (Fin (2 * n + 1)) Q.x.K).val * ((t * x₁ * t⁻¹)⁻¹.val * s * (t * x₂ * t⁻¹).val) * t.val
      = ((t⁻¹ : GL (Fin (2 * n + 1)) Q.x.K) * (t * x₁ * t⁻¹)⁻¹).val * s * ((t * x₂ * t⁻¹) * t).val := by
        simp only [Units.val_mul, Matrix.mul_assoc]
    _ = (x₁⁻¹).val * ((t⁻¹ : GL (Fin (2 * n + 1)) Q.x.K).val * s * t.val) * x₂.val := by
        rw [e1, e2]; simp only [Units.val_mul, Matrix.mul_assoc]

theorem basicFunction_eq_one_of_congruent_zero (hω : IsUnramifiedLocalCharacter ω) (ht : t = 1) (hc : c = 1) (s : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) Q.x.K)
    (hs : IsPrincipalCongruent s 0) : conjugateMaximalCompactTestFunction Q n t c ω s = 1 := by
  subst ht hc
  have hz : IsPrincipalCongruent (((1 : Q.x.Kˣ) : Q.x.K)⁻¹ • ConjugatedMatrix₃ Q n 1 s) 0 := by simpa [ConjugatedMatrix₃] using hs
  rw [basicFunction_eq_of_congruent hω hz, map_one, Units.val_one, one_mul]
end phi
end ArtinGaloisProofs.SplitUnramifiedTestFunctions
