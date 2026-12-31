import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CoverOrdinarity.Statement
import Gln.AnabelianGeometry.Foundations.Curves.CoverEigenforms.Part04
import Gln.AnabelianGeometry.Foundations.Curves.CoverEigenforms.EigenspaceCorrespondence
import Gln.AnabelianGeometry.Foundations.Curves.CoverEigenforms.NormScaling
import Gln.AnabelianGeometry.Foundations.Curves.CoverEigenforms.EigenvectorReduction
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LogarithmicDifferentialPTorsion.SumOfPoints
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part01

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.G.ThetaVarieties

theorem ordinarity_odB (hYK : CoverMapGenericPoints) (hdictionary : CoverEigenDictionary) (hCa0 : CartierOperatorStatement) (hNrm : Nrm) : OdB := by
  intro p k Ω _ _ _ hp hU l _ hl C hC1 T₀ Φ d η i hJ hT₀ r T hT ι pr hPw hPwK ζ ι₀ Ψ hZt hTl c n hc0 hn πY hπY Δ f₁ hInj τ₁ hτ₁ G _ _ Cm j ρ χ s v X₀ hcard hCm hCov hs ho hτv hX₀ hKx Δm hΔm a ha u hu hEg hCau
  have hl' : l.Prime := Fact.out
  have hN1 : 1 < l ^ s := Nat.one_lt_pow (by omega) hl'.one_lt
  have hcop : Nat.Coprime p (l ^ s) :=
    Nat.Coprime.pow_right _ ((Nat.coprime_primes hp hl').2 (Ne.symm hl))
  obtain ⟨p', -, hp'⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hN1
  set a' := a * p' with ha'
  have hla' : ¬ l ∣ a' := by
    intro hd
    rcases (Nat.Prime.dvd_mul hl').mp hd with h1 | h1
    · exact ha h1
    · have h2 : l ∣ p * p' % l ^ s := by
        rw [Nat.dvd_mod_iff (dvd_pow_self l (by omega))]; exact dvd_mul_of_dvd_right h1 p
      rw [hp'] at h2
      exact hl'.one_lt.ne' (Nat.dvd_one.mp h2)
  have hlp : ¬ l ∣ p := fun h => hl ((Nat.prime_dvd_prime_iff_eq hl' hp).mp h)
  obtain ⟨y₁, Dy, hy0, hEg1, hdiv, hpu⟩ := coverEigenforms_lemma1 hKx a'
  have hχ : (χ ^ a') ^ ((1 : ℤ) * (p : ℤ) ^ 1) = χ ^ a := by
    rw [one_mul, pow_one, zpow_natCast, ← pow_mul, pow_eq_pow_iff_modEq, ho]
    show a * p' * p % l ^ s = a % l ^ s
    rw [mul_assoc, mul_comm p', Nat.mul_mod, hp', mul_one, Nat.mod_mod]
  obtain ⟨hd1, hd2⟩ := hdictionary p k Ω hp hU C Cm hC1.1 hCm.1 Δ G hcard j ρ hCov Δm hΔm (χ ^ a') y₁ Dy
    (a' • (i X₀ : C.Dv)) hy0 hEg1 hdiv hpu 1 (Or.inl rfl) 1
  obtain ⟨h₀, hh₀, hueq⟩ := (hd1 u).1 ⟨hu, by rw [hχ]; exact hEg⟩
  have hCah : Δ.CartierOperator p h₀ = 0 := by
    have := hd2 1 le_rfl h₀
    rw [← hueq, Function.iterate_one, hCau] at this
    simp only [Nat.sub_self, pow_zero, mul_one, zpow_one, Function.iterate_one] at this
    have h2 := (mul_eq_zero.mp this.symm).resolve_left hy0
    exact (map_eq_zero_iff j j.injective).mp h2
  obtain ⟨x, hxcl⟩ := QuotientAddGroup.mk_surjective
    (cv ι ι₀ c (((a' : ℚ_[l]) * ((p : ℚ_[l]) ^ 0)⁻¹ * ((n : ℚ_[l]))⁻¹) • v))
  have hfx : f₁ x ≠ 0 := hτ₁ _ (fun t ht => hNrm l (2 * C.g) a' p 0 n hla' hlp hn t v (hτv t ht)) x hxcl
  obtain ⟨-, -, hYA⟩ := hYK p k Ω hp hU C hC1 T₀ Φ d η i hJ hT₀ r T hT ι pr hPw hPwK n hn πY hπY
  obtain ⟨a₀, hpa, hKc, -⟩ := hYA x
  have hcl : ZarhinThetaJacobians.cl T₀ a₀ = ι₀ (((a' : ℚ_[l]) * ((p : ℚ_[l]) ^ 0)⁻¹ * ((n : ℚ_[l]))⁻¹) • v) := by
    rw [← hpa]
    change (pr 0) (QuotientAddGroup.mk x) = _
    rw [hxcl, proj_zero_cv hPw ι₀ c hc0]
  have hzero : ι₀ (n • (((a' : ℚ_[l]) * ((p : ℚ_[l]) ^ 0)⁻¹ * ((n : ℚ_[l]))⁻¹) • v) - a' • v) = 0 := by
    have hn' : (n : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have e : n • (((a' : ℚ_[l]) * ((p : ℚ_[l]) ^ 0)⁻¹ * ((n : ℚ_[l]))⁻¹) • v) - a' • v = 0 := by
      funext q
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply]
      simp only [smul_eq_mul, nsmul_eq_mul, pow_zero, inv_one, mul_one]
      field_simp
      ring
    rw [e, map_zero]
  have hΛ2 : n • a₀ - a' • X₀ ∈ T₀.Λ := by
    rw [← QuotientAddGroup.eq_zero_iff]
    have hcl' : ((a₀ : T₀.M) : T₀.M ⧸ T₀.Λ) = _ := hcl
    have hX₀' : ((X₀ : T₀.M) : T₀.M ⧸ T₀.Λ) = _ := hX₀
    rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_nsmul, QuotientAddGroup.mk_nsmul, hcl', hX₀',
      ← map_nsmul, ← map_nsmul, ← map_sub]
    exact hzero
  have hP2 := (hJ.2.2.2.2.1 _).1 hΛ2
  rw [map_sub, map_nsmul, map_nsmul, AddSubgroup.coe_sub, AddSubgroup.coe_nsmul,
    AddSubgroup.coe_nsmul] at hP2
  obtain ⟨f, hf0, hfd⟩ := hP2
  set E := n • (i a₀ : C.Dv) - a' • (i X₀ : C.Dv) with hE
  have hg := isDivOf_zpow₃ hfd (-(p : ℤ))
  have hmem : f ^ (-(p : ℤ)) * h₀ ∈ Δ.FormsWithBoundedPoles (p • (n • (i a₀ : C.Dv))) := by
    have hh₀' : h₀ ∈ B.LSp (Δ.K₀ + p • (a' • (i X₀ : C.Dv))) := by
      have : ((1 : ℤ) * (p : ℤ) ^ 1) • (a' • (i X₀ : C.Dv)) = p • (a' • (i X₀ : C.Dv)) := by
        rw [one_mul, pow_one, natCast_zsmul]
      rw [this] at hh₀; exact hh₀
    have := PadicSections.G.Mv.PointSumDivisorSplitting.mul_mem_riemannRochSpace_sub C hh₀' hg
    have e2 : Δ.K₀ + p • (a' • (i X₀ : C.Dv)) - (-(p : ℤ)) • E = Δ.K₀ + p • (n • (i a₀ : C.Dv)) := by
      rw [hE, neg_smul, sub_neg_eq_add, natCast_zsmul, smul_sub]; abel
    rw [e2] at this
    exact this
  have hC0 := hCa0 p k k Ω hp hU C hC1.1 Δ
  have hCa1 : Δ.CartierOperator p (f ^ (-(p : ℤ)) * h₀) = 0 := by
    rw [zpow_neg, zpow_natCast, ← inv_pow, hC0.2.1.2.1, hCah, mul_zero]
  have hcartierZero : Δ.CartierOperator p 0 = 0 := by
    have := hC0.2.1.1 0 0
    rw [add_zero] at this
    exact (add_eq_left.mp this.symm)
  have h00 := hInj x _ hfx hKc hmem (Submodule.zero_mem _) (by rw [hCa1, hcartierZero])
  have hh0 : h₀ = 0 := by
    rcases mul_eq_zero.mp h00 with h | h
    · exact absurd h (zpow_ne_zero _ hf0)
    · exact h
  rw [hueq, hh0, map_zero, mul_zero]

end PadicSections.G.Mv
