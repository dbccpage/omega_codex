import Gln.ArtinConjecture.GaloisFields.LFunctions.ZetaIntegralEntire.DecayInequality
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K
open scoped Classical ComplexOrder ENNReal
noncomputable section
namespace ArtinGaloisProofs.ThetaIntegralHolomorphy
open ArtinGalois.Z ArtinGaloisProofs.StabilizerFiniteness
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

def ClassesOfFinset (A : Finset (FiniteAdelicGeneralLinear₂ K N)) : Set (FiniteAdelicGeneralLinear₂ K N ⧸ X.U) := {q | ∃ a₀ ∈ A, q = QuotientGroup.mk a₀}

lemma finite_Qs (A : Finset (FiniteAdelicGeneralLinear₂ K N)) : (ClassesOfFinset X A).Finite := by
  have : ClassesOfFinset X A = (fun a : FiniteAdelicGeneralLinear₂ K N => (QuotientGroup.mk a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U)) '' A := by
    ext q; simp [ClassesOfFinset, eq_comm]
  rw [this]; exact A.finite_toSet.image _

lemma to_E {n : ℕ} {η : X.ValuedDifferentialForm n} {C : Set X.H} {A : Finset (FiniteAdelicGeneralLinear₂ K N)}
    (hcpt : ∀ x ∈ X.cone, ∀ a, η x a ≠ 0 → ∃ g, ∃ r : ℝ, 0 < r ∧ ∃ x₀ ∈ C, ∃ a₀ ∈ A, ∃ u ∈ X.U,
      x = r • X.act g x₀ ∧ a = iK K N g * a₀ * u)
    (z : X.Z) (hz : z.1 ∈ X.cone) (hne : η z.1 z.2.out ≠ 0) : ∃ g, mv X g z ∈ ConeAsCompactUnion X C ×ˢ ClassesOfFinset X A := by
  obtain ⟨g, r, hr, x₀, hx₀, a₀, ha₀, u, hu, hx, ha⟩ := hcpt z.1 hz z.2.out hne
  refine ⟨g⁻¹, ?_, a₀, ha₀, ?_⟩
  · show X.act g⁻¹ z.1 ∈ ConeAsCompactUnion X C
    have e : X.act g⁻¹ (r • X.act g x₀) = r • x₀ := by
      rw [← actLinearMap_apply, map_smul, actLinearMap_apply, ← act_mul, inv_mul_cancel, act_one]
    rw [hx, e]
    exact mem_Sc X hr hx₀
  · show iK K N g⁻¹ • z.2 = QuotientGroup.mk a₀
    have hz2 : z.2 = QuotientGroup.mk (iK K N g * a₀ * u) := by rw [← ha, QuotientGroup.out_eq']
    rw [hz2]
    show (QuotientGroup.mk (iK K N g⁻¹ * (iK K N g * a₀ * u)) : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) = QuotientGroup.mk a₀
    rw [QuotientGroup.eq]
    have e : (iK K N g⁻¹ * (iK K N g * a₀ * u))⁻¹ * a₀ = u⁻¹ := by simp only [map_inv]; group
    rw [e]; exact X.U.inv_mem hu

section F
variable (P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ)
  (φ : Setup.Test (K := K) (N := N)) (η' : X.ValuedDifferentialForm X.q') (η : X.ValuedDifferentialForm X.q) (t : ℝ)

def ThetaFinitenessIntegrand (z : X.Z × X.Z) : ℝ≥0∞ := ENNReal.ofReal ((X.m z.2) ^ t * (X.m z.1) ^ (-t) * ‖thetaValueExtendZero X P φ η' η z‖)

variable {X P φ η' η t}

lemma Fz_meas (h1 : T1a) (hP : PullbackHasSum) (hPol : X.IsPol P) (hφ : X.IsTest φ) (hη' : X.Closed true η')
    (hη : X.Closed false η) : Measurable (ThetaFinitenessIntegrand X P φ η' η t) :=
  ENNReal.measurable_ofReal.comp (((((meas_m X).comp measurable_snd).pow_const t).mul
    (((meas_m X).comp measurable_fst).pow_const (-t))).mul (thetaIntegrand_meas X h1 hP hPol hφ hη' hη).norm)

lemma Fz_inv2 (hP : PullbackHasSum) (hL : QuotientUnfoldingLintegral) {D : Set X.Z} (hD : X.IsStrictFundamentalDomain D) (hPol : X.IsPol P) (hφ : X.IsTest φ)
    (hη : X.Closed false η) (g : GL (Fin N) K) (z1 z2 : X.Z) (hz2 : z2.1 ∈ X.cone) :
    ThetaFinitenessIntegrand X P φ η' η t (z1, z2) = NormDetJacobianFactor g * ThetaFinitenessIntegrand X P φ η' η t (z1, mv X g z2) := by
  by_cases hz1 : z1.1 ∈ X.cone
  · obtain ⟨u0, hu0, hout⟩ := out_smul X g z2.2
    have hgx := act_cone X g hz2
    have key := thetaValue_mv2 X hP hPol hφ z1.2.out z2.2.out g hu0 hz1 hz2 (η' z1.1 z1.2.out) hη
    have hm := m_mv X g z2
    simp only [mv] at hm
    simp only [ThetaFinitenessIntegrand, thetaValueExtendZero, mv, if_pos (And.intro hz1 hz2), if_pos (And.intro hz1 hgx)]
    rw [hout, key, Jg_eq_ofReal_abs_det X hL hD g, ← ENNReal.ofReal_mul (abs_nonneg _), hm, norm_mul, Complex.norm_real,
      Real.norm_eq_abs]
    simp only [hz1, hgx, and_self, ite_true]
    congr 1; ring
  · simp [ThetaFinitenessIntegrand, thetaValueExtendZero, hz1, mv]

lemma Fz_inv1 (hP : PullbackHasSum) (hL : QuotientUnfoldingLintegral) {D : Set X.Z} (hD : X.IsStrictFundamentalDomain D) (hPol : X.IsPol P) (hφ : X.IsTest φ)
    (hη' : X.Closed true η') (h : GL (Fin N) K) (z1 z2 : X.Z) (hz1 : z1.1 ∈ X.cone) :
    ThetaFinitenessIntegrand X P φ η' η t (z1, z2) = NormDetJacobianFactor h * ThetaFinitenessIntegrand X P φ η' η t (mv X h z1, z2) := by
  by_cases hz2 : z2.1 ∈ X.cone
  · obtain ⟨u0, hu0, hout⟩ := out_smul X h z1.2
    have hhx := act_cone X h hz1
    have key := thetaValue_mv1 X hP hPol hφ z1.2.out z2.2.out h hu0 hz1 hz2 hη' (η z2.1 z2.2.out)
    have hm := m_mv X h z1
    simp only [mv] at hm
    simp only [ThetaFinitenessIntegrand, thetaValueExtendZero, mv, if_pos (And.intro hz1 hz2), if_pos (And.intro hhx hz2)]
    rw [hout, key, Jg_eq_ofReal_abs_det X hL hD h, ← ENNReal.ofReal_mul (abs_nonneg _), hm, norm_mul, Complex.norm_real,
      Real.norm_eq_abs]
    simp only [hhx, hz2, and_self, ite_true]
    congr 1; ring
  · simp [ThetaFinitenessIntegrand, thetaValueExtendZero, hz2, mv]

lemma Fz_ne {z : X.Z × X.Z} (h : ThetaFinitenessIntegrand X P φ η' η t z ≠ 0) : z.1.1 ∈ X.cone ∧ z.2.1 ∈ X.cone ∧
    thv X P φ z.1.2.out z.2.2.out z.1.1 z.2.1 (η' z.1.1 z.1.2.out) (η z.2.1 z.2.2.out) ≠ 0 := by
  by_cases hc : z.1.1 ∈ X.cone ∧ z.2.1 ∈ X.cone
  · refine ⟨hc.1, hc.2, fun h0 => h ?_⟩
    simp [ThetaFinitenessIntegrand, thetaValueExtendZero, hc, h0]
  · exact absurd (by simp [ThetaFinitenessIntegrand, thetaValueExtendZero, hc]) h

end F

end ArtinGaloisProofs.ThetaIntegralHolomorphy
