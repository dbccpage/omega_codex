import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.Part01
import Gln.AnabelianGeometry.Foundations.Curves.RegularDifferentials.CanonicalDimension
import Gln.AnabelianGeometry.Foundations.Curves.ResidueTheorem.UniformizerDerivative
import Gln.AnabelianGeometry.Foundations.Curves.ResidueTheorem.CanonicalDegree
import Gln.AnabelianGeometry.Foundations.Curves.CoefficientDeterminant.MembershipCriterion
import Gln.AnabelianGeometry.Foundations.Curves.HurwitzInequality.Orders

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem valuation_eq_of_isUnif₄ {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} {V : C.CurvePlace₂}
    {τ τ' : C.F} (h : B.IsUnif V τ) (h' : B.IsUnif V τ') :
    V.1.valuation τ = V.1.valuation τ' :=
  le_antisymm (h'.2 τ h.1) (h.2 τ' h'.1)

theorem exactFormPrimitiveBound_of_residue (hRs : ResidueStatement) : ExactFormPrimitiveBound := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ Q hQ f hf
  have : CharP K p := hU.1
  have : CharP C.F p := charP_of_injective_algebraMap (algebraMap K C.F).injective p
  have : Fact p.Prime := ⟨hp⟩
  set Bd : C.Dv := C.PlaceSumDivisor₂ Q with hBd
  have hB0 : ∀ V, 0 ≤ Bd V := fun V => sumOfPoints_nonneg C Q V
  have hdp : ∀ V : C.CurvePlace₂, B.HDiv.deg (Finsupp.single V 1 : C.Dv) = 1 :=
    fun V => PadicSections.G.Mv.PointDivisorDegreeEll.deg_pointDivisor hU hC V
  have hdegB : B.HDiv.deg Bd = C.g := by
    have : B.degHom Ω C.F Bd = C.g := by
      simp only [hBd, Cv.PlaceSumDivisor₂, map_sum]
      have : ∀ V : C.CurvePlace₂, B.degHom Ω C.F (Finsupp.single V 1) = 1 := hdp
      simp [this]
    exact this
  obtain ⟨hRR, -⟩ := PadicSections.G.Mv.riemannRoch_and_deg_canonical hU hC Δ
  have hℓ0 : C.ℓ (Δ.K₀ - Bd) = 0 := by
    have h := hRR Bd
    rw [hdegB, hQ.2.2] at h
    omega
  have hOm : ∀ h ∈ Δ.FormsWithBoundedPoles (-Bd), h = 0 := by
    intro h hh
    have hfd : FiniteDimensional Ω (B.LSp (Δ.K₀ - Bd)) := (hC.2.1.1 (Δ.K₀ - Bd)).1
    have hbot : B.LSp (Δ.K₀ - Bd) = ⊥ := Submodule.finrank_eq_zero.mp hℓ0
    unfold CoordinateDerivation₂.FormsWithBoundedPoles at hh
    rw [← sub_eq_add_neg, hbot] at hh
    exact (Submodule.mem_bot Ω).mp hh
  have hloc : ∀ V : C.CurvePlace₂, ∃ e : C.F, ∀ τ, B.IsUnif V τ →
      V.1.valuation (f - e ^ p) ≤ V.1.valuation τ ^ (-((p • Bd) V)) := by
    intro V
    have hu := isUnif_chosen_uniformizer hC.1 V
    unfold CoordinateDerivation₂.FormsWithBoundedPoles at hf
    rw [mem_riemannRochSpace_iff₂] at hf
    have h1 := hf V _ hu
    have h2 : V.1.valuation (Δ.dr f) ≤ V.1.valuation (un C V) ^ (-(Δ.K₀ V) - p * Bd V) := by
      convert h1 using 2
      simp only [Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul]; ring
    obtain ⟨e, he⟩ := exists_valuation_sub_pow_le_of_deriv hp hU hC Δ V _ hu (Bd V) f h2
    refine ⟨e, fun τ hτ => ?_⟩
    rw [← valuation_eq_of_isUnif₄ hu hτ]
    convert he using 2
    simp only [Finsupp.smul_apply, nsmul_eq_mul]
  choose e he using hloc
  by_cases hf0 : f = 0
  · exact ⟨0, Submodule.zero_mem _, by rw [hf0]⟩
  obtain ⟨Dvf, hDf⟩ := CapCntZ.div_exists hC.1 hf0
  let ξ : C.CurvePlace₂ →₀ C.F := Finsupp.onFinset Dvf.support (fun V => if V ∈ Dvf.support then e V else 0)
    (fun V hV => by by_contra h; exact hV (if_neg h))
  have hξ : ∀ V : C.CurvePlace₂, ∀ τ, B.IsUnif V τ →
      V.1.valuation (f - ξ V ^ p) ≤ V.1.valuation τ ^ (-((p • Bd) V)) := by
    intro V τ hτ
    simp only [ξ, Finsupp.onFinset_apply]
    split_ifs with hV
    · exact he V τ hτ
    · have hz : Dvf V = 0 := Finsupp.notMem_support_iff.mp hV
      rw [zero_pow hp.ne_zero, sub_zero, hDf V τ hτ, hz, zpow_zero]
      have hτ0 := B.Voc_unif_ne_zero V hτ
      rw [← zpow_zero (V.1.valuation τ)]
      exact (valuation_unif_zpow_le_iff₄ hτ _ _).2 (by
        simp only [Finsupp.smul_apply, nsmul_eq_mul]; have := hB0 V; nlinarith)
  have hc : C.HasLaurentCoefficients := hasLaurentCoefficients_of_isUniversalDomain laurentExpansion_Cf_holds p K k Ω hp hU C hC
  have hpr : ∀ h ∈ Δ.FormsWithBoundedPoles (-Bd), Δ.pr ξ h = 0 := by
    intro h hh
    rw [hOm h hh]
    unfold CoordinateDerivation₂.pr
    have : ∀ (V : C.CurvePlace₂), Δ.rs V 0 = 0 := by
      intro V
      unfold CoordinateDerivation₂.rs
      rw [zero_div]
      exact Cv.laurentCoeff_zero hc (isUnif_chosen_uniformizer hC.1 V) 1
    simp only [mul_zero, this]
    simp [Finsupp.sum]
  obtain ⟨g, hg⟩ := ((hRs p K k Ω hp hU C hC Δ).2.2.2 Bd).1 ξ |>.2 hpr
  refine ⟨f - g ^ p, ?_, ?_⟩
  · rw [mem_riemannRochSpace_iff₂]
    intro V τ hτ
    have hid : f - g ^ p = (f - ξ V ^ p) + (ξ V - g) ^ p := by
      rw [sub_pow_char]; ring
    rw [hid]
    refine (Valuation.map_add _ _ _).trans (max_le (hξ V τ hτ) ?_)
    rw [map_pow]
    have h3 := hg V τ hτ
    calc V.1.valuation (ξ V - g) ^ p ≤ (V.1.valuation τ ^ (-(Bd V))) ^ p := by gcongr
      _ = V.1.valuation τ ^ (-((p • Bd) V)) := by
        rw [← zpow_natCast, ← zpow_mul]; congr 1
        simp only [Finsupp.smul_apply, nsmul_eq_mul]; ring
  · rw [map_sub, Derivation.leibniz_pow]; simp [CharP.cast_eq_zero]

end PadicSections.G
