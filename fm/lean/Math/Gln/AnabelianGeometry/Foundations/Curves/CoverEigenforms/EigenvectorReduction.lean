import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CoverEigenforms.Part02
import Gln.AnabelianGeometry.Foundations.Curves.CoverPairing.Part01
import Gln.AnabelianGeometry.Foundations.Curves.CoverEigenforms.Part03
import Gln.AnabelianGeometry.Foundations.Curves.CoverEigenforms.EigenvectorStatement
import Gln.AnabelianGeometry.Foundations.Curves.CoverEigenforms.CartierIterates
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part01
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductGenus.DivisorSums

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.G.ThetaVarieties

theorem proj_zero_cv {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {k : Type} [Field k] [Algebra K k]
    [Algebra k Ω] [IsScalarTower K k Ω] {l : ℕ} [Fact l.Prime] {T₀ T : ThetaVarietyData K Ω} {N r : ℕ}
    {ι : Fin (r + 1) → ZarhinThetaJacobians.ThetaQuotientGroup T₀ →+ ZarhinThetaJacobians.ThetaQuotientGroup T} {pr : Fin (r + 1) → ZarhinThetaJacobians.ThetaQuotientGroup T →+ ZarhinThetaJacobians.ThetaQuotientGroup T₀}
    (hPw : Pw k T₀ T ι pr) (ι₀ : (Fin N → ℚ_[l]) →+ ZarhinThetaJacobians.ThetaQuotientGroup T₀) (c : Fin (r + 1) → ℤ_[l]) (hc : c 0 = 1)
    (w : Fin N → ℚ_[l]) : pr 0 (cv ι ι₀ c w) = ι₀ w := by
  unfold cv
  rw [map_sum]
  simp only [hPw.2.1]
  simp [hc]

theorem stableSubspaceCoverConsequence_of (hYK : CoverMapGenericPoints) (hdictionary : CoverEigenDictionary) (hKsE : KsE) (hCa0 : CartierOperatorStatement) (hA : StableSubspaceHasEigenvector)
    (hB : DivisorCutByEigenfunction) : StableSubspaceCoverConsequence := by
  intro p k Ω _ _ _ hp hU l _ hl C hC1 T₀ Φ d η i hJ hT₀ r T hT ι pr hPw hPwK ζ ι₀ Ψ hZt hTl c n hc0 hn πY hπY Δ L F₁ D ks hSL hFm hD hKs hJac G _ _ Cm j ρ χ s v X₀ hcard hCm hCov hs ho hX₀ hKx Δm hΔm hOd F₂ hF₂ hF₂k W hW0 hWne hWsh hWCa hWe hWks E
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  haveI : CharP k p := hU.1
  haveI : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  have hG0 : ((Fintype.card G : ℕ) : Ω) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff Ω p]; exact hcard
  have hfix : ∀ g, ρ g Δm.t₀ = Δm.t₀ := fun g => by
    rw [hΔm]; exact (hCov.2.2.2.2 (j Δ.t₀)).1 ⟨Δ.t₀, rfl⟩ g
  have hsh : ∀ g h, Δm.sh (ρ g) h = ρ g h := fun g h => sh_eq_apply_of_fixes_coordinate Δm (ρ g) (hfix g) h
  haveI : FiniteDimensional Ω (Δm.FormsWithBoundedPoles 0) := (hCm.1.2.1.1 (Δm.K₀ + 0)).1
  obtain ⟨w, hwW, hw0, a, ha, hEgw⟩ := hA Ω Cm.F G ρ l s χ hG0 hs ho W
    (Submodule.finiteDimensional_of_le hW0) hWne (fun g w hw => by rw [← hsh]; exact hWsh g w hw)
    (fun w hw => by rw [← hWe w hw]; simp only [CoordinateDerivation₂.eh, hsh])
  refine ⟨a, ha, fun x hx => ?_⟩
  obtain ⟨-, -, hYA⟩ := hYK p k Ω hp hU C hC1 T₀ Φ d η i hJ hT₀ r T hT ι pr hPw hPwK n hn πY hπY
  obtain ⟨a₀, hpa, hKc, -⟩ := hYA x
  have hcl : ZarhinThetaJacobians.cl T₀ a₀ = ι₀ (((a : ℚ_[l]) * ((p : ℚ_[l]) ^ E)⁻¹ * ((n : ℚ_[l]))⁻¹) • v) := by
    rw [← hpa, hx, proj_zero_cv hPw ι₀ c hc0]
  obtain ⟨χ₁, hχ₁, y₁, Dy, hy0, hEg1, hdiv, hpu⟩ := hB p k Ω hp hU l hl C hC1 T₀ Φ d η i hJ hT₀ r T hT ι pr hPw hPwK ζ ι₀ Ψ hZt hTl c n hc0 hn πY hπY Δ G Cm j ρ χ s v X₀ hcard hCm hCov hs ho
    hX₀ hKx a E ha a₀ hcl
  set D₁ : C.Dv := n • (i a₀ : C.Dv) with hD₁
  refine ⟨D₁, hKc, ?_⟩
  obtain ⟨hdm1, hdm2⟩ := hdictionary p k Ω hp hU C Cm hC1.1 hCm.1 Δ G hcard j ρ hCov Δm hΔm χ₁ y₁ Dy D₁ hy0
    hEg1 hdiv hpu (-1) (Or.inr rfl) E
  obtain ⟨hdp1, hdp2⟩ := hdictionary p k Ω hp hU C Cm hC1.1 hCm.1 Δ G hcard j ρ hCov Δm hΔm χ₁ y₁ Dy D₁ hy0
    hEg1 hdiv hpu 1 (Or.inl rfl) E
  have hch : χ₁ ^ ((-1 : ℤ) * (p : ℤ) ^ E) = χ ^ (-(a : ℤ)) := by
    rw [neg_one_mul, zpow_neg, zpow_neg, ← Nat.cast_pow, zpow_natCast, zpow_natCast, hχ₁]
  have hdvm : ((-1 : ℤ) * (p : ℤ) ^ E) • D₁ = -(p ^ E • D₁) := by
    rw [neg_one_mul, neg_smul, ← Nat.cast_pow, natCast_zsmul]
  have hdvp : ((1 : ℤ) * (p : ℤ) ^ E) • D₁ = p ^ E • D₁ := by
    rw [one_mul, ← Nat.cast_pow, natCast_zsmul]
  obtain ⟨h', hh'm, hweq⟩ := (hdm1 w).1 ⟨hW0 hwW, fun g => by rw [hch]; exact hEgw g⟩
  rw [hdvm] at hh'm
  refine ⟨h', hh'm, fun h0 => hw0 (by rw [hweq, h0, map_zero, mul_zero]), ?_⟩
  intro e he h hh
  have hCa := hCa0 p k k Ω hp hU Cm hCm.1 Δm
  have hCaC := hCa0 p k k Ω hp hU C hC1.1 Δ
  have hH : y₁ ^ ((1 : ℤ) * (p : ℤ) ^ E) * j h ∈ Δm.FormsWithBoundedPoles 0 :=
    ((hdp1 _).2 ⟨h, by rw [hdvp]; exact hh, rfl⟩).1
  have hOm0 : ∀ x ∈ (Δm.FormsWithBoundedPoles 0 : Set Cm.F), Δm.CartierOperator p x ∈ (Δm.FormsWithBoundedPoles 0 : Set Cm.F) := fun x hx' =>
    hCa.2.2.2.2.1 0 x (by simpa using hx')
  have caH := iterate_mem_of_mapsTo (Δm.CartierOperator p) _ hOm0 e _ hH
  have caW := iterate_mem_of_mapsTo (Δm.CartierOperator p) (W : Set Cm.F) hWCa e w hwW
  obtain ⟨ks₂, hks₂, -⟩ := (hKsE p k Ω hp hU Cm hCm.1 Δm L F₂ hSL hF₂).1 D hD
  have z := hWks ks₂ hks₂ _ caH _ caW
  rw [hdp2 e he h, hweq, hdm2 e he h'] at z
  have hprod : y₁ ^ ((1 : ℤ) * (p : ℤ) ^ (E - e)) * j ((Δ.CartierOperator p)^[e] h) *
      (y₁ ^ ((-1 : ℤ) * (p : ℤ) ^ (E - e)) * j ((Δ.CartierOperator p)^[e] h')) =
      j ((Δ.CartierOperator p)^[e] h * (Δ.CartierOperator p)^[e] h') := by
    rw [map_mul, neg_one_mul, zpow_neg, one_mul]
    have : y₁ ^ ((p : ℤ) ^ (E - e)) ≠ 0 := zpow_ne_zero _ hy0
    field_simp
  rw [hprod] at z
  have hm1 := cartier_iterate_mem_differentials Δ p hCaC.2.2.2.2.1 E e he D₁ h hh
  have hm2 := cartier_iterate_mem_differentials Δ p hCaC.2.2.2.2.1 E e he (-D₁) h' (by rwa [smul_neg])
  have hq : (Δ.CartierOperator p)^[e] h * (Δ.CartierOperator p)^[e] h' ∈ B.LSp (2 • Δ.K₀) := by
    have := PadicSections.G.RiemannRochSpaceMul.riemannRochSpace_mul_mem hm1 hm2
    have e2 : Δ.K₀ + p ^ (E - e) • D₁ + (Δ.K₀ + p ^ (E - e) • -D₁) = 2 • Δ.K₀ := by
      rw [smul_neg, two_nsmul]; abel
    rwa [e2] at this
  rw [hF₂k ks₂ hks₂ _ hq] at z
  exact (mul_eq_zero.mp z).resolve_left hG0

end PadicSections.G.Mv
