import Gln.ArtinConjecture.GaloisFields.Families.LargeCoefficients.FiniteSubfield
import Gln.ArtinConjecture.GaloisFields.Families.LargeCoefficients.Statements
import Gln.ArtinConjecture.GaloisFields.Families.LargeCoefficients.FiniteClassicalPoint
import Gln.ArtinConjecture.GaloisFields.Families.PointLifting.Main
import Gln.ArtinConjecture.GaloisFields.Families.LargeCoefficients.SatakeBound
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial Filter
open scoped Classical
noncomputable section

namespace ArtinGaloisProofs.LargeCoefficientRing
open ArtinGalois.ReciprocityTheoremAssembly

theorem largeO_of_pieces (h1 : AnchorsFiniteValueFieldForall) (h2 : N_Lift) (h3 : ForallSatakeCoefficientBound) : ArtinGaloisProofs.rk5_d.N_LargeO := by
  unfold ArtinGaloisProofs.rk5_d.N_LargeO
  intro _
  unfold ArtinGaloisProofs.rk5_d.LargeO
  intro hF hS hE hC hK B Δ hR D₀ 𝓦 hW hL i' i h n C τ hP k₀
  obtain ⟨E₀, hE₀f, hE₀n, hc0, hE₀⟩ := h1 hF hS hE hC hK B Δ hR D₀ 𝓦 hW hL h n C τ hP k₀
  obtain ⟨E, hEf, hE₀E, hEs⟩ := h3 hF hS hE hC hK B Δ hR D₀ 𝓦 hW hL h n C τ hP E₀ hE₀f
  obtain ⟨c', norms_le_uniformBound, hle, hEc⟩ := fin_le hC hF Δ (hW.c k₀) E hEf
  obtain ⟨k₁, hk₁⟩ := hW.exists_eq_of_big c' norms_le_uniformBound
  have h01 : (𝓦.cf k₀).O ≤ (𝓦.cf k₁).O := by
    rw [hW.hk k₀, hW.hk k₁, hk₁]; exact integerRing_mono hle
  refine ⟨k₁, h01, ?_⟩
  intro k hk _ Y g hYL _ hYS _ Q _ hQ hQP _
  have hk₁k : (hW.c k₁).Ep ≤ (hW.c k).Ep :=
    le_of_integerRing_le (by rw [← hW.hk, ← hW.hk]; exact hk)
  have hEk : E ≤ (hW.c k).Ep := by
    have : E ≤ (hW.c k₁).Ep := by rw [hk₁]; exact hEc
    exact this.trans hk₁k
  have hE₀k : E₀ ≤ (hW.c k).Ep := hE₀E.trans hEk
  have h0k : (𝓦.cf k₀).O ≤ (𝓦.cf k).O := h01.trans hk
  have hCp : IsComponentThrough hW h n Y k Q := ⟨inferInstance, hQ, hQP⟩
  obtain ⟨Q₀, hQ₀, hlift⟩ := h2 hF hS hE hC hK B Δ hR D₀ 𝓦 hW hL h n C τ hP k₀ k h0k Y hYL hYS Q hCp
  obtain ⟨χ₀, x₀, φ₀, hA₀, hv₀⟩ := hE₀ Y hYL hYS Q₀ hQ₀
  obtain ⟨χ', x', φ', hA, hv, hH⟩ := hlift E₀ hE₀f hE₀n hc0 χ₀ x₀ φ₀ hA₀ hv₀
  refine ⟨χ', x', φ', hA.1, hA.2.1, hA.2.2, ?_, ?_⟩
  · intro u
    have := hv u
    rwa [sup_eq_right.2 hE₀k] at this
  · intro φ hi hbc w a j hw hsat
    exact integerRing_mono hEk (hEs k Y hYL hYS Q hCp χ' x' φ' hA hH φ hi hbc w a j hw hsat)

end ArtinGaloisProofs.LargeCoefficientRing

theorem ArtinGaloisProofs.rk5_d.n_LargeO_holds : ArtinGaloisProofs.rk5_d.N_LargeO :=
  ArtinGaloisProofs.LargeCoefficientRing.largeO_of_pieces ArtinGaloisProofs.LargeCoefficientRing.anchorsFiniteValueFieldForall_holds ArtinGaloisProofs.LargeCoefficientRing.n_Lift_holds ArtinGaloisProofs.LargeCoefficientRing.forallSatakeCoefficientBound_holds
