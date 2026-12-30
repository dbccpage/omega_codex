import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CoverEigenforms.CoverStatement
import Gln.AnabelianGeometry.Foundations.Curves.CoverEigenforms.Part02
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part18

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.G.ThetaVarieties

theorem covH_of_covH1_covH2 (hKd0 : CoverDifferentialsFirstProperty) (hKd2 : CoverDifferentialsThirdProperty) (h1 : CartierStableSubspaceExists) (h2 : StableSubspaceCoverConsequence) : CoverEigenformProperty := by
  intro p k Ω _ _ _ hp hU l _ hl C hC1 T₀ Φ d η i hJ hT₀ r T hT ι pr hPw hPwK ζ ι₀ Ψ hZt hTl c n hc0 hn
    πY hπY Δ C' hC2 L F₁ D ks hSL hFm hD hKs hJac hMo G G' _ _ _ _ φ Cm Cm' j j' ρ ρ' χ s v X₀ P X
    hφ hG' hCm hCm' hCov hCov' hs ho hX₀ hKx hP hCor hOd E
  have hcard : ¬ p ∣ Fintype.card G := by
    intro h
    obtain ⟨a, ha⟩ := hG'
    have h1 : Fintype.card G ∣ Fintype.card G' := by
      have := Subgroup.card_subgroup_dvd_card φ.range
      rw [Nat.card_eq_fintype_card (α := G')] at this
      rwa [← Nat.card_eq_fintype_card, ← Nat.card_range_of_injective hφ]
    rw [ha] at h1
    exact hl ((Nat.prime_dvd_prime_iff_eq hp (Fact.out : l.Prime)).mp (hp.dvd_of_dvd_pow (h.trans h1))).symm
  obtain ⟨Δm, hΔm⟩ := hKd0 p k Ω hp hU C Cm hC1.1 hCm.1 Δ G hcard j ρ hCov
  obtain ⟨F₂, hF₂, hF₂k⟩ := hKd2 p k Ω hp hU C Cm hC1.1 hCm.1 Δ G hcard j ρ hCov Δm hΔm mul_comm
    L F₁ hSL hFm
  obtain ⟨W, hW1, hW2, hW3, hW4, hW5, hW6⟩ := h1 p k Ω hp hU l hl C hC1 T₀ Φ d η i hJ hT₀ r T hT ι pr hPw hPwK ζ ι₀ Ψ hZt hTl c n hc0 hn πY hπY Δ C' hC2 L F₁ D ks hSL hFm hD hKs hJac hMo
    G G' φ Cm Cm' j j' ρ ρ' χ s v X₀ P X hφ hG' hCm hCm' hCov hCov' hs ho hX₀ hKx hP hCor Δm hΔm
    (hOd Δm hΔm) F₂ hF₂
  exact h2 p k Ω hp hU l hl C hC1 T₀ Φ d η i hJ hT₀ r T hT ι pr hPw hPwK ζ ι₀ Ψ hZt hTl c n hc0 hn πY hπY Δ L F₁ D ks hSL hFm hD hKs hJac G Cm j ρ χ s v X₀ hcard hCm hCov hs ho hX₀ hKx
    Δm hΔm (hOd Δm hΔm) F₂ hF₂ (fun ks₂ hks₂ => (hF₂k D ks ks₂ hD hKs hks₂).1) W hW1 hW2 hW3 hW4 hW5
    hW6 E

end PadicSections.G.Mv
