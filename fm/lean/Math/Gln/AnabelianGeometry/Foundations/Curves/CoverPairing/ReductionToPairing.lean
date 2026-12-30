import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CoverPairing.CoverStatement
import Gln.AnabelianGeometry.Foundations.Curves.CoverPairing.PairingStatement
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part18

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.G.ThetaVarieties

theorem not_dvd_card_of_injective {G G' : Type} [Group G] [Fintype G] [Group G'] [Fintype G'] (p l : ℕ)
    (hp : p.Prime) (hl' : l.Prime) (hl : l ≠ p) (φ : G →* G') (hφ : Function.Injective φ)
    (hG' : ∃ a : ℕ, Fintype.card G' = l ^ a) : ¬ p ∣ Fintype.card G ∧ ¬ p ∣ Fintype.card G' := by
  obtain ⟨a, ha⟩ := hG'
  have h1 : Fintype.card G ∣ Fintype.card G' := by
    have := Subgroup.card_subgroup_dvd_card φ.range
    rw [Nat.card_eq_fintype_card (α := G')] at this
    rwa [← Nat.card_eq_fintype_card, ← Nat.card_range_of_injective hφ]
  have h2 : ¬ p ∣ Fintype.card G' := by
    intro h
    rw [ha] at h
    exact hl ((Nat.prime_dvd_prime_iff_eq hp hl').mp (hp.dvd_of_dvd_pow h)).symm
  exact ⟨fun h => h2 (h.trans h1), h2⟩

theorem coverPairingProperty_of (hKd0 : CoverDifferentialsFirstProperty) (hKd2 : CoverDifferentialsThirdProperty) (hKsE : KsE) (hPPk : PPk) (h1 : CoverPairingOnTwoCovers) : CoverPairingProperty := by
  intro p k Ω _ _ _ hp hU l _ hl C C' hC1 hC2 T₀ Φ d η i hJ hT₀ r T hT ι pr hPw hPwK ζ ι₀ Ψ hZt hTl c n hc0 hn π' hMor πY hπY L F₁ Δ D ks hSL hFm hD hKs hJac F₁' Δ' ks' hFm' hKs' G G' _ _ _ _ φ Cm Cm' j j'
    ρ ρ' χ s v X₀ P X hφ hG' hCm hCm' hCov hCov' hs ho hX₀ hKx hψ hP hCor hOd E c'
  obtain ⟨hcard, hcard'⟩ := not_dvd_card_of_injective p l hp (Fact.out : l.Prime) hl φ hφ hG'
  obtain ⟨Δm, hΔm⟩ := hKd0 p k Ω hp hU C Cm hC1.1 hCm.1 Δ G hcard j ρ hCov
  obtain ⟨Δm', hΔm'⟩ := hKd0 p k Ω hp hU C' Cm' hC2.1 hCm'.1 Δ' G' hcard' j' ρ' hCov'
  obtain ⟨F₂, hF₂, hF₂k⟩ := hKd2 p k Ω hp hU C Cm hC1.1 hCm.1 Δ G hcard j ρ hCov Δm hΔm mul_comm
    L F₁ hSL hFm
  obtain ⟨F₂', hF₂', hF₂k'⟩ := hKd2 p k Ω hp hU C' Cm' hC2.1 hCm'.1 Δ' G' hcard' j' ρ' hCov' Δm' hΔm' mul_comm
    L F₁' hSL hFm'
  obtain ⟨ks₂, hks₂, -⟩ := (hKsE p k Ω hp hU Cm hCm.1 Δm L F₂ hSL hF₂).1 D hD
  obtain ⟨ks₂', hks₂', -⟩ := (hKsE p k Ω hp hU Cm' hCm'.1 Δm' L F₂' hSL hF₂').1 D hD
  obtain ⟨A₀, B₀, hne, hPQ, hpair⟩ := hPPk p k Ω hp hU Cm hCm.1 Δm Cm' hCm'.1 Δm' P hP hCm hJac L F₂ F₂'
    hSL hF₂ hF₂' G ρ (ρ'.comp φ) (rm l s χ) hcard (fun g => hCov.2.2.2.1 g)
    (fun g => hCov'.2.2.2.1 (φ g)) (hOd Δm hΔm) X hCor
  have hk := hF₂k D ks ks₂ hD hKs hks₂
  have hk' := hF₂k' D ks' ks₂' hD hKs' hks₂'
  exact h1 p k Ω hp hU l hl C C' hC1 hC2 T₀ Φ d η i hJ hT₀ r T hT ι pr hPw hPwK ζ ι₀ Ψ hZt hTl c n hc0 hn π' hMor πY hπY L F₁ Δ D ks hSL hFm hD hKs hJac F₁' Δ' ks' hFm' hKs' G G' φ Cm Cm' j j'
    ρ ρ' χ s v X₀ P X hφ hG' hCm hCm' hCov hCov' hs ho hX₀ hKx hψ hP hCor Δm Δm' hΔm hΔm' (hOd Δm hΔm)
    F₂ F₂' hF₂ hF₂' ks₂ ks₂' hks₂ hks₂' hk.1 hk.2 hk'.1 hk'.2 A₀ B₀ hne hPQ
    (hpair D ks₂ ks₂' hD hks₂ hks₂') E c'

end PadicSections.G.Mv
