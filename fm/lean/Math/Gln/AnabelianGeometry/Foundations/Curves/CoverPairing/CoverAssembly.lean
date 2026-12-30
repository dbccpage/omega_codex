import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CoverPairing.Part01
import Gln.AnabelianGeometry.Foundations.Curves.CoverEigenforms.Part01
import Gln.AnabelianGeometry.Foundations.Curves.CoverPairing.NormWithLatticeError
import Gln.AnabelianGeometry.Foundations.Curves.CoverPairing.CoverStatement

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.G.ThetaVarieties

theorem dotProductNormCover_of_covP_nrmZ (hCartierInjectiveOffSection : CartierInjectiveOffSection) (hOdL : OdL) (hCovP : CoverPairingProperty) (hNrm : NormBoundWithLatticeError) : DotProductNormCover := by
  intro p k Ω _ _ _ hp hU l _ hl C C' hC1 hC2 T₀ Φ d η i hJ hT₀ r T hT ι pr hPw hPwK ζ ι₀ Ψ hZt hTl c n hc0 hn hDns π' hMor hWC πY hπY L F₁ Δ D ks hSL hFm hD hKs hJac F₁' Δ' ks' hFm' hKs' E c' τ hτ0
  obtain ⟨m₁, f₁, hf₁, hm₁, hf₁0, hInj⟩ := hCartierInjectiveOffSection p k Ω hp hU l hl C hC1 T₀ Φ d η i hJ hT₀ r T hT ι pr hPw hPwK ζ ι₀ Ψ hZt hTl c n hc0 hn πY hπY Δ
  obtain ⟨τ₁, hτ₁0, hτ₁⟩ := hDns m₁ hm₁ f₁ hf₁ hf₁0
  have h0 : (0 : Fin (2 * C.g) → ℤ_[l]) ∉ τ ∪ τ₁ := by
    simp only [Finset.mem_union, not_or]; exact ⟨hτ0, hτ₁0⟩
  obtain ⟨G, G', _, _, _, _, φ, Cm, Cm', j, j', ρ, ρ', χ, s, v, X₀, P, X, hφ, hG', hCm, hCm', hCov,
    hCov', hs, ho, hτv, hX₀, hKx, hψ, hP, hCor⟩ := hWC _ h0
  have hlp : ¬ l ∣ p := fun h => hl ((Nat.prime_dvd_prime_iff_eq (Fact.out : l.Prime) hp).mp h)
  have hcard : ¬ p ∣ Fintype.card G := by
    intro h
    obtain ⟨a, ha⟩ := hG'
    have h1 : Fintype.card G ∣ Fintype.card G' := by
      have := Subgroup.card_subgroup_dvd_card φ.range
      rw [Nat.card_eq_fintype_card (α := G')] at this
      rwa [← Nat.card_eq_fintype_card, ← Nat.card_range_of_injective hφ]
    rw [ha] at h1
    exact hl ((Nat.prime_dvd_prime_iff_eq hp (Fact.out : l.Prime)).mp (hp.dvd_of_dvd_pow (h.trans h1))).symm
  have hOd := hOdL p k Ω hp hU l hl C hC1 T₀ Φ d η i hJ hT₀ r T hT ι pr hPw hPwK ζ ι₀ Ψ hZt hTl c n hc0 hn πY hπY Δ f₁ hInj τ₁ hτ₁ G Cm j ρ χ s v X₀ hcard hCm hCov hs ho
    (fun t ht => hτv t (Finset.mem_union_right _ ht)) hX₀ hKx
  obtain ⟨a, v'', w, ha, hw, hx⟩ := hCovP p k Ω hp hU l hl C C' hC1 hC2 T₀ Φ d η i hJ hT₀ r T hT ι pr hPw hPwK ζ ι₀ Ψ hZt hTl c n hc0 hn π' hMor πY hπY L F₁ Δ D ks hSL hFm hD hKs hJac F₁' Δ' ks' hFm' hKs' G G' φ Cm Cm' j j'
    ρ ρ' χ s v X₀ P X hφ hG' hCm hCm' hCov hCov' hs ho hX₀ hKx hψ hP hCor hOd E c'
  exact ⟨((p : ℚ_[l]) ^ E)⁻¹ • v'', fun t ht => hNrm l _ a p E n ha hlp t v v'' w hw
    (hτv t (Finset.mem_union_left _ ht)), hx⟩

end PadicSections.G.Mv
