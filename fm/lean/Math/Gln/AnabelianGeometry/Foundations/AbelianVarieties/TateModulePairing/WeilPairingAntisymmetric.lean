import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TateModulePairing.WeilPairingMatrix
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TateModulePairing.Statement

noncomputable section

open Classical

namespace PadicSections
namespace G
namespace WeilPairingAntisymmetry

open PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.WeilPairingBilinear₂ PadicSections.G.WeilPairingData PadicSections.G.PairingDiscreteLogarithmMatrix PadicSections.G.WeilPairingFormula Matrix

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {T : ThetaVarietyData K Ω} {l : ℕ} [hl : Fact l.Prime]
  {ζ : ℕ → Ω} {n : Type} [Fintype n] {ι : (n → ℚ_[l]) →+ ThetaQuotientGroup T}

theorem weilPairing_mul_swap_eq_one (hP : WeilPairingHypotheses T ζ ι) (j : ℕ) {A B : T.M} (hA : A ∈ T.TorsionPreimageSubgroup (l ^ j)) (hB : B ∈ T.TorsionPreimageSubgroup (l ^ j)) :
    T.ee (l ^ j) A B * T.ee (l ^ j) B A = 1 := by
  have bj := hP.bil j
  have hAB := (T.TorsionPreimageSubgroup (l ^ j)).add_mem hA hB
  have := hP.pairing_self₂ j _ hAB
  rw [(bj.add _ _ _ hA hB hAB).1, (bj.add _ _ _ hA hB hA).2, (bj.add _ _ _ hA hB hB).2,
    hP.pairing_self₂ j _ hA, hP.pairing_self₂ j _ hB, one_mul, mul_one] at this
  exact this

theorem weilPairingMatrix_transpose_eq_neg (hP : WeilPairingHypotheses T ζ ι) : (Psi ζ ι : Matrix n n ℤ_[l])ᵀ = -(Psi ζ ι : Matrix n n ℤ_[l]) := by
  ext i i'
  show Psi ζ ι i' i = -(Psi ζ ι i i')
  rw [eq_neg_iff_add_eq_zero]
  apply PadicSections.G.PadicSpanTelescoping.eq_zero_of_all
  intro j
  have hk : (l : ℤ) ^ j ∣ ((0 : ℕ) : ℤ) - ((kk ζ ι j i' i + kk ζ ι j i i' : ℕ) : ℤ) := by
    apply zeta_inj hP.zt
    rw [pow_add, pow_pairingExponent_eq_weilPairing hP, pow_pairingExponent_eq_weilPairing hP, weilPairing_mul_swap_eq_one hP j (Apt_mem hP j i') (Apt_mem hP j i), pow_zero]
  have h1 := Psi_spec hP j i' i
  have h2 := Psi_spec hP j i i'
  have h3 := PadicSections.G.PadicSpanTelescoping.int_mem_span _ j hk
  have : Psi ζ ι i' i + Psi ζ ι i i' =
      (Psi ζ ι i' i - ((kk ζ ι j i' i : ℕ) : ℤ_[l])) + (Psi ζ ι i i' - ((kk ζ ι j i i' : ℕ) : ℤ_[l])) -
        ((((0 : ℕ) : ℤ) - ((kk ζ ι j i' i + kk ζ ι j i i' : ℕ) : ℤ) : ℤ) : ℤ_[l]) := by
    push_cast; ring
  rw [this]
  exact Ideal.sub_mem _ (Ideal.add_mem _ h1 h2) h3

theorem span_one : Ideal.span {(l : ℤ_[l]) ^ 1} = IsLocalRing.maximalIdeal ℤ_[l] := by
  rw [pow_one, PadicInt.maximalIdeal_eq_span_p]

end WeilPairingAntisymmetry
end G
end PadicSections
