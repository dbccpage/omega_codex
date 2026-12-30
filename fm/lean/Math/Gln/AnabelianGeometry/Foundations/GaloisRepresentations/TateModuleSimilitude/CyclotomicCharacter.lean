import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TateModulePairing.Part02

noncomputable section

open Classical

namespace PadicSections
namespace G
namespace LAdicCyclotomicCharacter

open PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {l : ℕ} [hl : Fact l.Prime] {ζ : ℕ → Ω}

theorem cyc (hζ : IsCompatibleRootsOfUnity₄ l ζ) (σ : Ω ≃ₐ[K] Ω) : ∃ χ : ℤ_[l], χ ≠ 0 ∧ ∀ j, ∃ c : ℕ,
    σ (ζ j) = ζ j ^ c ∧ χ - (c : ℤ_[l]) ∈ Ideal.span {(l : ℤ_[l]) ^ j} := by
  have hex : ∀ j, ∃ m, σ (ζ j) = ζ j ^ m := by
    intro j
    haveI : NeZero (l ^ j) := ⟨pow_ne_zero _ hl.out.ne_zero⟩
    obtain ⟨m, -, hm⟩ := (hζ j).1.eq_pow_of_pow_eq_one (ξ := σ (ζ j))
      (by rw [← map_pow, (hζ j).1.pow_eq_one, map_one])
    exact ⟨m, hm.symm⟩
  choose c hc using hex
  have hcomp : ∀ j, (l : ℤ) ^ j ∣ ((c (j + 1) : ℕ) : ℤ) - (c j : ℕ) := by
    intro j
    apply PadicSections.G.PairingDiscreteLogarithmMatrix.zeta_inj hζ
    rw [← hc j, ← (hζ j).2, map_pow, hc (j + 1), ← pow_mul, ← pow_mul, mul_comm]
  obtain ⟨χ, hχ⟩ := PadicSections.G.PadicSpanTelescoping.padicInt_exists_limit_of_int_compatible (l := l) (fun j => (c j : ℤ)) hcomp
  refine ⟨χ, ?_, fun j => ⟨c j, hc j, by simpa using hχ j⟩⟩
  rintro rfl
  have h1 : ((c 1 : ℕ) : ZMod (l ^ 1)) = ((0 : ℕ) : ZMod (l ^ 1)) := by
    apply PadicInt.zmod_congr_of_sub_mem_span 1 0
    · simpa using hχ 1
    · simp
  have h2 := PadicSections.G.WeilPairingData.zeta_congr hζ 1 _ _ h1
  rw [pow_zero, ← hc 1] at h2
  have h3 : ζ 1 = 1 := σ.injective (by rw [h2, map_one])
  exact (hζ 1).1.ne_one (by rw [pow_one]; exact hl.out.one_lt) h3

end LAdicCyclotomicCharacter
end G
end PadicSections
