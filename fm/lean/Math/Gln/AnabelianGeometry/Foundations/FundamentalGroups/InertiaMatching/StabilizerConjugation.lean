import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaMatching.Reduction

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

def movedTowerPlace (σ : fullTowerGaloisGroup k L A l) (W : fullTowerPlace k L A l) : fullTowerPlace k L A l :=
  ⟨W.1.comap (σ.symm : maximalProLExtension k L A l →+* maximalProLExtension k L A l), by
    refine ⟨fun h => W.2.1 ?_, fun c => ?_⟩
    · ext x
      refine ⟨fun _ => trivial, fun _ => ?_⟩
      have hx : σ x ∈ W.1.comap (σ.symm : maximalProLExtension k L A l →+* maximalProLExtension k L A l) := by
        rw [h]; trivial
      rw [ValuationSubring.mem_comap] at hx
      simpa using hx
    · rw [ValuationSubring.mem_comap]
      have : (σ.symm : maximalProLExtension k L A l →+* maximalProLExtension k L A l) (algebraMap L (maximalProLExtension k L A l) (algebraMap k L c)) =
          algebraMap L (maximalProLExtension k L A l) (algebraMap k L c) := σ.symm.commutes _
      rw [this]
      exact W.2.2 c⟩

theorem movedTowerPlace_val (σ : fullTowerGaloisGroup k L A l) (W : fullTowerPlace k L A l) :
    (movedTowerPlace σ W).1 = W.1.comap (σ.symm : maximalProLExtension k L A l →+* maximalProLExtension k L A l) := rfl

theorem placeMatchingOfInertia_conj (σ : fullTowerGaloisGroup k L A l) (W W₂ : fullTowerPlace k L A l)
    (h : W₂.1 = W.1.comap (σ.symm : maximalProLExtension k L A l →+* maximalProLExtension k L A l)) :
    twStab W₂ = (twStab W).map (MulAut.conj σ).toMonoidHom := by
  ext τ
  rw [Subgroup.mem_map]
  constructor
  · intro hτ
    refine ⟨σ⁻¹ * τ * σ, ?_, ?_⟩
    · intro b
      have := hτ (σ b)
      rw [h, ValuationSubring.mem_comap, ValuationSubring.mem_comap] at this
      simpa [AlgEquiv.aut_inv, AlgEquiv.mul_apply] using this
    · simp [mul_assoc]
  · rintro ⟨ρ, hρ, rfl⟩ a
    rw [h, ValuationSubring.mem_comap, ValuationSubring.mem_comap]
    have := hρ (σ.symm a)
    simpa [AlgEquiv.aut_inv, AlgEquiv.mul_apply] using this

end G
end PadicSections

end
