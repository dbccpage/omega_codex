import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.ArithmeticStage.CoverAndWildPlace
import Gln.AnabelianGeometry.Foundations.WildCovers.EquivariantLift.Statement
import Gln.AnabelianGeometry.Foundations.WildCovers.EquivariantLift.Main

open Matrix

namespace PadicSections
namespace Y

open PadicSections.B

def CoverWildDataForTateData : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F], IsFunField K F →
    GenusGeTwo K F → {V : HPlace K F | V.deg = 1}.Infinite →
  ∃ (p : ℕ) (_ : Fact p.Prime) (k : Type) (_ : Field k) (_ : NumberField k) (FYk FY : Type)
    (_ : Field FYk) (_ : Field FY) (_ : Algebra k FYk) (_ : Algebra (AlgebraicClosure k) FY)
    (_ : Algebra FYk FY) (act : AbsGaloisGroup k → ConstantPreservingAut₃ (AlgebraicClosure k) FY)
    (δ : ConstantPreservingAut₃ (AlgebraicClosure k) FY) (q m : ℕ) (pts : ℕ → HPlace k FYk),
    NumberFieldCoverWithPoints p k FYk FY act δ q m pts ∧
    ∀ (g : ℕ) (φ : TateMod (AlgebraicClosure k) FY p ≃+ (Fin g × Bool → ℤ_[p]))
      (ρ : AbsGaloisGroup k →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p])
      (Dt : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p]) (χ : AbsGaloisGroup k →* ℤ_[p]ˣ),
      CutTate p g k FY act δ φ ρ Dt χ →
      ∃ (m0 : ℕ) (ζ : PadicAlgCl p) (P : Subgroup (AbsGaloisGroup k)) (d : ℕ)
        (κ : Fin d → (P →* (PadicAlgCl p)ˣ))
        (w : ZMod (q ^ m) → Fin d → (Fin g × Bool → PadicAlgCl p)),
        WildOut p g k ρ χ q m m0 Dt ζ P d κ w

theorem wildCoverExists_of_coverWildData (hW1 : WildCharactersCommutantModP) (h : CoverWildDataForTateData) : WildCoverExists := by
  intro K F _ _ _ _ hF hg hinf
  obtain ⟨p, hp, k, _, _, FYk, FY, _, _, _, _, _, act, δ, q, m, pts, hY, hT⟩ := h K F hF hg hinf
  refine ⟨p, hp, k, inferInstance, inferInstance, FYk, FY, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, act, δ, q, m, pts, hY, ?_⟩
  intro g φ ρ Dt χ hTa
  obtain ⟨m0, ζ, P, d, κ, w, hW⟩ := hT g φ ρ Dt χ hTa
  exact ⟨m0, ζ, P, d, κ, w, hW, hW1 p g k ρ χ q m m0 Dt ζ P d κ w hW⟩

theorem Lay_wild (h : CoverWildDataForTateData) : WildCoverExists :=
  wildCoverExists_of_coverWildData wildCharactersCommutantModP_holds h

end Y
end PadicSections
