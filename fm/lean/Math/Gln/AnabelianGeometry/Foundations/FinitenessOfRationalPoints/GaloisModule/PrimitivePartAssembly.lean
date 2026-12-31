import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.GaloisModule.ContinuousDeckTransformation
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.ArithmeticStage.WildPlacePrimitiveSubspaces

open Matrix

namespace PadicSections
namespace B

def PrimitivePartDeckConjunction : Prop := InnerPrimitiveModuleStableCts ∧ DeckCocyclePrimitivePartCts ∧ DeckCocycleNormKummerRigidity

theorem galOut_of_continuousDeckTransformation (hS : PrimitivePartDeckConjunction) (p : ℕ) [Fact p.Prime] (g : ℕ) (k : Type) [Field k]
    [CharZero k] (S : Finset ℕ) (Fg : Type) [Group Fg] [TopologicalSpace Fg]
    [IsTopologicalGroup Fg] (x : Fin g × Bool → Fg) (α : AbsGaloisGroup k →* MulAut Fg) (Y : Type)
    (pt : ℕ → Y) (c : ℕ → AbsGaloisGroup k → Fg) (ab : Fg → S9T p g)
    (ρ : AbsGaloisGroup k →* Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p])
    (Dt : Matrix (Fin g × Bool) (Fin g × Bool) ℤ_[p])
    (B : Matrix (Fin g × Bool) (Fin g × Bool) (PadicAlgCl p)) (χ : AbsGaloisGroup k →* ℤ_[p]ˣ)
    (q m m0 : ℕ) (ζ : PadicAlgCl p) (P : Subgroup (AbsGaloisGroup k)) (d : ℕ)
    (κ : Fin d → (P →* (PadicAlgCl p)ˣ))
    (w : ZMod (q ^ m) → Fin d → (Fin g × Bool → PadicAlgCl p)) (δ : MulAut Fg)
    (Cr : ContinuousAutomorphismCorner p g Fg ab)
    (hI : W_In p g k S Fg x α Y pt c ab ρ Dt B χ) (hW : WildOut p g k ρ χ q m m0 Dt ζ P d κ w)
    (hNO : PrimitiveStableSubmoduleExclusion p g k ρ χ q m d Dt w) (hDk : IsContinuousDeckTransformation α ab Dt q m δ)
    (hId : CornerModuleIdempotentConditionCts Cr α ρ P Dt q m δ)
    (hCl : ∀ (c₀ : AbsGaloisGroup k → Fg) (α' : AbsGaloisGroup k →* MulAut Fg) (φ : ℕ → ℕ),
      IsUnramifiedSectionLimit S α c c₀ α' φ → InnerCornersFormSubmoduleCts Cr α' ρ)
    (hTop : SectionClassesContinuity c ab ρ) (hKuG : KummerConditionOnKernel S α c ab ρ Dt q m δ) (hW1 : NoMapToPrimitivePartModP ρ P Dt q m) :
    GalOut2 p g k S Fg α c ab ρ χ q m d Dt w := by
  obtain ⟨h1, h2, hK⟩ := hS
  have hKu : DeckCocycleKummerRigidity S α c ab ρ Dt q m δ :=
    hK p g k S Fg x α Y pt c ab ρ Dt B χ q m m0 ζ P d κ w δ hI hW hDk hTop hW1 hKuG
  refine ⟨hNO, fun c₀ α' φ l1 l2 l3 l4 l5 => ?_⟩
  have hL : IsUnramifiedSectionLimit S α c c₀ α' φ := ⟨l1, l2, l3, l4, l5⟩
  obtain ⟨Wl, hi, hv, hs, h0⟩ := h1 p g k S Fg x α Y pt c ab ρ Dt B χ q m m0 ζ P d κ w δ Cr
    hI hW hDk hId c₀ α' φ hL (hCl c₀ α' φ hL)
  refine ⟨Wl, hi, hv, hs, fun hb => ?_⟩
  exact h2 p g k S Fg x α Y pt c ab ρ Dt B χ q m m0 ζ P d κ w δ hI hW hDk hTop hKu hW1 c₀ α' φ hL
    (h0 hb)

end B
end PadicSections
