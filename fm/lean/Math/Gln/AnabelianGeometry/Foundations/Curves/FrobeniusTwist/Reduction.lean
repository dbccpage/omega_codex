import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part18

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def FrobeniusPowersSepClosed : Prop :=
  ∀ (p : ℕ) (k : Type) [Field k], p.Prime → CharP k p → ∀ L : Subfield k, SL p L → IsSeparableOverFinitelyGenerated L →
    Lpw p 0 L = L ∧ ∀ i : ℕ, SL p (Lpw p i L) ∧ IsSeparableOverFinitelyGenerated (Lpw p i L) ∧ Lpw p 1 (Lpw p i L) = Lpw p (i + 1) L

def KodairaSpencerVanishingTransfer : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω → ∀ C : Cv k Ω, C.IsCurveModel →
    2 ≤ C.g → ∀ L : Subfield k, SL p L → IsSeparableOverFinitelyGenerated L → ∀ (i : ℕ) (F : Subfield C.F), IsFormOver₂ C (Lpw p i L) F →
    ∀ (C₁ : Cv k Ω) (j : C.F →ₐ[Ω] C₁.F) (Δ₁ : CoordinateDerivation₂ C₁), C₁.IsCurveModel → IsFrobeniusTwistMap k p i C C₁ j →
    (∀ (F₂ : Subfield C₁.F) (D : Ω → Ω) (ks : C₁.F → Ω), IsFormOver₂ C₁ L F₂ → DerOn (iO L) D →
      IsKodairaSpencerMapAlongForm Δ₁ L F₂ D ks → ∀ q ∈ B.LSp (2 • Δ₁.K₀), ks q = 0) →
    ∀ (Δ : CoordinateDerivation₂ C) (D : Ω → Ω) (ks : C.F → Ω), DerOn (iO (Lpw p i L)) D → IsKodairaSpencerMapAlongForm Δ (Lpw p i L) F D ks →
      ∀ q ∈ B.LSp (2 • Δ.K₀), ks q = 0

theorem frobeniusUntwisting_of_parts (hU1 : U1) (hUe : CurveFormAuxiliaryB) (hLp : FrobeniusPowersSepClosed) (hTr : KodairaSpencerVanishingTransfer) : Unt := by
  intro p k Ω _ _ _ hp hU C hC hg L F₁ hSL hAr hF hMo
  by_contra hne
  push Not at hne
  have hv : ∀ (n : ℕ) (F : Subfield C.F), IsFormOver₂ C (Lpw p n L) F → ∀ (Δ : CoordinateDerivation₂ C) (D : Ω → Ω) (ks : C.F → Ω),
      DerOn (iO (Lpw p n L)) D → IsKodairaSpencerMapAlongForm Δ (Lpw p n L) F D ks → ∀ q ∈ B.LSp (2 • Δ.K₀), ks q = 0 := by
    intro n F hFn
    obtain ⟨C₁, j, Δ₁, hC₁, hT, hz⟩ := hne n
    exact hTr p k Ω hp hU C hC hg L hSL hAr n F hFn C₁ j Δ₁ hC₁ hT
      (fun F₂ D ks h1 h2 h3 q hq => hz F₂ D ks h1 h2 h3 q hq)
  have hchar : CharP k p := hU.1
  obtain ⟨h0, hLi⟩ := hLp p k hp hchar L hSL hAr
  have step : ∀ (n : ℕ) (F : Subfield C.F), IsFormOver₂ C (Lpw p n L) F →
      ∃ F' : Subfield C.F, F' ≤ F ∧ IsFormOver₂ C (Lpw p (n + 1) L) F' := by
    intro n F hFn
    obtain ⟨hS, hA, he⟩ := hLi n
    obtain ⟨F', hle, hF'⟩ := hU1 p k Ω hp hU C hC hg (Lpw p n L) F hS hA hFn (hv n F hFn)
    exact ⟨F', hle, he ▸ hF'⟩
  choose f hf using step
  have hF0 : IsFormOver₂ C (Lpw p 0 L) F₁ := by rw [h0]; exact hF
  let ch : (n : ℕ) → {F : Subfield C.F // IsFormOver₂ C (Lpw p n L) F} := fun n =>
    Nat.rec ⟨F₁, hF0⟩ (fun n s => ⟨f n s.1 s.2, (hf n s.1 s.2).2⟩) n
  exact hUe p k Ω hp hU C hC hg L hSL hAr (fun n => (ch n).1) (fun n => (hf n (ch n).1 (ch n).2).1)
    (fun n => (ch n).2) hMo

end PadicSections.G.Mv
