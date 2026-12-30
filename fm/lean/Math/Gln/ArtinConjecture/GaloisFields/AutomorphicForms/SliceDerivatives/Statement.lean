import Gln.ArtinConjecture.GaloisFields.Statements.Slices.SliceDerivatives
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceDerivativeRegularity
open ArtinGalois.AdelicMeasuresSpectralDensities

def SlPReg {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] {r : ℕ} (Z : Fix k r) (j : ℕ)
    (h : RamanujanSelberg.G k r → ℂ) : Prop :=
  ∀ d : List (LieAlgebraBasisIndex k r), d.length ≤ j → Continuous (der d h) ∧
    (d.length < j → ∀ (a : LieAlgebraBasisIndex k r) (x : RamanujanSelberg.G k r),
      DifferentiableAt ℝ (fun s : ℝ => der d h (x * complexPlaceInclusion₂ a.1 (Matrix.isUnit_exp ((s : ℂ) • a.X)).unit)) 0) ∧
    ∀ g₀ : RamanujanSelberg.G k r, ∃ V ∈ 𝓝 g₀, ∃ B : AdelicUpperUnipotent k r → ℝ, IntegrableOn B Z.DU Z.μU ∧ ∀ᵐ u ∂(Z.μU.restrict Z.DU), ∃ b : RationalGeneralLinear k r → ℝ,
      Summable b ∧ ∑' a, b a ≤ B u ∧ ∀ (a : RationalGeneralLinear k r) (g : RamanujanSelberg.G k r), g ∈ V → ‖der d h (u.1⁻¹ * a.1 * g)‖ ≤ b a

def XSlPDer : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyComplex k] (r : ℕ) (Z : Fix k r) (j : ℕ)
    (h : RamanujanSelberg.G k r → ℂ), SlPReg Z j h → ∀ d : List (LieAlgebraBasisIndex k r), d.length ≤ j →
  der d (Z.P h) = Z.P (der d h) ∧ Continuous (der d (Z.P h)) ∧
  (d.length < j → ∀ (a : LieAlgebraBasisIndex k r) (x : RamanujanSelberg.G k r),
    DifferentiableAt ℝ (fun s : ℝ => der d (Z.P h) (x * complexPlaceInclusion₂ a.1 (Matrix.isUnit_exp ((s : ℂ) • a.X)).unit)) 0)

open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers in
def XSlReg : Prop := ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (n : ℕ), BaseField k →
  ∃ M₁ : ℝ, ∀ M₀ ≥ M₁, ∃ κ₀, ∀ κ ≥ κ₀,
  ∀ l (Φa : RamanujanSelberg.G k (2 * n + 1) → ℂ), Arch l κ Φa → ∀ M, M₀ < M → M < 2 * M₀ → ∀ j : ℕ, (j : ℝ) ≤ M →
    ∀ Φf B (Lv : ℕ) y, 1 ≤ B →
    (∀ s s' : RamanujanSelberg.G k (2 * n + 1), g.InAdelicSymmetricSpace s → g.InAdelicSymmetricSpace s' → (∀ w, cpt w s = cpt w s') → Φf s = Φf s') →
    Size g Φf B Lv y → ∀ r ∈ Finset.Icc 1 n, ∀ t : ValuationSlice k, slice g _ r (Φa * Φf) M t ≠ 0 →
      SlPReg (g.Z r) j (slice g _ r (Φa * Φf) M t)

theorem xSlDer_of (hP : XSlPDer) (hR : XSlReg) : ArtinGalois.AutomorphicHeckeAnalysis.LocalSlicePieces.XSlDer := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.LocalSlicePieces.XSlDer ArtinGalois.AutomorphicHeckeAnalysis.LocalSlicePieces.SlDer
  intro hc k _ _ g n hk
  obtain ⟨M₁, hM₁⟩ := hR hc k g n hk
  refine ⟨M₁, fun M₀ hM₀ => ?_⟩
  obtain ⟨κ₀, hκ₀⟩ := hM₁ M₀ hM₀
  refine ⟨κ₀, fun κ hκ l Φa hA M h1 h2 j hj => ⟨0, fun Φf B Lv y hB hinv hS r hr t ht d hd => ?_⟩⟩
  exact hP k r (g.Z r) j _ (hκ₀ κ hκ l Φa hA M h1 h2 j hj Φf B Lv y hB hinv hS r hr t ht) d hd

open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers in
def SliceArchimedeanSmoothness : Prop := ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (n : ℕ), BaseField k →
  ∃ M₁ : ℝ, ∀ M₀ ≥ M₁, ∃ κ₀, ∀ κ ≥ κ₀,
  ∀ l (Φa : RamanujanSelberg.G k (2 * n + 1) → ℂ), Arch l κ Φa → ∀ M, M₀ < M → M < 2 * M₀ → ∀ j : ℕ, (j : ℝ) ≤ M →
    ∀ Φf B (Lv : ℕ) y, 1 ≤ B →
    (∀ s s' : RamanujanSelberg.G k (2 * n + 1), g.InAdelicSymmetricSpace s → g.InAdelicSymmetricSpace s' → (∀ w, cpt w s = cpt w s') → Φf s = Φf s') →
    Size g Φf B Lv y → ∀ r ∈ Finset.Icc 1 n, ∀ t : ValuationSlice k, slice g _ r (Φa * Φf) M t ≠ 0 →
      ∀ d : List (LieAlgebraBasisIndex k r), d.length ≤ j →
      Continuous (der d (slice g _ r (Φa * Φf) M t)) ∧
      (d.length < j → ∀ (a : LieAlgebraBasisIndex k r) (x : RamanujanSelberg.G k r), DifferentiableAt ℝ (fun s : ℝ =>
        der d (slice g _ r (Φa * Φf) M t) (x * complexPlaceInclusion₂ a.1 (Matrix.isUnit_exp ((s : ℂ) • a.X)).unit)) 0)

open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers in
def XSlDom : Prop := ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (n : ℕ), BaseField k →
  ∃ M₁ : ℝ, ∀ M₀ ≥ M₁, ∃ κ₀, ∀ κ ≥ κ₀,
  ∀ l (Φa : RamanujanSelberg.G k (2 * n + 1) → ℂ), Arch l κ Φa → ∀ M, M₀ < M → M < 2 * M₀ → ∀ j : ℕ, (j : ℝ) ≤ M →
    ∀ Φf B (Lv : ℕ) y, 1 ≤ B →
    (∀ s s' : RamanujanSelberg.G k (2 * n + 1), g.InAdelicSymmetricSpace s → g.InAdelicSymmetricSpace s' → (∀ w, cpt w s = cpt w s') → Φf s = Φf s') →
    Size g Φf B Lv y → ∀ r ∈ Finset.Icc 1 n, ∀ t : ValuationSlice k, slice g _ r (Φa * Φf) M t ≠ 0 →
      ∀ d : List (LieAlgebraBasisIndex k r), d.length ≤ j →
      ∀ g₀ : RamanujanSelberg.G k r, ∃ V ∈ 𝓝 g₀, ∃ B : AdelicUpperUnipotent k r → ℝ, IntegrableOn B (g.Z r).DU (g.Z r).μU ∧ ∀ᵐ u ∂((g.Z r).μU.restrict (g.Z r).DU),
        ∃ b : RationalGeneralLinear k r → ℝ, Summable b ∧ ∑' a, b a ≤ B u ∧ ∀ (a : RationalGeneralLinear k r) (x : RamanujanSelberg.G k r), x ∈ V →
          ‖der d (slice g _ r (Φa * Φf) M t) (u.1⁻¹ * a.1 * x)‖ ≤ b a

theorem xSlReg_of (hS : SliceArchimedeanSmoothness) (hD : XSlDom) : XSlReg := by
  intro hc k _ _ g n hk
  obtain ⟨M₁, hM₁⟩ := hS hc k g n hk
  obtain ⟨M₂, hM₂⟩ := hD hc k g n hk
  refine ⟨max M₁ M₂, fun M₀ hM₀ => ?_⟩
  obtain ⟨κ₁, hκ₁⟩ := hM₁ M₀ (le_of_max_le_left hM₀)
  obtain ⟨κ₂, hκ₂⟩ := hM₂ M₀ (le_of_max_le_right hM₀)
  refine ⟨max κ₁ κ₂, fun κ hκ l Φa hA M h1 h2 j hj Φf B Lv y hB hinv hSz r hr t ht d hd => ?_⟩
  refine ⟨(hκ₁ κ (le_of_max_le_left hκ) l Φa hA M h1 h2 j hj Φf B Lv y hB hinv hSz r hr t ht d hd).1,
    (hκ₁ κ (le_of_max_le_left hκ) l Φa hA M h1 h2 j hj Φf B Lv y hB hinv hSz r hr t ht d hd).2,
    hκ₂ κ (le_of_max_le_right hκ) l Φa hA M h1 h2 j hj Φf B Lv y hB hinv hSz r hr t ht d hd⟩

open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers in
def XSlClopen : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (r : ℕ) (t : ValuationSlice k),
  IsClopen {x : RamanujanSelberg.G k r | ∀ v, avF x v = RamanujanSelberg.q v.1 ^ (-t v)}


end ArtinGaloisProofs.SliceDerivativeRegularity
