import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Slices.SliceCount
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Slices.PoincareInvariance
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical
noncomputable section

namespace ArtinGaloisProofs.SliceMinorEstimates
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers
def colMix {k : Fld} [NumberField k] [IsCMField k] {N r : ℕ} (h : 2 * r < N) (u : RamanujanSelberg.G k r)
    (f : QL.OffBlockIndex N r → RamanujanSelberg.Ad k) : QL.OffBlockIndex N r → RamanujanSelberg.Ad k := fun p =>
  if hp : p.1.1.val < r then ∑ m : Fin r, u.val ⟨p.1.1.val, hp⟩ m * f ⟨(Fin.castLE (by omega) m, p.1.2), by
    obtain ⟨q1, q2, q3, q4⟩ := p.2
    refine ⟨?_, q2, ?_, ?_⟩
    · rw [Fin.lt_def]; simp only [Fin.val_castLE]; omega
    · simp only [Fin.val_castLE]; omega
    · simp only [Fin.val_castLE]; omega⟩ else f p
end ArtinGaloisProofs.SliceMinorEstimates

namespace ArtinGalois.AutomorphicHeckeAnalysis.SliceLevelInvariance
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGaloisProofs.SliceMinorEstimates

def Inv : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (n r : ℕ) (h1 : 1 ≤ r) (h2 : r ≤ n)
  (Φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (u : RamanujanSelberg.G k r), (∀ i j, (u.val i j).1 = if i = j then 1 else 0) → (∀ v, cpt v u ∈ RamanujanSelberg.KO v r) →
  (∀ s, g.InAdelicSymmetricSpace s → Φ (g.act s (GlobalChoices.un (blk u.val))) = Φ s) → ∀ a : RamanujanSelberg.G k r,
  (∀ b : (QL.InertMiddleCoordinates (2 * n + 1) r → AntiInvariantAdeles g.c) × (QL.OffBlockIndex (2 * n + 1) r → RamanujanSelberg.Ad k),
    Φ (g.act (GlobalChoices.un (adelicSliceBasePoint (2 * n + 1) r)) (GlobalChoices.un (blk a.val) * GlobalChoices.un (SliceUnipotent g.c b))) ≠ 0 →
    g.ψ (∑ m : Fin r, ((u⁻¹).val ⟨r - 1, by omega⟩ m - if m.val = r - 1 then 1 else 0) *
      SliceUnipotent g.c b (Fin.castLE (by omega) m) ⟨r, by omega⟩) = 1) →
  g.H _ r Φ ab (a * u) = g.H _ r Φ ab a

def Psi : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (n : ℕ), BaseField k → ∃ O C : ℝ,
  ∀ Φf B (Lv : ℕ) y, Size g Φf B Lv y → ∀ (r : ℕ) (h1 : 1 ≤ r) (h2 : r ≤ n) (t : ValuationSlice k),
    ∃ (L₀ : ℕ) (Sg : Finset (RamanujanSelberg.Pl k)), 0 < L₀ ∧ (L₀ : ℝ) ≤ C * (Lv * max 1 t.Q) ^ O ∧
    ∀ (a : RamanujanSelberg.G k r) (b : (QL.InertMiddleCoordinates (2 * n + 1) r → AntiInvariantAdeles g.c) × (QL.OffBlockIndex (2 * n + 1) r → RamanujanSelberg.Ad k)),
      (∀ v, avF a v = RamanujanSelberg.q v.1 ^ (-t v)) →
      Φf (g.act (GlobalChoices.un (adelicSliceBasePoint (2 * n + 1) r)) (GlobalChoices.un (blk a.val) * GlobalChoices.un (SliceUnipotent g.c b))) ≠ 0 →
      ∀ c : Fin r → RamanujanSelberg.Ad k, (∀ m, (c m).1 = 0 ∧ ∀ w, ‖(c m).2 w‖ ≤ 1 ∧ (w ∈ Sg → ‖(c m).2 w‖ ≤ ‖(L₀ : w.adicCompletion k)‖)) →
      g.ψ (∑ m : Fin r, c m * SliceUnipotent g.c b (Fin.castLE (by omega) m) ⟨r, by omega⟩) = 1

def InvM : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (μ : Measure (RamanujanSelberg.Ad k)), μ.IsAddHaarMeasure →
  ∀ (N r : ℕ) (h : 2 * r < N) (u : RamanujanSelberg.G k r), (∀ i j, (u.val i j).1 = if i = j then 1 else 0) → (∀ v, cpt v u ∈ RamanujanSelberg.KO v r) →
  ∃ e : (QL.OffBlockIndex N r → RamanujanSelberg.Ad k) ≃ᵐ (QL.OffBlockIndex N r → RamanujanSelberg.Ad k), ⇑e = colMix h u ∧
    MeasurePreserving e (Measure.pi fun _ => μ) (Measure.pi fun _ => μ)

end ArtinGalois.AutomorphicHeckeAnalysis.SliceLevelInvariance
