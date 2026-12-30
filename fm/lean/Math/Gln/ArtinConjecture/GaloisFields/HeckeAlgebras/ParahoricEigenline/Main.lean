import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.ParahoricEigenline.Line
set_option autoImplicit false
open scoped Classical
open ArtinGalois.CyclicBaseChangeInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
noncomputable section
namespace ArtinGalois.ParahoricJacquetModule

theorem twoBlockEigenspaceLineOfJacquet_holds : TwoBlockEigenspaceLineOfJacquet := by
  intro l4 f41 p _ hp ι a ε r hL x b σ hg hq ϖ χ hχ Φ hΦ
  have hb : 2 * b + 1 - (b + 1) = b := by omega
  have key := ArtinGaloisProofs.f43.line (i := b + 1) (n := 2 * b + 1) (Φ := Φ) hp hL l4 f41 hg hq hχ hΦ (by omega) (by omega)
  have hS : ArtinGaloisProofs.f43.SelectedSpanningSet σ ι (b + 1) ϖ χ = {v | v ∈ InvertiblePartEigenspace σ (b + 1) 1 ϖ χ ∧ ∃ cp cm : ℕ → ℂ,
      RootsCong ι (x.q : ℝ) (b + 1) (fun j => ((j : ℝ) * (j - 1) / 2 - j * b)) cp 1 ∧
      RootsCong ι (x.q : ℝ) b (fun j => ((j : ℝ) * (j + 1) / 2)) cm (-1) ∧
      (∀ j, 1 ≤ j → j ≤ b + 1 → GEv (hkJ σ (b + 1) χ (ArtinGalois.CyclicBaseChangeInputs.lp j ϖ)) (cp j) v) ∧
      (∃ cz : ℂ, cz ≠ 0 ∧ GEv (centralBlockOperator σ (b + 1) ϖ) cz v ∧ ∀ j, 1 ≤ j → j ≤ b →
        GEv (hkJ σ (b + 1) χ (ArtinGalois.CyclicBaseChangeInputs.lp (b + 1) ϖ * ArtinGalois.CyclicBaseChangeInputs.lm (b + 1) j ϖ)) (cz * cm j) v) ∧ cp 0 = 1 ∧ cm 0 = 1} := by
    unfold ArtinGaloisProofs.f43.SelectedSpanningSet
    rw [hb]
    rfl
  rw [hS] at key
  exact key

end ArtinGalois.ParahoricJacquetModule
