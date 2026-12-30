import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitPlaceTestFunction.AdelicBounds
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitPlaceTestFunction.SupportBound
set_option autoImplicit false
open NumberField IsDedekindDomain ArtinGalois.PW ArtinGalois.AutomorphicHeckeAnalysis.Sx
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitSupportComparison

theorem bridge_w {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] (g : ArtinGalois.SliceCentralCharacter.GlobalChoices k) (n : ℕ) (v : (places k).V)
    (h : (places k).split v) (w : RamanujanSelberg.Pl k) (hw : w = v.1)
    (Φ : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (w.adicCompletion k) → ℂ) (B : ℝ) (a : ℕ) (y : ℕ → ℝ)
    (hP : SplitLocalBounds (x := LocalCorrespondence.lf w) Φ B a y) :
    LocalFactorBounds n g (fun s => Φ (ArtinGalois.AutomorphicAnalyticInputs.cpt w s).val) v B a y ∧
    (∀ r b, CornerLoc (x := LocalCorrespondence.lf w) Φ r b → CornerInv n g (fun s => Φ (ArtinGalois.AutomorphicAnalyticInputs.cpt w s).val) v r b) ∧
    ∀ (C : ℝ) (e : ℕ), (∀ s, Φ s ≠ 0 → ∃ z : (w.adicCompletion k)ˣ, ∀ a b : Fin (2 * n + 1),
        ‖((z : w.adicCompletion k) • s) a b‖ ≤ ((LocalCorrespondence.lf w).q : ℝ) ^ (C + (e : ℝ) * ((b.val : ℝ) - a.val)) ∧
        ‖((z : w.adicCompletion k)⁻¹ • s⁻¹) a b‖ ≤ ((LocalCorrespondence.lf w).q : ℝ) ^ (C + (e : ℝ) * ((b.val : ℝ) - a.val))) →
      ∀ s, g.InAdelicSymmetricSpace s → Φ (ArtinGalois.AutomorphicAnalyticInputs.cpt w s).val ≠ 0 → ∃ z : (RamanujanSelberg.Ad k)ˣ, z.val * g.c z.val = 1 ∧
        (∀ w ∉ above v, z.val.2 w = 1) ∧ z.val.1 = 1 ∧ ∀ w ∈ above v, ∀ a b : Fin (2 * n + 1),
          ‖(ArtinGalois.AutomorphicAnalyticInputs.cpt w (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * s)).val a b‖ ≤
            (((places k).q v : ℕ) : ℝ) ^ (C + (e : ℝ) * ((b.val : ℝ) - a.val)) := by
  subst hw
  exact ⟨adelicBounds_core g n v h Φ B a y hP, fun r b hC => corner_core g n v Φ r b hC,
    fun C e hS s hs hne => supp_core g n v h Φ C e hS s hs hne⟩

end ArtinGaloisProofs.SplitSupportComparison

theorem ArtinGalois.AutomorphicHeckeAnalysis.Sy.comparisonSplitOfUnimodular_holds : ArtinGalois.AutomorphicHeckeAnalysis.Sy.ComparisonSplitOfUnimodular := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Sy.ComparisonSplitOfUnimodular ArtinGalois.AutomorphicHeckeAnalysis.Sx.AdelicBoundsOfSplitLocalBounds
  intro _ _ _ _ k _ _ _ g n v h Φ B a y hP
  exact ArtinGaloisProofs.SplitSupportComparison.bridge_w g n v h (g.Qs v h).w (g.hs v h).1 Φ B a y hP
