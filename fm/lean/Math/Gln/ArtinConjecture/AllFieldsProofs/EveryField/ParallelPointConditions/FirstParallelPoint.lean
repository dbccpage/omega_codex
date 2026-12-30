import Gln.ArtinConjecture.AllFields.EveryField.ParallelLoci.InductiveData
import Gln.ArtinConjecture.AllFields.EveryField.ParallelLoci.Defs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ParallelPointConditions.BlockGoodPoint
attribute [-instance] ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl.instFactPrimeCh
set_option autoImplicit false
noncomputable section
namespace ThetaMeasures.ParallelPointPuritySeparation
open ArtinAllFields.EF ArtinAllFields.EF.ParallelLoci ArtinAllFields.EF.RankInduction₂ ArtinAllFields.EF.LocalAtP Filter
open ArtinAllFields.Pat (OO)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [ArtinAllFields.EF.IsScal p W] [Algebra ℤ_[p] W] [Algebra (ArtinSoluble.L.Op.Witt p) W] {D : ArtinAllFields.EF.Setting p} {A : D.Cls}

theorem first (X : ParallelLociChoices W A) (V : ℕ → Ideal (𝔹 (OO W) D)) : ∀ᶠ S in high A, ∃ 𝔮, RankInduction₂.Nice ((X.ctx V).Y _ 0 S) 𝔮 ((X.ctx V).𝔜.pt 0 _) ∧ LocalAtP.Lifts 𝔮 ((X.ctx V).B.P 0 (2 * D.b) 0 S) ∧
    ((X.ctx V).𝔱.fr _ S).IsLine (X.ctx V).𝔱.𝔫 (RankInduction₂.hecke 𝔮) ∧ (X.ctx V).𝔱.NotBad _ 0 S ((X.ctx V).Z _ S) ((X.ctx V).𝔜.pt 0 _) 𝔮 := by
  have s := ParallelInductiveData.leg (D := D) (dvd_zero D.N)
  obtain ⟨S₀, 𝔣, -, -, c, H⟩ := footed_P X.under s
  filter_upwards [H, X.m0_all 0 (dvd_zero _), X.input.output.generic s, X.line 0 (2 * D.b) 0] with S ⟨𝔮, _, N, l, le, w, _⟩ m G L
  have ch : (p : 𝒰 (OO W) D.K _) ∉ 𝔮 := fun h => c (w.le (le h))
  have g : ¬ (X.𝔷.zetaAlphabet true S).Bad (X.𝔜.pt 0 _) 0 𝔮 := Purity₃.ZetaOperatorFamily.not_bad le_rfl G.toReady G.toReady G.fits G.lineY N ch (m 𝔮 N l)
  exact ⟨𝔮, N, l, L.2 𝔮 l, ThetaMeasures.BlockGoodPoint.notBad_of_nice G.toReady N ch G.lineY g⟩

end ThetaMeasures.ParallelPointPuritySeparation
