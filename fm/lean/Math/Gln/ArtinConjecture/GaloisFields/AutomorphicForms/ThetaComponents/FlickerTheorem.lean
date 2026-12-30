import Gln.ArtinConjecture.GaloisFields.Statements.SpectralMembers.ConjugateSelfDual
import Gln.Functoriality.SmallRank.LFunctions.Asai.FlickerIntegral
import Gln.Functoriality.SmallRank.LFunctions.Asai.Statement
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.IdeleNorm
set_option autoImplicit false
open NumberField Filter
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.FlickerPeriodSelfDuality

def XBr : Prop := ArtinGalois.BaseChangeLemmaOfInputs.In → ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → ArtinGalois.BaseChangeLemmaOfInputs.CenInf → ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.AutomorphicAnalyticInputs.SatakeG →
  ∀ (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k] (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k), ArtinGalois.AutomorphicAnalyticInputs.IsConj c →
  ∀ f : RamanujanSelberg.Form k, ArtinGalois.Aut.Sph f.φ →
    (∀ u : (RamanujanSelberg.Ad k)ˣ, c u.val = u.val → ∀ x, f.φ (RamanujanSelberg.blockScalarDiagonal f.n u * x) = f.φ x) →
    (∃ y, ArtinGalois.AutomorphicHeckeAnalysis.Cd.Per c f.n fun x => f.φ (x * y)) →
    ∃ (E : CMBaseChange.Emb (maximalRealSubfield k) k) (π : AutomorphicRepresentationsGL.Cusp k (Fin f.n)), AutomorphicRepresentationsGL.Cen π.1 0 ∧ CyclicBaseChange.A.Per E π ∧
      ∀ᶠ w : RamanujanSelberg.Pl k in cofinite, ∃ α, AutomorphicRepresentationsGL.HeckeM (π.loc w) α ∧ RamanujanSelberg.Sat w f.φ (AutomorphicRepresentationsGL.ms α)

def XSp : Prop := ∀ (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k] (P : RamanujanSelberg.Pl (maximalRealSubfield k) → Prop)
  (Q : RamanujanSelberg.Pl k → Prop), (∀ᶠ v in cofinite, P v) → (∀ᶠ w in cofinite, Q w) →
  ∀ᶠ w : RamanujanSelberg.Pl k in cofinite, ∀ w', UnitaryTraceFormula.IsConjugatePlace w w' → w ≠ w' →
    Q w' ∧ ∃ v, P v ∧ CMBaseChange.Spl k v ∧ w ∈ AutomorphicRepresentationsGL.placesOver₃ k v ∧ w' ∈ AutomorphicRepresentationsGL.placesOver₃ k v

def XSm : Prop := ArtinGalois.BaseChangeLemmaOfInputs.In → ArtinGalois.BaseChangeLemmaOfInputs.ConjStd → ArtinGalois.BaseChangeLemmaOfInputs.CenInf → ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.AutomorphicAnalyticInputs.SatakeG →
  ∀ (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k] (f : RamanujanSelberg.Form k), ArtinGalois.Aut.Sph f.φ →
    (∀ᶠ w in cofinite, ∃ a, RamanujanSelberg.Sat w f.φ a ∧ ∀ w', UnitaryTraceFormula.IsConjugatePlace w w' → w ≠ w' → RamanujanSelberg.Sat w' f.φ (a.map (·⁻¹))) →
    UnitaryTraceFormula.ConjSelfDual f

end ArtinGalois.AutomorphicHeckeAnalysis.FlickerPeriodSelfDuality

namespace ArtinGaloisProofs.PeriodConjugateSelfDual
open ArtinGalois.AutomorphicHeckeAnalysis.FlickerPeriodSelfDuality

theorem conjugateSelfDualOfPeriodOfInputs_of_parts (hBr : XBr) (hSp : XSp) (hSm : XSm) : ArtinGalois.AutomorphicHeckeAnalysis.Cd.ConjugateSelfDualOfPeriodOfInputs := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Cd.ConjugateSelfDualOfPeriodOfInputs ArtinGalois.AutomorphicHeckeAnalysis.Cd.FlickerConjugateSelfDualOfPeriod
  intro hIn hCS hCI hT hSG k _ _ c hc f hSph _ hZ hPer
  obtain ⟨E, π, hC, hP, hD⟩ := hBr hIn hCS hCI hT hSG k c hc f hSph hZ hPer
  have hDist := hIn.fl.dist (maximalRealSubfield k) k E f.n π 0 f.pos (by simp) hC hP
  refine hSm hIn hCS hCI hT hSG k f hSph ?_
  filter_upwards [hD, hSp k _ _ hDist hD] with w hw hsp
  obtain ⟨α, hα, hs⟩ := hw
  refine ⟨AutomorphicRepresentationsGL.ms α, hs, fun w' hw' hne => ?_⟩
  obtain ⟨⟨β, hβ, hs'⟩, v, hv, hspl, hwv, hw'v⟩ := hsp w' hw' hne
  have h := hv hspl w hwv w' hw'v hne α β hα hβ
  rw [h] at hs'
  simpa using hs'

end ArtinGaloisProofs.PeriodConjugateSelfDual
