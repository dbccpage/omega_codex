import Gln.Functoriality.SmallRank.Statements.TraceFormula.TwistedTraceFormula
import Gln.Functoriality.SmallRank.RealGroups.UnitaryCohomology.CompactInvariance
import Gln.Functoriality.SmallRank.AutomorphicForms.LatticeDatum.Existence
import Gln.Functoriality.SmallRank.TraceFormula.OrbitalIntegrals.TransferInvariance
import Gln.Functoriality.SmallRank.AutomorphicForms.IsobaricTwists.InfinitesimalCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.UnramifiedCMExtension
open scoped NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
namespace TwistedSpectralSide
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ}
theorem split_iff (w : Pl E) : AutomorphicTensorProduct.Split w ↔ cP w ≠ w := by
  unfold AutomorphicTensorProduct.Split
  rw [UnitarySimilitudeShimura.ImaginaryQuadraticFields₂.cv_eq_cPl_apply]
theorem km0 (w : Pl E) : PrincipalCongruenceSubgroup₆ w (n + 1) 0 = SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1)) := (os0 E w (n + 1)).2.2.2.2.1
theorem principalCongruenceSubgroup_le_integralGL (w : Pl E) (m : ℕ) : PrincipalCongruenceSubgroup₆ w (n + 1) m ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1)) := fun g hg =>
  (((os0 E w (n + 1)).2.2.2.2.2.1 m).2.2.1 g).1 hg |>.1
theorem level {m : Pl E → ℕ} (hm : ∀ᶠ w in cofinite, m w = 0) : TwistedTraceFormula.IsLevel fun w => PrincipalCongruenceSubgroup₆ w (n + 1) (m w) := by
  refine ⟨fun w => ⟨((os0 E w (n + 1)).2.2.2.2.2.1 (m w)).1, principalCongruenceSubgroup_le_integralGL w _⟩, ?_⟩
  refine Set.Finite.subset (Filter.eventually_cofinite.1 hm) fun w hw h0 => hw ?_
  show PrincipalCongruenceSubgroup₆ w (n + 1) (m w) = _
  rw [h0, km0]
theorem infinityWeight_of_admissible (l : AlgebraicWeight₂ (A0 E n)) {J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)} {B : AutomorphicTensorProduct.Isob E} (h : TwistedTraceFormula.Adm J l.a B) :
    HasInfinitesimalCharacterOfWeight B (wt l) := fun i => by
  refine ⟨h.2.2.2 _, (h.2.2.2 _).trans ?_⟩
  refine Eq.trans ?_ (TwistInfinitesimalCharacter.map_neg_rev_add_rho_eq (fun j => l.a (AutomorphicRepresentationsGL.coE i) j))
  refine Multiset.map_congr rfl fun j _ => ?_
  rw [l.cj]
end TwistedSpectralSide
open TwistedSpectralSide
theorem spec_of : TwistedTraceFormula.TwistedTraceIdentityCMField → TwistedSpectralExpansion := fun H E _ _ n hU hC l => by
  let _ := TwistedTraceFormula.complexPlaceLinearOrder E n
  have h3 : Wt.W3S := Wt.w3S_of Wt.csInf
  refine ⟨_, _, _, _, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, symP (n + 1) (A0 E n).I, cfP l.hw,
    generalLinearSymmetricSpaceData_pi l.ξ _ (fun i => Wt.generalLinearCoefficientSystem_I_mul_I _) (fun i g => Wt.generalLinearCoefficientSystem_tr _ g), archimedeanWeightProperties_pi l.hw UnitaryBaseChange.w1 h3 (ExteriorWeightCohomology.w4 h3), fun d => ?_⟩
  let _ := d.lgH
  let _ := d.lgF
  intro M i I hI m hfin hcP hin
  have hA : GeneralLinearSymmetricSpaceData l.ξ (symP (n + 1) (A0 E n).I) (cfP l.hw) :=
    generalLinearSymmetricSpaceData_pi l.ξ _ (fun i => Wt.generalLinearCoefficientSystem_I_mul_I _) (fun i g => Wt.generalLinearCoefficientSystem_tr _ g)
  obtain ⟨𝒟, hD, key⟩ := H E n d l M i I hU hC (UnitaryTraceFormula.setH d l _ _ hA) hI _ (level hfin)
  refine ⟨𝒟, fun B hB => ?_, fun u V φ P hu hV hφ hB hreg hP η hη => ?_⟩
  · obtain h := hD B hB
    exact ⟨h.1, h.2.1, infinityWeight_of_admissible l h, fun w hw => h.2.2.1 w (by simp only [hw]; exact km0 w)⟩
  · refine key V u φ (fun hm => (hV u hm).2.2.1 rfl) (fun hm => (hV _ hm).2.2.2 rfl) (fun w hw => (split_iff w).2 (hV w hw).2.1)
      (fun w hw => by simp only [(hV w hw).1]; exact km0 w) ((split_iff u).2 hu) ⟨hφ, fun j hj x => ?_, hreg⟩ P hP η hη
    exact hB j (Subgroup.mem_iInf.2 fun w => hj w) x
end UnitaryTraceFormula
