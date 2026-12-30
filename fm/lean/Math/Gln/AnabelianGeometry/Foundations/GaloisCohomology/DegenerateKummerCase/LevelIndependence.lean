import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.DegenerateKummerCase.KernelStatements
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.DegenerateKummerCase.FieldSizes
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.KummerCharacters.Main02
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusCharacters.Evaluation

noncomputable section

namespace PadicSections
namespace G

theorem kummerKerLevelIndependent_holds : KummerKerLevelIndependent := by
  intro p l hp hl hpl ka K _ _ _ _ _ hK D hR io ch hKo m m' hmm x hx hx0 g hg
  have hClp : CharP (HE.Cl K) p := HE.charP_algClosure_of_algebra (ka := ka) p
  have hOmp : CharP D.Om p := HE.charP_of_evaluation hp hR.1 hR.2.2.1
  have hOm : HE.OmAx l D := hR.2.1
  have hKmono : Monotone D.Km := hOm.2.2.2.2.2.2.1
  have hx' : x ∈ D.Omm m' := (hOm.2.1 : Monotone D.Omm) hmm hx
  have hgm : g ∈ HE.barPart (K := K) p (D.Km m).fixingSubgroup :=
    ⟨IntermediateField.fixingSubgroup_antitone (hKmono hmm) hg.1, hg.2⟩
  rw [kummerKerAtLevel_iff, kummerKerAtLevel_iff]
  refine forall_congr' fun b => imp_congr_right fun hb => ?_
  rw [kummerKerIffCharacterPow_holds p l hp hl hpl ka K hK D hR io ch hKo m b hb x hx hx0 g hgm,
    kummerKerIffCharacterPow_holds p l hp hl hpl ka K hK D hR io ch hKo m' b hb x hx' hx0 g hg]
  have hlev := hKo.2.2.2.2.1 m b m' b hb hmm le_rfl x
    ((le_sup_left : D.Omm m ≤ HE.LevelCompositumField l D m b) hx) hx0 g (mem_levelGroup_of_mem_barPart p l D hp hl hpl m' b hb g hg)
  rw [Nat.div_self (prime_pow_dvd_Qb_sub_one p l D hp hl hpl hOm b hb).1, pow_one] at hlev
  rw [hlev]

end G
end PadicSections
