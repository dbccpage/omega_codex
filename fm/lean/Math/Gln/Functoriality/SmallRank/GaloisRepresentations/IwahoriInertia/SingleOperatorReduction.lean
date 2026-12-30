import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.Statements
import Gln.Functoriality.SmallRank.GaloisRepresentations.IwahoriInertia.JointEigenvector
import Gln.Functoriality.SmallRank.HeckeAlgebras.AutomorphicSystems.SemilinearJointEigenvector

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions LocalLiftingRing
open AutomorphyLiftingStatement hiding Pl
open TameTaylorWilesSystems TameTaylorWilesSystems.S1 NumberField
set_option linter.unusedVariables false

namespace LocalGlobalTorsion
namespace IwahoriEigenvector
noncomputable section

theorem galU1_of (hG : BaseChangeAndInduction.Glob) (hU : T.GaloisIwahoriEigenvectorWeilRep) : T.GaloisIwahoriU1EigenvectorWeilRep := by
  intro l _ ι F _ _ Pi r w P ϖ χ y u hUn hCoh hAtt hOv hlP hs hϖ hχ hy0 hy hu hreg
  have hP := hOv.1
  obtain rfl : (PolarisedDeformation.pt F P hP).v = w := place_eq_of_over hOv hP
  obtain ⟨hgood, -⟩ := hG F 4 Pi (PolarisedDeformation.pt F P hP).v (by norm_num)
  obtain ⟨m, hm, hm0, c, c0, c1, hc⟩ := TameTaylorWilesSystems.IwahoriEigenvector.fs_u (PolarisedDeformation.pt F P hP) 4 (by norm_num) (Pi.loc _) (fun i z => ι (χ i z))
    ϖ hgood (fun i => tame_map ι (hχ i)) hϖ (fun i j hij => by
      obtain ⟨z, hz, hne⟩ := hreg i j hij
      exact ⟨z, hz, fun e => hne (ι.injective e)⟩) (ι u) y hy hy0 hu
  refine ⟨_, ?_, hU l ι F Pi r _ P ϖ χ m (fun j => ι.symm (c j)) hUn hCoh hAtt hOv hlP hs hϖ hχ hm0 hm
    (fun j hj => ⟨fun e => (hc j hj).1 (by simpa using e), ?_⟩) (fun i j hij => Or.inl (hreg i j hij))⟩
  · simp [c0, c1]
  · show _ = ι (ι.symm (c j)) • m
    rw [RingEquiv.apply_symm_apply]
    exact (hc j hj).2

end
end IwahoriEigenvector
end LocalGlobalTorsion
