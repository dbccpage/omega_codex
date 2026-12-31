import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.GaussPointBase.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.GaussPointBase.CompletedAlgebraicClosure.ClosureGaloisTheory

namespace AbsoluteGrothendieck.GaussPointSenTheory.G

open AbsoluteGrothendieck.GaussPointSenTheory.Stmt

noncomputable section

theorem nonempty_completedAlgClosure (p : ℕ) [Fact p.Prime] (H : Type) [NontriviallyNormedField H]
    [IsUltrametricDist H] [CompleteSpace H] [CharZero H] : Nonempty (CompletedAlgClosure p H) :=
  ⟨{ F := completedAlgClosureFrame H p
     iH := toCompletedAlgClosure H
     iH_norm := toCompletedAlgClosure_norm H
     compact := (inferInstance : CompactSpace (ultrametricAbsGaloisGroup H))
     isom := completedAlgClosure_norm_smul H
     orbit_cont := completedAlgClosure_continuous_orbit H
     fixH := smul_toCompletedAlgClosure H
     dense_alg := exists_isAlgebraic_norm_sub_lt H
     open_fix := isOpen_setOf_smul_eq_of_isAlgebraic_completedAlgClosure H
     galM := exists_absGalois_fix_smul_eq_algEquiv H }⟩

end

end AbsoluteGrothendieck.GaussPointSenTheory.G
