import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AutomorphismLift.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Profinite

noncomputable section

namespace PadicSections
namespace G

open B Polynomial

section

variable {k₁ L A : Type} [Field k₁] [Field L] [Algebra k₁ L] [Field A] [Algebra L A] {l n : ℕ}
  {S : Fin n → HPlace k₁ L} {O : ValuationSubring k₁}

def LayerResidueFieldEmbedding (W : ValuationSubring (twT k₁ L A l (Set.range S)))
    (N : IntermediateField L (twT k₁ L A l (Set.range S))) :
    IsLocalRing.ResidueField (W.comap (algebraMap N (twT k₁ L A l (Set.range S)))) →+*
      AlgebraicClosure (IsLocalRing.ResidueField W) :=
  (algebraMap (IsLocalRing.ResidueField W) (AlgebraicClosure (IsLocalRing.ResidueField W))).comp
    (grdOneResHom (algebraMap N (twT k₁ L A l (Set.range S)))
      (W.comap (algebraMap N (twT k₁ L A l (Set.range S)))) W (fun _ => Iff.rfl))

theorem layerResidueFieldEmbedding_res (W : ValuationSubring (twT k₁ L A l (Set.range S)))
    (N : IntermediateField L (twT k₁ L A l (Set.range S)))
    (a : W.comap (algebraMap N (twT k₁ L A l (Set.range S)))) :
    LayerResidueFieldEmbedding W N (IsLocalRing.residue _ a) = grdOneRed W ⟨((a : N) : twT k₁ L A l (Set.range S)), a.2⟩ :=
  rfl

def ReductionToResidueAlgClosure (W : ValuationSubring (twT k₁ L A l (Set.range S))) :
    W →+* AlgebraicClosure (IsLocalRing.ResidueField W) :=
  (algebraMap (IsLocalRing.ResidueField W) (AlgebraicClosure (IsLocalRing.ResidueField W))).comp
    (IsLocalRing.residue W)

theorem reductionToResidueAlgClosure_eq (W : ValuationSubring (twT k₁ L A l (Set.range S))) (a : W) :
    ReductionToResidueAlgClosure W a = grdOneRed W a := rfl

theorem towerBase_reduction_eq_reductionToResidueAlgClosure_comp (W : ValuationSubring (twT k₁ L A l (Set.range S))) :
    (baseResidueToAlgebraicClosure W).comp (IsLocalRing.residue (towerRingComapBase W)) =
      (ReductionToResidueAlgClosure W).comp
        (grdOneLoc (algebraMap L (twT k₁ L A l (Set.range S))) (towerRingComapBase W) W (fun _ => Iff.rfl)) := by
  ext x; rfl

end

end G
end PadicSections
