import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.CentralLifting.Filtration

open scoped commutatorElement

namespace PadicSections
namespace G

section
variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

theorem J_triv (de : E) (k : ℕ) (j : E) (hj : j ∈ LfJ de) (m : LfM de k) : j • m = m := by
  show Additive.ofMul (GradedQuotientConjugation de k j (Additive.toMul m)) = Additive.ofMul (Additive.toMul m)
  obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (Additive.toMul m)
  rw [← hx, gradedQuotientConjugation_mk]
  congr 1
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
  have h : (((LowerCentralConjugation de k j x)⁻¹ * x : ↥(ClosedLowerCentralSeries de k)) : E) = ⁅j, (x : E)⁻¹⁆ := by
    show (j * (x : E) * j⁻¹)⁻¹ * (x : E) = j * (x : E)⁻¹ * j⁻¹ * ((x : E)⁻¹)⁻¹
    group
  rw [h]
  have h2 : ⁅j, (x : E)⁻¹⁆ ∈ ⁅LfJ de, ClosedLowerCentralSeries de k⁆ :=
    Subgroup.commutator_mem_commutator hj (inv_mem x.2)
  rw [Subgroup.commutator_comm] at h2
  exact Subgroup.le_topologicalClosure _ h2

def GradedConjugationHom (de : E) (k : ℕ) : E ⧸ LfJ de →* AddMonoid.End (LfM de k) :=
  QuotientGroup.lift (LfJ de) (DistribMulAction.toAddMonoidEnd E (LfM de k)) (fun j hj => by
    rw [MonoidHom.mem_ker]
    ext m
    exact J_triv de k j hj m)

instance quotientDistribMulAction (de : E) (k : ℕ) : DistribMulAction (E ⧸ LfJ de) (LfM de k) :=
  DistribMulAction.compHom (LfM de k) (GradedConjugationHom de k)

theorem quotient_mk_smul_eq_smul (de : E) (k : ℕ) (g : E) (m : LfM de k) :
    (QuotientGroup.mk g : E ⧸ LfJ de) • m = g • m := rfl

end

end G
end PadicSections

namespace PadicSections
namespace G

section
variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

def GradedPieceMultiples (de : E) (k n : ℕ) : AddSubgroup (LfM de k) :=
  (nsmulAddMonoidHom n : LfM de k →+ LfM de k).range

abbrev GradedPieceMod (de : E) (k n : ℕ) : Type := LfM de k ⧸ GradedPieceMultiples de k n

def GradedPieceModAction (de : E) (k n : ℕ) (q : E ⧸ LfJ de) : GradedPieceMod de k n →+ GradedPieceMod de k n :=
  QuotientAddGroup.map _ _ (DistribSMul.toAddMonoidHom (LfM de k) q) (by
    rintro _ ⟨m, rfl⟩
    refine ⟨q • m, ?_⟩
    show n • (q • m) = q • (n • m)
    exact (smul_comm q n m).symm)

theorem gradedPieceModAction_mk (de : E) (k n : ℕ) (q : E ⧸ LfJ de) (m : LfM de k) :
    GradedPieceModAction de k n q (QuotientAddGroup.mk m) = QuotientAddGroup.mk (q • m) := rfl

def GradedPieceModActionHom (de : E) (k n : ℕ) : E ⧸ LfJ de →* AddMonoid.End (GradedPieceMod de k n) where
  toFun q := GradedPieceModAction de k n q
  map_one' := by
    ext m
    obtain ⟨m, rfl⟩ := QuotientAddGroup.mk_surjective m
    show GradedPieceModAction de k n 1 (QuotientAddGroup.mk m) = QuotientAddGroup.mk m
    rw [gradedPieceModAction_mk, one_smul]
  map_mul' q q' := by
    ext m
    obtain ⟨m, rfl⟩ := QuotientAddGroup.mk_surjective m
    show GradedPieceModAction de k n (q * q') (QuotientAddGroup.mk m) =
      GradedPieceModAction de k n q (GradedPieceModAction de k n q' (QuotientAddGroup.mk m))
    rw [gradedPieceModAction_mk, gradedPieceModAction_mk, gradedPieceModAction_mk, mul_smul]

instance GradedPieceMod_act (de : E) (k n : ℕ) : DistribMulAction (E ⧸ LfJ de) (GradedPieceMod de k n) :=
  DistribMulAction.compHom (GradedPieceMod de k n) (GradedPieceModActionHom de k n)

end

end G
end PadicSections
