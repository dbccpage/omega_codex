import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.ArtinSystems.FrobeniusPowers
import Gln.AnabelianGeometry.Foundations.FieldTheory.FrobeniusDensity.AutomorphismsCommute
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.AutomorphismGroupCompact

namespace PadicSections.G

open PadicSections.G.RepresentationTraceConjugacy PadicSections.G.ProfiniteSystemConjugacy PadicSections.G.GoodGraphLimit PadicSections.G.GeometricGaloisSubgroup HE

private theorem isClosed_geometricSubgroup (L : Type) [Field L] (p : ℕ) :
    IsClosed ((GeometricGaloisSubgroup₅ L p : Subgroup (GK L)) : Set (GK L)) := by
  have h : ((GeometricGaloisSubgroup₅ L p : Subgroup (GK L)) : Set (GK L)) =
      ⋂ x ∈ kSet (K := L) p, (MulAction.stabilizer (GK L) x : Set (GK L)) := by
    ext g
    simp only [Set.mem_iInter, SetLike.mem_coe, MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]
    exact Iff.rfl
  rw [h]
  exact isClosed_biInter fun x _ =>
    OpenSubgroup.isClosed ⟨MulAction.stabilizer (GK L) x, stabilizer_isOpen_of_isIntegral x⟩

private theorem commutator_le_geometricSubgroup (p : ℕ) (hp : p.Prime) (kb L : Type) [Field kb] [CharP kb p]
    [Field L] [Algebra kb L] : commutator (GK L) ≤ GeometricGaloisSubgroup₅ L p := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP L p := charP_of_injective_algebraMap (algebraMap kb L).injective p
  have : CharP (Cl L) p := charP_of_injective_algebraMap (algebraMap L (Cl L)).injective p
  have key : ∀ a b : GK L, ∀ x ∈ kSet (K := L) p, a (b x) = b (a x) := by
    rintro a b x ⟨n, hn, hx⟩
    exact ConstantActionCommutes.ringAut_comm_of_pow_char_pow_eq p a.toRingEquiv b.toRingEquiv n hn x hx
  rw [commutator_def, Subgroup.commutator_le]
  intro a _ b _ x hx
  have hy : b.symm x ∈ kSet (K := L) p := kSet_symm p b hx
  have hz : a.symm (b.symm x) ∈ kSet (K := L) p := kSet_symm p a hy
  show (a * b * a⁻¹ * b⁻¹) x = x
  simp only [AlgEquiv.mul_apply, AlgEquiv.aut_inv]
  rw [key a b _ hz, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]

theorem geometricSubgroupProfinite_holds : GeometricSubgroupProfinite := by
  intro p hp kb L _ _ _ _ _ _
  exact ⟨isClosed_geometricSubgroup L p, commutator_le_geometricSubgroup p hp kb L, absoluteGaloisCompact_holds L, inferInstance⟩

end PadicSections.G
