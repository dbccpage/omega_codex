import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspGroups.ClassCount

noncomputable section

namespace PadicSections
namespace G

open B

theorem cuspFiniteLevel_of_hurwitz_of_genus_eq (hurwitzStatement : HurwitzCyclicLayerStep) (hGE : LayerGeneraEqual) :
    CuspGroupReductionFiniteLevel := by
  intro hTr hP p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hfin S hC hG O hO hIn W hW hS
  letI : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) := (constantResidueToBaseResidue hW).toAlgebra
  letI : Algebra (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) := (baseResidueToAlgebraicClosure W).toAlgebra
  intro Sb hCb hin ρ hρc hρs hcomp H hHo hHn i
  have hGEq := hGE hTr hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn W hW hS Sb hCb hin ρ hρc hρs hcomp
  have hkc : IsAlgClosed (IsLocalRing.ResidueField O) := GrdNineADropBasic_res_algClosed O
  have hlk : (l : IsLocalRing.ResidueField O) ≠ 0 := by
    intro h
    have hp0 : (p : IsLocalRing.ResidueField O) = 0 := by
      have h1 : (p : k₁) = 0 := CharP.cast_eq_zero k₁ p
      have h2 : (p : O) = 0 := by
        apply Subtype.ext
        simpa using h1
      rw [← map_natCast (IsLocalRing.residue O), h2, map_zero]
    have hcop : Nat.Coprime p l := (Nat.coprime_primes hp hl).mpr hpl
    have key := Nat.gcd_eq_gcd_ab p l
    rw [hcop.gcd_eq_one] at key
    have key2 := congrArg (Int.cast : ℤ → IsLocalRing.ResidueField O) key
    push_cast at key2
    rw [hp0, h] at key2
    simp at key2
  have hbase : twBase (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W))
      (AlgebraicClosure (IsLocalRing.ResidueField W)) l :=
    ⟨hkc, hCb.1, hCb.2.2.2.2.1, hCb.2.2.2.2.2, hl, hlk⟩
  have hlk1 : (l : k₁) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff k₁ p]
    intro h
    exact hpl ((Nat.prime_dvd_prime_iff_eq hp hl).1 h)
  have hkc1 : IsAlgClosed k₁ := inferInstance
  have hbase1 : twBase k₁ L A l := ⟨hkc1, hC.1, hC.2.2.2.2.1, hC.2.2.2.2.2, hl, hlk1⟩
  obtain ⟨-, hComp2, -, -⟩ := galois_towerGroup_isProL _ _ _ l (Set.range Sb) hbase
  haveI := hComp2
  exact cuspGroups_match_at_finite_level hkc1 hkc hl hlk1 hlk S Sb hC hCb hbase1 hbase ρ hρc hρs hurwitzStatement hGEq H hHo hHn i

end G
end PadicSections
