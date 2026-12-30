import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SpecializationMap.ResidueExtensionDegree
import Gln.AnabelianGeometry.Foundations.Curves.ResidueTower.Defs

noncomputable section

namespace PadicSections
namespace G

open B

theorem layer_residue_galois_prime_power_degree : LayerResidueGaloisPrimePowerDegree := by
  intro _ _ p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ _ S _ _ O _ _ W hW _ N hN
  letI : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) :=
    (constantResidueToBaseResidue hW).toAlgebra
  letI : Algebra (IsLocalRing.ResidueField (towerRingComapBase W))
      (AlgebraicClosure (IsLocalRing.ResidueField W)) := (baseResidueToAlgebraicClosure W).toAlgebra
  obtain ⟨hNfd, hNgal⟩ := hN
  have : Fact l.Prime := ⟨hl⟩
  have : Fact p.Prime := ⟨hp⟩
  have hPG := LayerGaloisPGroup.pgroup (A := A) l (Set.range S) N
  have hdeg : ∃ a, Module.finrank L N = l ^ a := by
    obtain ⟨a, ha⟩ := IsPGroup.iff_card.1 hPG
    exact ⟨a, by rw [← IsGalois.card_aut_eq_finrank]; exact ha⟩
  let WN : ValuationSubring N := W.comap (algebraMap N (twT k₁ L A l (Set.range S)))
  have : CharP N p := charP_of_injective_ringHom
    ((algebraMap L N).comp (algebraMap k₁ L)).injective p
  have hchar : CharP (IsLocalRing.ResidueField WN) p := by
    rw [CharP.charP_iff_prime_eq_zero hp]
    have h0 : ((p : ℕ) : WN) = 0 := Subtype.ext (by simp)
    rw [← map_natCast (IsLocalRing.residue WN), h0, map_zero]
  have hl0 : ((l : ℕ) : IsLocalRing.ResidueField WN) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff _ p]
    intro h
    exact hpl ((Nat.prime_dvd_prime_iff_eq hp hl).1 h)
  obtain ⟨hF, hG, hP⟩ := GrdResGal_holds L N l hl hPG WN hl0
  letI iR : Algebra (IsLocalRing.ResidueField (towerRingComapBase W)) (IsLocalRing.ResidueField WN) :=
    (grdResGalMap (K := L) WN).toAlgebra
  have hF' : FiniteDimensional (IsLocalRing.ResidueField (towerRingComapBase W))
      (IsLocalRing.ResidueField WN) := hF
  have hG' : IsGalois (IsLocalRing.ResidueField (towerRingComapBase W)) (IsLocalRing.ResidueField WN) := hG
  let ψr : IsLocalRing.ResidueField WN →+* AlgebraicClosure (IsLocalRing.ResidueField W) :=
    (algebraMap (IsLocalRing.ResidueField W) _).comp (grdResGalMap (K := N) W)
  have hψc : ∀ c : IsLocalRing.ResidueField (towerRingComapBase W),
      ψr (algebraMap _ (IsLocalRing.ResidueField WN) c) =
        algebraMap _ (AlgebraicClosure (IsLocalRing.ResidueField W)) c := by
    intro c
    obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective c
    show (algebraMap _ _) (grdResGalMap (K := N) W (grdResGalMap (K := L) WN
      (IsLocalRing.residue _ b))) = baseResidueToAlgebraicClosure W (IsLocalRing.residue _ b)
    unfold grdResGalMap baseResidueToAlgebraicClosure grdOneLM grdOneResHom
    simp only [RingHom.comp_apply, IsLocalRing.ResidueField.map_residue]
    rfl
  let ψ : IsLocalRing.ResidueField WN →ₐ[IsLocalRing.ResidueField (towerRingComapBase W)]
      AlgebraicClosure (IsLocalRing.ResidueField W) := { ψr with commutes' := hψc }
  have hrange : ψ.fieldRange = layerResidueField W N := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective x
      unfold layerResidueField
      apply IntermediateField.subset_adjoin
      refine ⟨⟨(a : N), a.2⟩, (a : N).2, ?_⟩
      show _ = (algebraMap _ _) (grdResGalMap (K := N) W (IsLocalRing.residue WN a))
      unfold grdOneRed grdResGalMap
      rw [IsLocalRing.ResidueField.map_residue]
      rfl
    · unfold layerResidueField
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨a, haN, rfl⟩
      refine ⟨IsLocalRing.residue WN ⟨⟨_, haN⟩, a.2⟩, ?_⟩
      show (algebraMap _ _) (grdResGalMap (K := N) W (IsLocalRing.residue WN _)) = grdOneRed W a
      unfold grdOneRed grdResGalMap
      rw [IsLocalRing.ResidueField.map_residue]
      rfl
  let e : IsLocalRing.ResidueField WN ≃ₐ[IsLocalRing.ResidueField (towerRingComapBase W)] layerResidueField W N :=
    (AlgEquiv.ofInjectiveField ψ).trans (IntermediateField.equivOfEq hrange)
  have hP' : IsPGroup l (IsLocalRing.ResidueField WN ≃ₐ[IsLocalRing.ResidueField (towerRingComapBase W)]
      IsLocalRing.ResidueField WN) := hP
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.1 hP'
  refine ⟨LinearEquiv.finiteDimensional e.toLinearEquiv, IsGalois.of_algEquiv e, m, ?_⟩
  rw [← e.toLinearEquiv.finrank_eq, ← IsGalois.card_aut_eq_finrank]
  exact hm

end G
end PadicSections
