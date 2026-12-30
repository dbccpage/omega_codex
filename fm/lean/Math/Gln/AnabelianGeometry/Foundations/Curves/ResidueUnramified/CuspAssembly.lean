import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueUnramified.CuspDefs
import Gln.AnabelianGeometry.Foundations.Curves.ResidueUnramified.StabilizerCount
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SpecializationMap.ResidueExtensionDegree

noncomputable section

namespace PadicSections
namespace G

open B

theorem reductionFixedPlacesCountEqAtCusp_of_stabilizer (hS : CuspStabilizerMapsOntoResidue) : ReductionFixedPlacesCountEqAtCusp := by
  intro hTr hPic p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hfin S hC hG O hO hIn W hW hSt
  letI : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) := (constantResidueToBaseResidue hW).toAlgebra
  letI : Algebra (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) := (baseResidueToAlgebraicClosure W).toAlgebra
  intro y hy N hN φ hφ σ _ i
  have hE := layer_residue_extension_galois_and_degree_prime_pow hTr hPic p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn W hW hSt N hN
  haveI : IsGalois L N := hN.2
  haveI : IsGalois (IsLocalRing.ResidueField (towerRingComapBase W)) (layerResidueField W N) := hE.2.1
  obtain ⟨v₀, hv₀, hv₀c, hv₀S, hv₀st⟩ := hS hTr hPic p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn W hW hSt y hy N hN φ hφ i
  have hcomp : ((y i).comap (layerResidueField W N).val.toRingHom).comap
      (algebraMap (IsLocalRing.ResidueField (towerRingComapBase W)) (layerResidueField W N)) =
      (y i).comap (algebraMap (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W))) := by
    ext x
    exact Iff.rfl
  have hu₀ : (y i).comap (layerResidueField W N).val.toRingHom ≠ ⊤ := by
    intro h
    apply (hy i).1
    rw [← hcomp, h]
    ext x
    simp
  have hu₀c : ∀ c : IsLocalRing.ResidueField O,
      algebraMap (IsLocalRing.ResidueField (towerRingComapBase W)) (layerResidueField W N)
        (algebraMap (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) c) ∈
        (y i).comap (layerResidueField W N).val.toRingHom := by
    intro c
    have h1 := (hy i).2.1 c
    rw [← hcomp] at h1
    exact h1
  have hc := ncard_fixed_valuationSubring_over_eq (f := algebraMap k₁ L)
    (f' := algebraMap (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)))
    φ v₀ _ hv₀ hv₀c hu₀ hu₀c hv₀st σ
  rw [hv₀S, hcomp] at hc
  exact hc

end G
end PadicSections
