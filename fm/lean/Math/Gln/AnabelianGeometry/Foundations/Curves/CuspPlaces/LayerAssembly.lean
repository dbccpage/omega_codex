import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CuspPlaces.LayerStatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspGroups.Hurwitz
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SpecializationMap.GaloisGroupIso
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SpecializationMap.ResidueExtensionDegree
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SpecializationMap.GroupIsoStatements
import Gln.AnabelianGeometry.Foundations.Curves.ResidueTower.ResidueCurve
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspGroups.ResidueSide
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueFixedField.GenusAssembly

noncomputable section

namespace PadicSections
namespace G

open B

theorem cusp_fixed_places_layer_of_hurwitz (hRestrictionMapsStabilizers : StableRingGoodOnFiniteLayers) (hGen1 : ResidueCompatibleIsoPreservesGenera)
    (hCyc : CuspGroupCyclicOnLayer) (hNe : NormalLayerRestrictionFixesPlace)
    (hBr : LayerResidueFixedPlacesComparison) : CuspGroupLayerStablePlacesFinite := by
  intro hTr hPic p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hfin S hC hG O hO hIn W hW hSt i Wp hWp N hN hne
  letI : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) :=
    (constantResidueToBaseResidue hW).toAlgebra
  letI : Algebra (IsLocalRing.ResidueField (towerRingComapBase W))
      (AlgebraicClosure (IsLocalRing.ResidueField W)) := (baseResidueToAlgebraicClosure W).toAlgebra
  haveI : FiniteDimensional L N := hN.1
  haveI : IsGalois L N := hN.2
  haveI : Normal L N := IsGalois.to_normal
  have hlk : (l : k₁) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff k₁ p]
    exact fun h => hpl ((Nat.prime_dvd_prime_iff_eq hp hl).1 h)
  have hWpR : twOverSet k₁ L (Set.range S) _ Wp.1 := by
    obtain ⟨V, hV, h⟩ := hWp
    exact ⟨V, by rw [Set.mem_singleton_iff.1 hV]; exact ⟨i, rfl⟩, h⟩
  obtain ⟨hFun, -⟩ := residueCurve_isFunField_of_stable hRestrictionMapsStabilizers hTr hPic p l n g hp hl hpl k₁ L A hfin S hC hG O hO
    hIn W hW hSt
  obtain ⟨φ, hφ⟩ := grdOneT1Phi_holds hTr hPic p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn W hW
    hSt N hN hFun
  obtain ⟨hEfd, hEgal, a, ha⟩ := layer_residue_extension_galois_and_degree_prime_pow hTr hPic p l n g hp hl hpl k₁ L A hfin S
    hC hG O hO hIn W hW hSt N hN
  obtain ⟨σ₀, hσ₀Z, hgen⟩ := hCyc k₁ L A l n g inferInstance hl hlk S hC Wp hWpR N hN
  have hσN : σ₀.restrictNormal N ≠ 1 := by
    intro h1
    obtain ⟨τ, hτ, x, hx, hτx⟩ := hne
    obtain ⟨m, hm⟩ := hgen τ hτ
    apply hτx
    rw [hm x hx]
    have e1 : (σ₀ ^ m).restrictNormal N = (σ₀.restrictNormal N) ^ m := by
      exact map_zpow (AlgEquiv.restrictNormalHom N) σ₀ m
    have := AlgEquiv.restrictNormal_commutes (σ₀ ^ m) N ⟨x, hx⟩
    rw [e1, h1, one_zpow] at this
    exact this.symm
  obtain ⟨hKac, hKch⟩ := residueFieldAlgClosedCharP_holds p k₁ hp O hO
  have hlK : (l : IsLocalRing.ResidueField O) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (IsLocalRing.ResidueField O) p]
    exact fun h => hpl ((Nat.prime_dvd_prime_iff_eq hp hl).1 h)
  letI : Algebra (IsLocalRing.ResidueField O) (layerResidueField W N) :=
    ((algebraMap (IsLocalRing.ResidueField (towerRingComapBase W)) (layerResidueField W N)).comp (constantResidueToBaseResidue hW)).toAlgebra
  haveI : IsScalarTower (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W))
      (layerResidueField W N) := IsScalarTower.of_algebraMap_eq' rfl
  haveI := hEfd
  haveI := hEgal
  have hcardE : Module.finrank (IsLocalRing.ResidueField (towerRingComapBase W)) (layerResidueField W N) = l ^ a := by
    rw [← IsGalois.card_aut_eq_finrank, ← ha, ← IsGalois.card_aut_eq_finrank]
    exact (Nat.card_congr φ.toEquiv).symm
  letI : Algebra k₁ N := (grdOneIota (k₁ := k₁) N).toAlgebra
  haveI : IsScalarTower k₁ L N := IsScalarTower.of_algebraMap_eq' rfl
  have hgex : ∀ U : Subgroup (N ≃ₐ[L] N), ∃ γ : ℤ, fixedFieldHasGenusEq k₁ U γ := by
    intro U
    haveI := grdOne2T1GenGlue_fin N U
    letI : Algebra k₁ (grdOne2T1GenM N U) := (grdOneIota (k₁ := k₁) (grdOne2T1GenM N U)).toAlgebra
    haveI : IsScalarTower k₁ L (grdOne2T1GenM N U) := IsScalarTower.of_algebraMap_eq' rfl
    have hF : IsFunField k₁ (grdOne2T1GenM N U) := isFunField_of_finiteDimensional₅ (F := L) hC.1
    obtain ⟨⟨g0, hg0⟩, -⟩ := PadicSections.V.CBaseT_base k₁ _ hF
    exact ⟨g0, (grdOne2T1GenGlue_fixGen N U g0).mpr hg0⟩
  obtain ⟨g₁, h₁⟩ := hgex (Subgroup.zpowers (σ₀.restrictNormal N))
  obtain ⟨g₂, h₂⟩ := hgex (Subgroup.zpowers ((σ₀.restrictNormal N) ^ l))
  obtain ⟨hfinN, heqN⟩ := hurwitzFixedPlacesOfElement_holds l a hl k₁ L N hlk hC.1 ha _ hσN g₁ g₂ h₁ h₂
  have hT := hGen1 hRestrictionMapsStabilizers hTr hPic p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn W hW hSt N hN φ hφ
  have h₁' := (hT (Subgroup.zpowers (σ₀.restrictNormal N)) g₁).mp h₁
  have h₂' := (hT (Subgroup.zpowers ((σ₀.restrictNormal N) ^ l)) g₂).mp h₂
  rw [MonoidHom.map_zpowers] at h₁' h₂'
  have hσE : φ (σ₀.restrictNormal N) ≠ 1 := fun h => hσN (φ.injective (by rw [h, map_one]))
  have h₂'' : fixedFieldHasGenusEq (IsLocalRing.ResidueField O)
      (Subgroup.zpowers (φ (σ₀.restrictNormal N) ^ l)) g₂ := by
    rw [← map_pow]; exact h₂'
  obtain ⟨hfinE, heqE⟩ := hurwitzFixedPlacesOfElement_holds l a hl (IsLocalRing.ResidueField O)
    (IsLocalRing.ResidueField (towerRingComapBase W)) (layerResidueField W N) hlK hFun hcardE _ hσE g₁ g₂ h₁' h₂''
  have hl1 : ((l : ℤ) - 1) ≠ 0 := by
    have := hl.two_le; omega
  have hcnt : (galoisFixedPlaces (K := IsLocalRing.ResidueField O) (φ (σ₀.restrictNormal N))).ncard =
      (galoisFixedPlaces (K := k₁) (σ₀.restrictNormal N)).ncard := by
    have := mul_left_cancel₀ hl1 (heqE.trans heqN.symm)
    exact_mod_cast this
  have hneN := hNe k₁ L A l (Set.range S) Wp N σ₀ hσ₀Z
  have hneE : (galoisFixedPlaces (K := IsLocalRing.ResidueField O) (φ (σ₀.restrictNormal N))).Nonempty := by
    apply Set.nonempty_of_ncard_ne_zero
    rw [hcnt]
    exact ((Set.ncard_pos hfinN).2 hneN).ne'
  have hb := hBr hTr hPic p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn W hW hSt N hN φ hφ Wp σ₀
    hσ₀Z hgen
  exact ⟨hb.1 hfinE, hb.2 hneE⟩

end G
end PadicSections
