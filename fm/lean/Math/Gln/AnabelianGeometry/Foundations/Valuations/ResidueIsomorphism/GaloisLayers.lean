import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueIsomorphism.Statements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SpecializationMap.FaithfulOnResidues
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Profinite

noncomputable section

namespace PadicSections
namespace G

open B

set_option maxHeartbeats 1000000 in
theorem galoisLayerResidueSurjective_holds : GaloisLayerResidueSurjective := by
  intro hTr hPic p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hfg S hC hG O hO hIn W hW hSt
  intro Sb hCb hin ρ hρc hρs hcomp H hHo hHn yb hyb
  let _ : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) :=
    (constantResidueToBaseResidue hW).toAlgebra
  let _ : Algebra (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) :=
    (baseResidueToAlgebraicClosure W).toAlgebra
  have hGalT : IsGalois L (twT k₁ L A l (Set.range S)) := isGalois_proLTower k₁ L A l (Set.range S)
  have hGalB : IsGalois (IsLocalRing.ResidueField (towerRingComapBase W)) (twT (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) l (Set.range Sb)) :=
    isGalois_proLTower _ _ _ l (Set.range Sb)
  set M := IntermediateField.fixedField H with hMdef
  have hHc : IsClosed (H : Set (towerGaloisGroup₂ k₁ L A l (Set.range S))) := Subgroup.isClosed_of_isOpen H hHo
  have hfixM : M.fixingSubgroup = H := InfiniteGalois.fixingSubgroup_fixedField ⟨H, hHc⟩
  have hlay : grdOneLayer M := by
    have := (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois M).1 (by rw [hfixM]; exact ⟨hHo, hHn⟩)
    exact this
  set w := W.comap M.val.toRingHom with hwdef
  let ψ₀ : IsLocalRing.ResidueField w →+* IsLocalRing.ResidueField W :=
    grdOneResHom M.val.toRingHom w W (fun _ => Iff.rfl)
  let ψ : IsLocalRing.ResidueField w →+* AlgebraicClosure (IsLocalRing.ResidueField W) :=
    (algebraMap (IsLocalRing.ResidueField W) (AlgebraicClosure (IsLocalRing.ResidueField W))).comp ψ₀
  have hψ : ∀ a : w, ψ (IsLocalRing.residue w a) = grdOneRed W ⟨M.val a, a.2⟩ := by
    intro a
    show algebraMap _ _ (ψ₀ (IsLocalRing.residue w a)) = _
    have := grdOneLoc_isLocalHom M.val.toRingHom w W (fun _ => Iff.rfl)
    unfold ψ₀ grdOneResHom
    rw [IsLocalRing.ResidueField.map_residue]
    rfl
  have hmemT : ∀ x : IsLocalRing.ResidueField w, ψ x ∈ twT (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) l (Set.range Sb) := by
    intro x
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective x
    rw [hψ]
    exact hin ⟨M.val a, a.2⟩
  let ψT := ψ.codRestrict (twT (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) l (Set.range Sb)) hmemT
  have hψT : ∀ a : w, ψT (IsLocalRing.residue w a) = ⟨_, hin ⟨M.val a, a.2⟩⟩ := fun a =>
    Subtype.ext (hψ a)
  have halg : ∀ x : IsLocalRing.ResidueField (towerRingComapBase W),
      algebraMap (IsLocalRing.ResidueField (towerRingComapBase W)) (twT (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) l (Set.range Sb)) x ∈ ψT.fieldRange := by
    intro x
    obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective x
    have hb : M.val.toRingHom (algebraMap L M b) ∈ W := b.2
    refine ⟨IsLocalRing.residue w ⟨algebraMap L M b, hb⟩, ?_⟩
    rw [hψT]
    apply Subtype.ext
    show grdOneRed W ⟨_, hb⟩ = baseResidueToAlgebraicClosure W (IsLocalRing.residue (towerRingComapBase W) b)
    unfold baseResidueToAlgebraicClosure
    rw [RingHom.comp_apply]
    have h3 : grdOneLM W (IsLocalRing.residue (towerRingComapBase W) b) = IsLocalRing.residue W
        (grdOneLoc (algebraMap L (twT k₁ L A l (Set.range S))) (towerRingComapBase W) W (fun _ => Iff.rfl) b) := by
      unfold grdOneLM grdOneResHom
      have := grdOneLoc_isLocalHom (algebraMap L (twT k₁ L A l (Set.range S))) (towerRingComapBase W) W
        (fun _ => Iff.rfl)
      exact IsLocalRing.ResidueField.map_residue _ _
    rw [h3]
    rfl
  let R : IntermediateField (IsLocalRing.ResidueField (towerRingComapBase W)) (twT (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) (AlgebraicClosure (IsLocalRing.ResidueField W)) l (Set.range Sb)) :=
    ψT.fieldRange.toIntermediateField halg
  have hsub : R.fixingSubgroup ≤ H.comap ρ := by
    intro τ hτ
    show ρ τ ∈ H
    rw [← hfixM, IntermediateField.mem_fixingSubgroup_iff]
    refine grdOneRho1_holds hTr hPic p l n g hp hl hpl k₁ L A hfg S hC hG O hO hIn W hW hSt Sb hCb hin
      (ρ τ) M hlay (fun a ha => ?_)
    let a' : w := ⟨⟨a, ha⟩, a.2⟩
    have h1 := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hτ (ψT (IsLocalRing.residue w a'))
      ⟨IsLocalRing.residue w a', rfl⟩
    have hρa : ρ τ a ∈ W := (hSt (ρ τ) a).2 a.2
    have h2 := hcomp τ a hρa
    rw [hψT] at h1
    have h3 : grdOneRed W ⟨ρ τ a, hρa⟩ = grdOneRed W a := by
      rw [← h2]
      exact congrArg Subtype.val h1
    unfold grdOneRed at h3
    have h4 := (algebraMap (IsLocalRing.ResidueField W) (AlgebraicClosure (IsLocalRing.ResidueField W))).injective h3
    have h5 : (⟨ρ τ a, hρa⟩ - a : W) ∈ IsLocalRing.maximalIdeal W := by
      rw [← IsLocalRing.residue_eq_zero_iff, map_sub, h4, sub_self]
    rw [ValuationSubring.valuation_lt_one_iff] at h5
    exact h5
  have hyR : yb ∈ R := by
    have h1 : IntermediateField.fixedField (H.comap ρ) ≤ IntermediateField.fixedField R.fixingSubgroup :=
      IntermediateField.fixedField_antitone hsub
    rw [InfiniteGalois.fixedField_fixingSubgroup] at h1
    exact h1 hyb
  obtain ⟨x, hx⟩ := (RingHom.mem_fieldRange).1 hyR
  obtain ⟨a', rfl⟩ := IsLocalRing.residue_surjective x
  refine ⟨⟨M.val a', a'.2⟩, (a' : M).2, ?_⟩
  rw [← hx, hψT]

end G
end PadicSections
