import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SpecializationMap.GroupIsoStatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SpecializationMap.LayerFixed
import Gln.AnabelianGeometry.Foundations.Valuations.TrivialInertia.DecompositionEqInertia
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueExtension.Galois
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueExtension.DecompositionSurjective
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Profinite

noncomputable section

namespace PadicSections
namespace G

open B

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem grdOneT1Phi_holds : LayerGaloisReductionIso := by
  intro _ _ p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ _ S hC _ O _ _ W hW hSt N hN hffb
  classical
  letI : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (towerRingComapBase W)) :=
    (constantResidueToBaseResidue hW).toAlgebra
  letI : Algebra (IsLocalRing.ResidueField (towerRingComapBase W))
      (AlgebraicClosure (IsLocalRing.ResidueField W)) := (baseResidueToAlgebraicClosure W).toAlgebra
  obtain ⟨hff, -, -, -, -, hAalg⟩ := hC
  have hN' := hN
  obtain ⟨hNfd, hNgal⟩ := hN
  have : Normal L N := IsGalois.to_normal
  have : Normal L (twT k₁ L A l (Set.range S)) := (isGalois_proLTower k₁ L A l (Set.range S)).to_normal
  let WN : ValuationSubring N := W.comap (algebraMap N (twT k₁ L A l (Set.range S)))
  letI iR : Algebra (IsLocalRing.ResidueField (towerRingComapBase W)) (IsLocalRing.ResidueField WN) :=
    (grdResGalMap (K := L) WN).toAlgebra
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
  have hψ : ∀ x : WN, ψ (IsLocalRing.residue WN x) = grdOneRed W ⟨(x : N), x.2⟩ := by
    intro x
    show (algebraMap _ _) (grdResGalMap (K := N) W (IsLocalRing.residue WN x)) = _
    unfold grdOneRed grdResGalMap
    rw [IsLocalRing.ResidueField.map_residue]
    rfl
  have hrange : ψ.fieldRange = layerResidueField W N := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective x
      unfold layerResidueField
      apply IntermediateField.subset_adjoin
      exact ⟨⟨(a : N), a.2⟩, (a : N).2, (hψ a).symm⟩
    · unfold layerResidueField
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨a, haN, rfl⟩
      exact ⟨IsLocalRing.residue WN ⟨⟨_, haN⟩, a.2⟩, hψ _⟩
  let e : IsLocalRing.ResidueField WN ≃ₐ[IsLocalRing.ResidueField (towerRingComapBase W)] layerResidueField W N :=
    (AlgEquiv.ofInjectiveField ψ).trans (IntermediateField.equivOfEq hrange)
  have he : ∀ x : WN, ((e (IsLocalRing.residue WN x) : layerResidueField W N) :
      AlgebraicClosure (IsLocalRing.ResidueField W)) = grdOneRed W ⟨(x : N), x.2⟩ := hψ
  have hext : ∀ σ : N ≃ₐ[L] N, ∃ σ' : towerGaloisGroup₂ k₁ L A l (Set.range S),
      ∀ x : N, σ' (x : twT k₁ L A l (Set.range S)) = (σ x : twT k₁ L A l (Set.range S)) := by
    intro σ
    obtain ⟨σ', hσ'⟩ := AlgEquiv.restrictNormalHom_surjective (F := L) (K₁ := N)
      (E := twT k₁ L A l (Set.range S)) σ
    exact ⟨σ', fun x => by rw [← hσ', AlgEquiv.restrictNormalHom_apply]⟩
  have hstab : ∀ (σ : N ≃ₐ[L] N) (x : N), σ x ∈ WN ↔ x ∈ WN := by
    intro σ x
    obtain ⟨σ', hσ'⟩ := hext σ
    show algebraMap N _ (σ x) ∈ W ↔ algebraMap N _ x ∈ W
    have h1 : algebraMap N (twT k₁ L A l (Set.range S)) (σ x) = σ' (algebraMap N _ x) := (hσ' x).symm
    rw [h1]
    exact hSt σ' _
  let σW : (N ≃ₐ[L] N) → WN ≃+* WN := fun σ =>
    { toFun := fun x => ⟨σ x, (hstab σ x).2 x.2⟩
      invFun := fun x => ⟨σ.symm x, (hstab σ _).1 (by rw [AlgEquiv.apply_symm_apply]; exact x.2)⟩
      left_inv := fun x => Subtype.ext (σ.symm_apply_apply x)
      right_inv := fun x => Subtype.ext (σ.apply_symm_apply x)
      map_mul' := fun x y => Subtype.ext (map_mul σ _ _)
      map_add' := fun x y => Subtype.ext (map_add σ _ _) }
  have hres : ∀ σ (x : WN), IsLocalRing.ResidueField.mapEquiv (σW σ) (IsLocalRing.residue WN x) =
      IsLocalRing.residue WN (σW σ x) := by
    intro σ x
    rw [IsLocalRing.ResidueField.mapEquiv_apply, IsLocalRing.ResidueField.map_residue]
    rfl
  have hcomm : ∀ σ (c : IsLocalRing.ResidueField (towerRingComapBase W)),
      IsLocalRing.ResidueField.mapEquiv (σW σ) (algebraMap _ (IsLocalRing.ResidueField WN) c) =
        algebraMap _ (IsLocalRing.ResidueField WN) c := by
    intro σ c
    obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective c
    haveI := grdResGalIncl_isLocalHom (K := L) WN
    have hc : algebraMap (IsLocalRing.ResidueField (towerRingComapBase W)) (IsLocalRing.ResidueField WN)
        (IsLocalRing.residue _ b) = IsLocalRing.residue WN ⟨algebraMap L N b, b.2⟩ :=
      (IsLocalRing.ResidueField.map_residue (grdResGalIncl (K := L) WN) b :)
    rw [hc, hres]
    congr 1
    exact Subtype.ext (σ.commutes _)
  let bar : (N ≃ₐ[L] N) → (IsLocalRing.ResidueField WN ≃ₐ[IsLocalRing.ResidueField (towerRingComapBase W)]
      IsLocalRing.ResidueField WN) := fun σ => AlgEquiv.ofRingEquiv (hcomm σ)
  have hbar : ∀ σ (x : WN), bar σ (IsLocalRing.residue WN x) = IsLocalRing.residue WN (σW σ x) :=
    fun σ x => hres σ x
  have hmul : ∀ σ τ, bar (σ * τ) = bar σ * bar τ := by
    intro σ τ
    ext y
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
    rw [AlgEquiv.mul_apply, hbar, hbar, hbar]
    rfl
  let barH : (N ≃ₐ[L] N) →* (IsLocalRing.ResidueField WN ≃ₐ[IsLocalRing.ResidueField (towerRingComapBase W)]
      IsLocalRing.ResidueField WN) :=
    { toFun := bar, map_one' := by
        ext y
        obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
        rw [hbar]; rfl
      map_mul' := hmul }
  have hinj : Function.Injective barH := by
    rw [injective_iff_map_eq_one]
    intro σ h1
    obtain ⟨σ', hσ'⟩ := hext σ
    have hv : ∀ a : W, (a : twT k₁ L A l (Set.range S)) ∈ N → W.valuation (σ' a - a) < 1 := by
      intro a haN
      let x : WN := ⟨⟨_, haN⟩, a.2⟩
      have h2 : bar σ (IsLocalRing.residue WN x) = IsLocalRing.residue WN x := by
        have := congrArg (fun f => f (IsLocalRing.residue WN x)) h1
        exact this
      rw [hbar, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
        ValuationSubring.valuation_lt_one_iff] at h2
      have h3 := ComapValuationLtOne.lt_of_comap (algebraMap N (twT k₁ L A l (Set.range S))) W _ h2
      have e3 : algebraMap N (twT k₁ L A l (Set.range S)) (((σW σ x - x : WN) : N)) = σ' a - a := by
        rw [show ((σW σ x - x : WN) : N) = σ ⟨_, haN⟩ - ⟨_, haN⟩ from rfl, map_sub]
        rw [show algebraMap N (twT k₁ L A l (Set.range S)) (σ ⟨_, haN⟩) = σ' a from (hσ' ⟨_, haN⟩).symm]
        rfl
      rw [e3] at h3
      exact h3
    have hfix := grdOneT1Phi_fixes hp hl hpl hff hAalg W hW hffb σ' N hN' hv
    ext y
    rw [AlgEquiv.one_apply]
    have h4 := hfix _ y.2
    rw [hσ' y] at h4
    exact congrArg Subtype.val h4
  have hsurj : Function.Surjective barH := by
    intro τ
    obtain ⟨-, hτ⟩ := GrdResSurj_holds L N WN
    obtain ⟨σ, -, hσ⟩ := hτ τ
    refine ⟨σ, ?_⟩
    ext y
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
    show bar σ _ = _
    rw [hbar]
    exact hσ (x : N) x.2 ((hstab σ x).2 x.2)
  let φ := (MulEquiv.ofBijective barH ⟨hinj, hsurj⟩).trans (AlgEquiv.autCongr e)
  refine ⟨φ, fun σ a haN h => ?_⟩
  let x : WN := ⟨⟨_, haN⟩, a.2⟩
  have hx : e.symm ⟨grdOneRed W a, IntermediateField.subset_adjoin _ _ ⟨a, haN, rfl⟩⟩ =
      IsLocalRing.residue WN x := by
    apply e.injective
    rw [AlgEquiv.apply_symm_apply]
    apply Subtype.ext
    rw [he]
  show ((e (bar σ (e.symm _))) : AlgebraicClosure (IsLocalRing.ResidueField W)) = _
  rw [hx, hbar, he]
  rfl

end G
end PadicSections
