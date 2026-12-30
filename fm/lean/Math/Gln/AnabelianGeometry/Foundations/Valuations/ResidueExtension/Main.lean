import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueExtension.ImageBound
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueExtension.AbelianExponent
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueExtension.Statements
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedKummerCovers.Count
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueExtension.Galois
import Gln.AnabelianGeometry.Foundations.Valuations.AttainedBound.DependentFormBasic
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Main

noncomputable section

namespace PadicSections
namespace G

open B

section GenAut

variable {K F : Type} [Field K] [Field F] [Algebra K F] (W : ValuationSubring F)

theorem residueAutOfStable_comm (σ₁ σ₂ : F ≃ₐ[K] F) (h₁ : ∀ y, σ₁ y ∈ W ↔ y ∈ W) (h₂ : ∀ y, σ₂ y ∈ W ↔ y ∈ W)
    (hc : σ₁ * σ₂ = σ₂ * σ₁) :
    residueAutOfStable W σ₁ h₁ * residueAutOfStable W σ₂ h₂ = residueAutOfStable W σ₂ h₂ * residueAutOfStable W σ₁ h₁ := by
  letI := (grdResGalMap (K := K) W).toAlgebra
  refine AlgEquiv.ext fun x => ?_
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective x
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, residueAutOfStable_res, residueAutOfStable_res, residueAutOfStable_res,
    residueAutOfStable_res]
  congr 1
  exact Subtype.ext (congrArg (fun f : F ≃ₐ[K] F => f (a : F)) hc)

theorem residueAutOfStable_pow_eq_one (σ : F ≃ₐ[K] F) (hσ : ∀ y, σ y ∈ W ↔ y ∈ W) (l : ℕ) (hσl : σ ^ l = 1) :
    residueAutOfStable W σ hσ ^ l = 1 := by
  letI := (grdResGalMap (K := K) W).toAlgebra
  have hkm : ∀ (k : ℕ) (y : F), (σ ^ k) y ∈ W ↔ y ∈ W := by
    intro k
    induction k with
    | zero => intro y; exact Iff.rfl
    | succ k ih =>
      intro y
      rw [pow_succ, AlgEquiv.mul_apply]
      exact (ih (σ y)).trans (hσ y)
  have hk : ∀ (k : ℕ) (a : W), (residueAutOfStable W σ hσ ^ k) (IsLocalRing.residue W a) =
      IsLocalRing.residue W ⟨(σ ^ k) (a : F), (hkm k a).2 a.2⟩ := by
    intro k
    induction k with
    | zero => intro a; rfl
    | succ k ih =>
      intro a
      rw [pow_succ, AlgEquiv.mul_apply, residueAutOfStable_res, ih]
      congr 1
  refine AlgEquiv.ext fun x => ?_
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective x
  rw [hk, AlgEquiv.one_apply]
  congr 1
  apply Subtype.ext
  show (σ ^ l) (a : F) = a
  rw [hσl, AlgEquiv.one_apply]

theorem residue_algEquiv_pow_eq_one_of_forall (l : ℕ) (hall : ∀ σ : F ≃ₐ[K] F, σ ^ l = 1) :
    letI := (grdResGalMap (K := K) W).toAlgebra
    ∀ τ : IsLocalRing.ResidueField W ≃ₐ[IsLocalRing.ResidueField (W.comap (algebraMap K F))]
      IsLocalRing.ResidueField W,
      (∃ (σ : F ≃ₐ[K] F) (hσ : ∀ y, σ y ∈ W ↔ y ∈ W), τ = residueAutOfStable W σ hσ) → τ ^ l = 1 := by
  letI := (grdResGalMap (K := K) W).toAlgebra
  intro τ ⟨σ, hσ, e⟩
  rw [e]
  exact residueAutOfStable_pow_eq_one W σ hσ l (hall σ)

theorem residue_algEquiv_mul_comm_of_forall (hall : ∀ σ₁ σ₂ : F ≃ₐ[K] F, σ₁ * σ₂ = σ₂ * σ₁) :
    letI := (grdResGalMap (K := K) W).toAlgebra
    ∀ τ₁ τ₂ : IsLocalRing.ResidueField W ≃ₐ[IsLocalRing.ResidueField (W.comap (algebraMap K F))]
      IsLocalRing.ResidueField W,
      (∃ (σ : F ≃ₐ[K] F) (hσ : ∀ y, σ y ∈ W ↔ y ∈ W), τ₁ = residueAutOfStable W σ hσ) →
      (∃ (σ : F ≃ₐ[K] F) (hσ : ∀ y, σ y ∈ W ↔ y ∈ W), τ₂ = residueAutOfStable W σ hσ) → τ₁ * τ₂ = τ₂ * τ₁ := by
  letI := (grdResGalMap (K := K) W).toAlgebra
  intro τ₁ τ₂ ⟨σ₁, h₁, e₁⟩ ⟨σ₂, h₂, e₂⟩
  rw [e₁, e₂]
  exact residueAutOfStable_comm W σ₁ σ₂ h₁ h₂ (hall σ₁ σ₂)

end GenAut

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem layer_decomposition_bound_of_residue_unramified (hUnr : LayerResidueExtensionUnramified) : DecompositionImageBoundAbelianLayer := by
  intro p l n g k₁ L A _ _ _ _ _ _ _ S O N U hset hpow hcomm hIn W hWo gW hgood
  have hset' := hset
  obtain ⟨hP, hp, hl, hpl, hfin, hC, hG, hO, hInO, hN, hUo, hUH, hn⟩ := hset
  have hlk : (l : k₁) ≠ 0 := by
    intro h
    rw [CharP.cast_eq_zero_iff k₁ p] at h
    exact hpl ((Nat.prime_dvd_prime_iff_eq hp hl).1 h)
  have hb : twBase k₁ L A l := ⟨inferInstance, hC.1, hC.2.2.2.2.1, hC.2.2.2.2.2, hl, hlk⟩
  haveI hGal : IsGalois L (twT k₁ L A l (Set.range S)) := (galois_towerGroup_isProL k₁ L A l (Set.range S) hb).1
  haveI : FiniteDimensional L N := hN
  have hUH' : U ≤ N.fixingSubgroup := hUH
  have hle : N ≤ (IntermediateField.fixedField U) := le_fixedField_of_le_fixingSubgroup N U hUH'
  letI algN : Algebra N (IntermediateField.fixedField U) := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  letI : Module N (IntermediateField.fixedField U) := algN.toModule
  haveI hfd : FiniteDimensional N (IntermediateField.fixedField U) := finiteDimensional_fixedField_over_intermediate N U hUo hUH'
  haveI hgal : IsGalois N (IntermediateField.fixedField U) := isGalois_fixedField_over_intermediate N U hUo hUH' hn
  letI alg0 : Algebra (IsLocalRing.ResidueField ((W.comap (IntermediateField.fixedField U).val.toRingHom).comap (algebraMap N (IntermediateField.fixedField U)))) (IsLocalRing.ResidueField (W.comap (IntermediateField.fixedField U).val.toRingHom)) := (grdResGalMap (K := N) (W.comap (IntermediateField.fixedField U).val.toRingHom)).toAlgebra
  letI : Module (IsLocalRing.ResidueField ((W.comap (IntermediateField.fixedField U).val.toRingHom).comap (algebraMap N (IntermediateField.fixedField U)))) (IsLocalRing.ResidueField (W.comap (IntermediateField.fixedField U).val.toRingHom)) := alg0.toModule
  have e0 : ((W.comap (IntermediateField.fixedField U).val.toRingHom).comap (algebraMap N (IntermediateField.fixedField U))) = W.comap N.val.toRingHom := by
    ext x
    exact Iff.rfl
  have hgood' := hgood
  rw [← e0] at hgood'
  obtain ⟨hov, hF, hGn⟩ := hgood'
  letI algK0 : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField ((W.comap (IntermediateField.fixedField U).val.toRingHom).comap (algebraMap N (IntermediateField.fixedField U)))) :=
    (grdOneResHom (grdOneIota (k₁ := k₁) N) O ((W.comap (IntermediateField.fixedField U).val.toRingHom).comap (algebraMap N (IntermediateField.fixedField U))) hov).toAlgebra
  letI algK1 : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (W.comap (IntermediateField.fixedField U).val.toRingHom)) :=
    ((grdResGalMap (K := N) (W.comap (IntermediateField.fixedField U).val.toRingHom)).comp (grdOneResHom (grdOneIota (k₁ := k₁) N) O ((W.comap (IntermediateField.fixedField U).val.toRingHom).comap (algebraMap N (IntermediateField.fixedField U))) hov)).toAlgebra
  haveI : IsScalarTower (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField ((W.comap (IntermediateField.fixedField U).val.toRingHom).comap (algebraMap N (IntermediateField.fixedField U)))) (IsLocalRing.ResidueField (W.comap (IntermediateField.fixedField U).val.toRingHom)) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsAlgClosed (IsLocalRing.ResidueField O) := GrdNineADropBasic_res_algClosed O
  have hpO : ((p : ℕ) : IsLocalRing.ResidueField O) = 0 := by
    have h0 : ((p : ℕ) : O) = 0 := Subtype.ext (by simp)
    rw [← map_natCast (IsLocalRing.residue O) p, h0, map_zero]
  haveI hcharO : CharP (IsLocalRing.ResidueField O) p := (CharP.charP_iff_prime_eq_zero hp).2 hpO
  have hp1 : ((p : ℕ) : IsLocalRing.ResidueField (W.comap (IntermediateField.fixedField U).val.toRingHom)) = 0 := by
    rw [← map_natCast (algebraMap (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (W.comap (IntermediateField.fixedField U).val.toRingHom))) p, hpO, map_zero]
  haveI : CharP (IsLocalRing.ResidueField (W.comap (IntermediateField.fixedField U).val.toRingHom)) p := (CharP.charP_iff_prime_eq_zero hp).2 hp1
  have hl0 : ((l : ℕ) : IsLocalRing.ResidueField (W.comap (IntermediateField.fixedField U).val.toRingHom)) ≠ 0 := by
    intro h
    rw [CharP.cast_eq_zero_iff _ p] at h
    exact hpl ((Nat.prime_dvd_prime_iff_eq hp hl).1 h)
  have hPG : IsPGroup l ((IntermediateField.fixedField U) ≃ₐ[N] (IntermediateField.fixedField U)) := fun τ => ⟨1, by
    rw [pow_one]; exact fixedField_algEquiv_pow_eq_one N U hUH' l hpow τ⟩
  obtain ⟨hfd1, hgal1, -⟩ := GrdResGal_holds N (IntermediateField.fixedField U) l hl hPG (W.comap (IntermediateField.fixedField U).val.toRingHom) hl0
  haveI := hfd1
  haveI := hgal1
  obtain ⟨-, hsurj⟩ := GrdResSurj_holds N (IntermediateField.fixedField U) (W.comap (IntermediateField.fixedField U).val.toRingHom)
  have hrep : ∀ τ : IsLocalRing.ResidueField (W.comap (IntermediateField.fixedField U).val.toRingHom) ≃ₐ[IsLocalRing.ResidueField ((W.comap (IntermediateField.fixedField U).val.toRingHom).comap (algebraMap N (IntermediateField.fixedField U)))] IsLocalRing.ResidueField (W.comap (IntermediateField.fixedField U).val.toRingHom), ∃ (σ : (IntermediateField.fixedField U) ≃ₐ[N] (IntermediateField.fixedField U))
      (hσ : ∀ y, σ y ∈ (W.comap (IntermediateField.fixedField U).val.toRingHom) ↔ y ∈ (W.comap (IntermediateField.fixedField U).val.toRingHom)), τ = residueAutOfStable (W.comap (IntermediateField.fixedField U).val.toRingHom) σ hσ := by
    intro τ
    obtain ⟨σ, hσ, hres⟩ := hsurj τ
    refine ⟨σ, hσ, AlgEquiv.ext fun x => ?_⟩
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective x
    exact (hres a a.2 ((hσ a).2 a.2)).symm
  have hcommR := fun τ₁ τ₂ => residue_algEquiv_mul_comm_of_forall (W.comap (IntermediateField.fixedField U).val.toRingHom) (fixedField_algEquiv_mul_comm N U hUH' hcomm) τ₁ τ₂ (hrep τ₁) (hrep τ₂)
  have hpowR := fun τ => residue_algEquiv_pow_eq_one_of_forall (W.comap (IntermediateField.fixedField U).val.toRingHom) l (fixedField_algEquiv_pow_eq_one N U hUH' l hpow) τ (hrep τ)
  have hcount := card_image_stabilizing_subgroup_le N U hUH' hn W (hIn W hWo) (grdOneD W ⊓ grdOneH N)
    (fun σ hσ => ⟨hσ.2, hσ.1⟩) inferInstance
  have hcnt := GrdR1Cnt_holds hP (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField ((W.comap (IntermediateField.fixedField U).val.toRingHom).comap (algebraMap N (IntermediateField.fixedField U)))) (IsLocalRing.ResidueField (W.comap (IntermediateField.fixedField U).val.toRingHom)) p l gW hp hcharO hl
    hpl.symm hF hGn hfd1 hgal1 hcommR hpowR
    (hUnr p l n g k₁ L A S O N U hset' hpow hcomm hIn W hWo gW hgood hle hov)
  calc U.relIndex ((grdOneD W ⊓ grdOneH N) ⊔ U) ≤ Nat.card (IsLocalRing.ResidueField (W.comap (IntermediateField.fixedField U).val.toRingHom) ≃ₐ[IsLocalRing.ResidueField ((W.comap (IntermediateField.fixedField U).val.toRingHom).comap (algebraMap N (IntermediateField.fixedField U)))] IsLocalRing.ResidueField (W.comap (IntermediateField.fixedField U).val.toRingHom)) := hcount
    _ = Module.finrank (IsLocalRing.ResidueField ((W.comap (IntermediateField.fixedField U).val.toRingHom).comap (algebraMap N (IntermediateField.fixedField U)))) (IsLocalRing.ResidueField (W.comap (IntermediateField.fixedField U).val.toRingHom)) := IsGalois.card_aut_eq_finrank _ _
    _ ≤ l ^ (2 * gW.toNat) := hcnt

end G
end PadicSections
