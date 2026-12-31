import Gln.ArtinConjecture.GaloisFields.NumberFields.GaloisTowers.Unramified
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrimeDegreePlaces
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000
open NumberField
noncomputable section
namespace ArtinGaloisProofs.fields
open DworkFamily.St
open ArtinGalois.GaloisTowerLayers (IsPrimeDegreeGaloisStep NormalQ)

theorem base_sup' (k F : Fld) [NumberField k] [IsCMField k] [NumberField ↥(k ⊔ F)] [IsCMField ↥(k ⊔ F)]
    (hB : ArtinGalois.FieldTowers.BaseField' k) : ArtinGalois.FieldTowers.BaseField' (k ⊔ F) := by
  obtain ⟨hu, E₀, hE, hle, ⟨m, x, hm, hx, hx2⟩, rest⟩ := hB
  exact ⟨AutomorphicTensorProduct.isUnramifiedCMField_mono le_sup_left hu, E₀, hE, hle.trans le_sup_left, ⟨m, x, hm, (le_sup_left : k ≤ k ⊔ F) hx, hx2⟩, rest⟩

theorem gal_lift {A B C D : Fld} (hAB : A ≤ B) (hAC : A ≤ C) (hD : B ⊔ C = D) [FiniteDimensional ℚ B]
    [FiniteDimensional ℚ C] (hG : letI := ArtinGalois.alg hAB; IsGalois A B) (h : C ≤ D) :
    (letI := ArtinGalois.alg h; IsGalois C D) ∧
      (letI := ArtinGalois.alg h; letI := ArtinGalois.alg hAB; Module.finrank C D ∣ Module.finrank A B) := by
  subst hD
  letI iAB := ArtinGalois.alg hAB
  letI iAE : Algebra A ↥(B ⊔ C) := ArtinGalois.alg (hAB.trans le_sup_left)
  letI iAC := ArtinGalois.alg hAC
  letI iCE := ArtinGalois.alg h
  let ιB : B →ₐ[A] ↥(B ⊔ C) := { IntermediateField.inclusion (le_sup_left : B ≤ B ⊔ C) with commutes' := fun _ => rfl }
  let ιC : C →ₐ[A] ↥(B ⊔ C) := { IntermediateField.inclusion h with commutes' := fun _ => rfl }
  let K : IntermediateField A ↥(B ⊔ C) := ιB.fieldRange
  let L' : IntermediateField A ↥(B ⊔ C) := ιC.fieldRange
  haveI : IsGalois A K := IsGalois.of_algEquiv (AlgEquiv.ofInjectiveField ιB)
  haveI : FiniteDimensional A B := Module.Finite.of_restrictScalars_finite ℚ A B
  haveI : FiniteDimensional A K := LinearEquiv.finiteDimensional (AlgEquiv.ofInjectiveField ιB).toLinearEquiv
  have htop : K ⊔ L' = ⊤ := by
    rw [eq_top_iff]
    intro x _
    let S : IntermediateField ℚ ↥(B ⊔ C) := (K ⊔ L').restrictScalars ℚ
    have hBS : B ≤ S.map (B ⊔ C).val := by
      intro b hb
      exact ⟨⟨b, (le_sup_left : B ≤ B ⊔ C) hb⟩, (le_sup_left : K ≤ K ⊔ L') ⟨⟨b, hb⟩, rfl⟩, rfl⟩
    have hCS : C ≤ S.map (B ⊔ C).val := by
      intro c hc
      exact ⟨⟨c, h hc⟩, (le_sup_right : L' ≤ K ⊔ L') ⟨⟨c, hc⟩, rfl⟩, rfl⟩
    obtain ⟨z, hz, hzx⟩ := (sup_le hBS hCS) x.2
    have : z = x := Subtype.ext hzx
    rw [← this]
    exact hz
  haveI : IsGalois L' ↥(B ⊔ C) := IsGalois.sup_right K L' htop
  let f : L' ≃+* C := (AlgEquiv.ofInjectiveField ιC).symm.toRingEquiv
  have hc : (algebraMap C ↥(B ⊔ C)).comp f.toRingHom = (RingEquiv.refl ↥(B ⊔ C)).toRingHom.comp
      (algebraMap L' ↥(B ⊔ C)) := by
    refine RingHom.ext fun z => ?_
    have hz := (AlgEquiv.ofInjectiveField ιC).apply_symm_apply z
    change ιC (f z) = (z : ↥(B ⊔ C))
    exact congrArg Subtype.val hz
  refine ⟨IsGalois.of_equiv_equiv (F := L') (E := ↥(B ⊔ C)) (f := f) (g := RingEquiv.refl _) hc, ?_⟩
  haveI : FiniteDimensional L' ↥(B ⊔ C) := Module.Finite.of_restrictScalars_finite ℚ L' ↥(B ⊔ C)
  have hinj := IntermediateField.restrictRestrictAlgEquivMapHom_injective (F := A) (E := ↥(B ⊔ C)) K L' htop
  have hdvd : Nat.card Gal(↥(B ⊔ C)/L') ∣ Nat.card Gal(K/A) := by
    have h1 := Subgroup.card_subgroup_dvd_card (IntermediateField.restrictRestrictAlgEquivMapHom A K L' ↥(B ⊔ C)).range
    rwa [← Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv] at h1
  rw [IsGalois.card_aut_eq_finrank, IsGalois.card_aut_eq_finrank] at hdvd
  have e1 : Module.finrank A K = Module.finrank A B := (AlgEquiv.ofInjectiveField ιB).toLinearEquiv.finrank_eq.symm
  have e2 : Module.finrank L' ↥(B ⊔ C) = Module.finrank C ↥(B ⊔ C) :=
    Algebra.finrank_eq_of_equiv_equiv f (RingEquiv.refl _) hc
  rw [← e1, ← e2]
  exact hdvd

end ArtinGaloisProofs.fields
