import Gln.ArtinConjecture.GaloisFields.Families.RestrictionCorestriction.HeckeOperators
import Gln.ArtinConjecture.GaloisFields.Families.GaloisAction.RationalPoints
import Gln.ArtinConjecture.GaloisFields.Families.CohomologyComparison.AdelicExtension
import Gln.ArtinConjecture.GaloisFields.Families.GaloisAction.LevelStability
set_option autoImplicit false
open CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ResCorCochainOperators
open ArtinGalois.Fam ArtinGaloisProofs.OperatorSupportExpansion
open DworkFamily.St (Ql AbsGaloisRat)

variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} {n : ℕ} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c 0)} {cc : ℕ}

lemma exists_function_apply_one_eq {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (U : Subgroup (FiniteAdelicGL₁₁ D))
    (ρ : Representation R U M) (m : M) : ∃ f : Fu D U ρ, f.1 1 = m := by
  refine ⟨⟨fun g => if h : g ∈ U then ρ (⟨g, h⟩ : U)⁻¹ m else 0, fun u g => ?_⟩, ?_⟩
  · by_cases hg : g ∈ U
    · have hgu : g * u.1 ∈ U := U.mul_mem hg u.2
      simp only [dif_pos hg, dif_pos hgu]
      rw [← Module.End.mul_apply, ← map_mul]
      congr 2
    · have hgu : g * u.1 ∉ U := fun h => hg (by simpa using U.mul_mem h (U.inv_mem u.2))
      simp only [dif_neg hg, dif_neg hgu, map_zero]
  · show (if h : (1 : FiniteAdelicGL₁₁ D) ∈ U then ρ (⟨1, h⟩ : U)⁻¹ m else 0) = m
    rw [dif_pos U.one_mem]
    have : ((⟨1, U.one_mem⟩ : U))⁻¹ = 1 := by ext; simp
    rw [this, map_one, Module.End.one_apply]

lemma isRp_image_galoisAction (a : IsDedekindDomain.FiniteAdeleRing (NumberField.RingOfIntegers D.K) D.K ≃+* IsDedekindDomain.FiniteAdeleRing (NumberField.RingOfIntegers D.K) D.K)
    (γ : AbsGaloisRat) (s0 : ∀ u, u ∈ LevelSubgroup D 0 cc ↔ gA D a γ u ∈ LevelSubgroup D 0 cc)
    (sn : ∀ u, u ∈ LevelSubgroup D n cc ↔ gA D a γ u ∈ LevelSubgroup D n cc) {Y : Finset (FiniteAdelicGL₁₁ D)}
    (hY : IsLeftCosetRepresentatives (LevelSubgroup D 0 cc) (LevelSubgroup D n cc) Y) : IsLeftCosetRepresentatives (LevelSubgroup D 0 cc) (LevelSubgroup D n cc) (Y.image (gA D a γ)) := by
  refine ⟨fun x hx => ?_, fun z hz => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    exact (s0 y).1 (hY.1 y hy)
  · have ez : z = gA D a γ (gA D a.symm γ z) := (ArtinGaloisProofs.GaloisOperatorOnForms.gA_gA_symm_apply a γ z).symm
    have hz' : gA D a.symm γ z ∈ LevelSubgroup D 0 cc := (s0 _).2 (ez ▸ hz)
    obtain ⟨x, ⟨hx, hxz⟩, hu⟩ := hY.2 _ hz'
    refine ⟨gA D a γ x, ⟨Finset.mem_image_of_mem _ hx, ?_⟩, fun w ⟨hw, hwz⟩ => ?_⟩
    · rw [ez, ← map_inv, ← map_mul]; exact (sn _).1 hxz
    · obtain ⟨x2, hx2, rfl⟩ := Finset.mem_image.1 hw
      rw [ez, ← map_inv, ← map_mul] at hwz
      rw [hu x2 ⟨hx2, (sn _).2 hwz⟩]

lemma P_equiv (a : IsDedekindDomain.FiniteAdeleRing (NumberField.RingOfIntegers D.K) D.K ≃+* IsDedekindDomain.FiniteAdeleRing (NumberField.RingOfIntegers D.K) D.K)
    (γ : AbsGaloisRat) (hγ' : GalK D γ⁻¹) (s0 : ∀ u, u ∈ LevelSubgroup D 0 cc ↔ gA D a γ u ∈ LevelSubgroup D 0 cc)
    (T : LatticeCoefficientModule D c W0 0 𝔞 →ₗ[LevelWeightDiamondAlgebra D c 0 ⧸ 𝔞] LatticeCoefficientModule D c W0 0 𝔞)
    (φ0 : Rep.res (gK D γ⁻¹ hγ') (FuR D (LevelSubgroup D 0 cc) (coefficientModuleRep D c W0 0 𝔞 cc)) ⟶ FuR D (LevelSubgroup D 0 cc) (coefficientModuleRep D c W0 0 𝔞 cc))
    (hφ : ∀ f g, (φ0.hom.toLinearMap f).1 (gA D a γ g) = T (f.1 g)) {v : FiniteAdelicGL₁₁ D} (hv : v ∈ LevelSubgroup D 0 cc)
    (m : LatticeCoefficientModule D c W0 0 𝔞) : T (r0 W0 𝔞 cc v m) = r0 W0 𝔞 cc (gA D a γ v) (T m) := by
  obtain ⟨f, hf⟩ := exists_function_apply_one_eq (LevelSubgroup D 0 cc) (coefficientModuleRep D c W0 0 𝔞 cc) m
  have hv' : gA D a γ v ∈ LevelSubgroup D 0 cc := (s0 v).1 hv
  have hvi : gA D a γ v⁻¹ ∈ LevelSubgroup D 0 cc := (s0 _).1 ((LevelSubgroup D 0 cc).inv_mem hv)
  have e1 := hφ f v⁻¹
  have e2 : f.1 v⁻¹ = coefficientModuleRep D c W0 0 𝔞 cc ⟨v, hv⟩ m := by
    have := f.2 (⟨v, hv⟩ : LevelSubgroup D 0 cc)⁻¹ 1
    rw [one_mul, inv_inv, hf] at this
    exact this
  have e3 : (φ0.hom.toLinearMap f).1 (gA D a γ v⁻¹) =
      coefficientModuleRep D c W0 0 𝔞 cc ⟨gA D a γ v, hv'⟩ ((φ0.hom.toLinearMap f).1 1) := by
    have := (φ0.hom.toLinearMap f).2 (⟨gA D a γ v⁻¹, hvi⟩ : LevelSubgroup D 0 cc) 1
    rw [one_mul] at this
    rw [this]
    congr 2
    ext; simp [map_inv]
  have e4 : (φ0.hom.toLinearMap f).1 1 = T m := by
    have := hφ f 1
    rw [map_one, hf] at this
    exact this
  rw [r0_of ⟨v, hv⟩, r0_of ⟨_, hv'⟩, ← e2, ← e1, e3, e4]

end ArtinGaloisProofs.ResCorCochainOperators
