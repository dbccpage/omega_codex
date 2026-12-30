import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.NoPole.Defs
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Measures.LinearForms
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.NoPoleAtZeros
open ArtinSoluble Iwasawa ArtinAllFields ArtinAllFields.EF.BlockStep₂
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [CA.IsCNL O] [PComplete p O]

def dlt {T : F.Lev} (η : ClassGroupModTorsion T →* Multiplicative (ZMod p)) (μ : Iwasawa O (ClassGroupModTorsion T)) : Iwasawa O (ClassGroupModTorsion T) :=
  CyclicPatchedModules.integ (mapCoeff _ (algebraMap O (Iwasawa O (ClassGroupModTorsion T))) μ) fun c => (η c).toAdd.val • of O c

theorem isCompleteNoetherianLocal_iwasawa₂ {T : F.Lev} : CA.IsCNL (Iwasawa O (ClassGroupModTorsion T)) := {}

attribute [local instance] isCompleteNoetherianLocal_iwasawa₂

theorem isLetter_etaOf {T : F.Lev} (η : ClassGroupModTorsion T →* Multiplicative (ZMod p)) :
    CyclicPatchedModules.IsLetter fun c : ClassGroupModTorsion T => (η c).toAdd.val • of O c := by
  obtain ⟨U, hU⟩ : ∃ U : OpenSubgroup (ClassGroupModTorsion T), ∀ a ∈ U, ∃ g, g ^ p ^ 1 = a := ⟨⟨_, IsFiniteZpModule.isOpen_range_pow (ClassGroupModTorsion T) 1⟩, fun _ h => h⟩
  have hη : CyclicPatchedModules.IsLetter fun c : ClassGroupModTorsion T => ((η c).toAdd.val : Iwasawa O (ClassGroupModTorsion T)) := fun n => ⟨U, fun c u hu => by
    obtain ⟨u, rfl⟩ := hU u hu
    simp [map_mul, map_pow]⟩
  simpa [nsmul_eq_mul, Pi.mul_def] using hη.mul (CyclicPatchedModules.isLetter_of (p := p) (Λ := O) (G := ClassGroupModTorsion T))

theorem iwasawa_dlt_add {T : F.Lev} (η : ClassGroupModTorsion T →* Multiplicative (ZMod p)) (x y : Iwasawa O (ClassGroupModTorsion T)) : dlt η (x + y) = dlt η x + dlt η y := by
  rw [dlt, map_add]
  exact (isLetter_etaOf η).integ_linear.map_add _ _

theorem iwasawa_dlt_algebraMap_mul {T : F.Lev} (η : ClassGroupModTorsion T →* Multiplicative (ZMod p)) (a : O) (x : Iwasawa O (ClassGroupModTorsion T)) :
    dlt η (algebraMap O _ a * x) = algebraMap O _ a * dlt η x := by
  rw [dlt, map_mul, mapCoeff_algebraMap, ← Algebra.smul_def, (isLetter_etaOf η).integ_linear.map_smul, smul_eq_mul]
  rfl

omit [CA.IsCNL O] [PComplete p O] in
theorem mapCoeff_mapCoeff_algebraMap {T : F.Lev} (e : Iwasawa O (ClassGroupModTorsion T) →ₐ[O] O) (x : Iwasawa O (ClassGroupModTorsion T)) :
    mapCoeff _ e.toRingHom (mapCoeff _ (algebraMap O (Iwasawa O (ClassGroupModTorsion T))) x) = x := Iwasawa.ext fun U => by
  ext g
  simp

theorem der_dlt_one_eq_der_toAdd {B T : F.Lev} (le : B ≤ T) {ρ : MatRep F.G (Fin n) O} {χ' : F.G →* Oˣ} (pair : IsPair B ρ χ') (η : ClassGroupModTorsion T →* Multiplicative (ZMod p))
    (x : Iwasawa O (ClassGroupModTorsion T)) : der χ' (dlt η x) 1 = der χ' x (fun g => (η (toG T g)).toAdd) := by
  obtain ⟨e, he, hd, -⟩ := pair.exists_eval le
  have sur : Function.Surjective e.toRingHom := fun c => ⟨algebraMap O _ c, e.commutes c⟩
  have := IsLocalHom.of_surjective e.toRingHom sur
  have h := (isLetter_etaOf η).integ_map (mapCoeff _ (algebraMap O (Iwasawa O (ClassGroupModTorsion T))) x) e.toRingHom
  rw [mapCoeff_mapCoeff_algebraMap e] at h
  rw [hd, dlt]
  refine h.symm.trans (congrArg (CyclicPatchedModules.integ x) (funext fun c => ?_))
  have hc : toG T (ClassGroupModTorsion.out c) = c := Function.surjInv_eq (toG_surjective T) c
  have hec := he (ClassGroupModTorsion.out c)
  rw [hc] at hec
  simp [hec, hc, -ZMod.natCast_val]

end ArtinAllFieldsProofs.NoPoleAtZeros
