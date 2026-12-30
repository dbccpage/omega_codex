import Gln.ArtinConjecture.GaloisFields.Families.Patching.ComplexesExistence
set_option autoImplicit false
open NumberField Filter Matrix ArtinSoluble ArtinSoluble.Z ArtinSoluble.Ultra ArtinGalois.Z ArtinGalois.ZZ
open ArtinGalois.Fam (Datum Coef Loci FamilyThroughAnchor BasicWeightData Cx RamifiedHeckeFunction LevelWeightDiamondAlgebra aFree Arith)
open scoped Classical
noncomputable section
namespace ArtinGalois.FamilyLevelPatching

def FiniteOrderWeightsZero : Prop := ∀ (J : ArtinGalois.Fam.Base) (D : Datum J) (χ : Arith D), IsOfFinOrder χ.μ → ∀ τ, χ.m τ = 0

def ExistsNonBoundaryCycle : Prop := ∀ (J : ArtinGalois.Fam.Base) (B : Base J.p) (D : Datum J) (c : Coef J) (W0 : BasicWeightData D)
  (C : Cx D c (RamifiedHeckeFunction D c W0)) (Λ : WeightsAndLatticeBasis B c W0) (n : ℕ) (star : Bool) (Mx S T : Set QPlace)
  (le : D.K.fixingSubgroup ≤ B.E) (odd : Odd D.N) (m : B.IsModulus star D.K.fixingSubgroup S T) (o : IsO (CoefficientSubring c))
  (Lv : Lev (complexGeometryAtModulus Λ (C.rk n) star Mx S T le odd m o)) (e : LevelWeightDiamondAlgebra D c n →+* Lv.R),
  FIn → LocWell → AvatarLocalAgreement → FitsZ B → D.SatisfiesStandingConditions → C.Spec2 W0 → IsMixedPlaceSet D Mx → LevelConclusions C Lv e → PlacesOutsideAvoidBadSets D S n →
  ∀ (χ : Arith D) f φ (π : Form) (y : Lv.R →+* ℂ_[J.p]), FormAt n S χ f φ π → PtOf e f y → (∀ τ, χ.m τ = 0) →
    ∃ x ∈ Lv.E (RingHom.id _) y π, x ∉ Lv.C.Bd y (complexGeometryAtModulus Λ (C.rk n) star Mx S T le odd m o).q

theorem occAt (hM : FiniteOrderWeightsZero) (hC : ExistsNonBoundaryCycle) : OccurrenceAtLevel := by
  intro J B D c W0 C Λ n star Mx S T le odd m o Lv e hIn hLW hAv hB hok hSp hMx hLe hoff χ f φ π y hfa hpt
  have hm0 := hM J D χ hfa.1
  refine ⟨?_, ⟨Λ.wts n χ φ π hfa.2.2.1 hm0 hfa.2.2.2.2.2.1, hfa.2.2.2.2.2.2⟩,
    hC J B D c W0 C Λ n star Mx S T le odd m o Lv e hIn hLW hAv hB hok hSp hMx hLe hoff χ f φ π y hfa hpt hm0⟩
  intro ob
  obtain ⟨a, ha, hao⟩ := Subring.mem_map.1 ob.2
  have h1 := hLe.2.2.1 ⟨a, ha⟩ ob hao.symm
  have h2 := hfa.2.2.2.1.1.1.1 ⟨a, ha⟩
  show y (algebraMap _ _ ob) = (ob : ℂ_[J.p])
  rw [← h1, hpt, ← hao]
  congr 1

theorem patFN_of_mZero_of_nonBoundaryCycle (hM : FiniteOrderWeightsZero) (hC : ExistsNonBoundaryCycle) (hF : ScalarOperatorAtLevel) : ArtinGalois.ZZ.PatFN := patFN_of_occAt_of_scalarOperator (occAt hM hC) hF

end ArtinGalois.FamilyLevelPatching
