import Gln.ArtinConjecture.GaloisFields.Families.ModelOperators.ChainMapMatrices
set_option autoImplicit false
open CategoryTheory Matrix NumberField ArtinGalois.Fam
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ModelChainMapMatrices
open DworkFamily.St (Ql)
section cd
variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ} {W0 : BasicWeightData D} {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p} {cc : ℕ}
  {R : Type} [CommRing R] [Algebra c.O R] {φR : (chS f).range →+* R}
  {hφ : ∀ o : c.O, φR ((chS f).rangeRestrict (algebraMap c.O (LevelWeightDiamondAlgebra D c n) o)) = algebraMap c.O R o} {ε : FiniteAdelicGL₁₁ D → Rˣ}


theorem coefficientChangeMap_map_add (m m' : @MaW B D c _ _ (DescendedBasicLattice c W0) (chS f).range _ (imageRingAlgebra f)) :
    coefficientChangeMap₂ W0 f φR hφ (m + m') = coefficientChangeMap₂ W0 f φR hφ m + coefficientChangeMap₂ W0 f φR hφ m' := by
  letI := imageRingAlgebra f
  exact map_add (LinearMap.rTensor (DescendedBasicLattice c W0) (bcO f φR hφ)) m m'

theorem coefficientChangeMap_map_smul (a : (chS f).range) (m : @MaW B D c _ _ (DescendedBasicLattice c W0) (chS f).range _ (imageRingAlgebra f)) :
    letI := imageRingAlgebra f
    coefficientChangeMap₂ W0 f φR hφ (a • m) = φR a • coefficientChangeMap₂ W0 f φR hφ m := by
  letI := imageRingAlgebra f
  induction m using TensorProduct.induction_on with
  | zero => simp [coefficientChangeMap₂]
  | tmul x v =>
    rw [TensorProduct.smul_tmul']
    simp only [coefficientChangeMap₂, LinearMap.rTensor_tmul]
    rw [TensorProduct.smul_tmul']
    congr 1
    exact map_mul φR a x
  | add x y hx hy =>
    rw [smul_add, coefficientChangeMap_map_add, coefficientChangeMap_map_add, hx, hy, smul_add]

end cd

section cd2
variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ} {W0 : BasicWeightData D} {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p} {cc : ℕ}
  {R : Type} [CommRing R] [Algebra c.O R] {φR : (chS f).range →+* R}
  {hφ : ∀ o : c.O, φR ((chS f).rangeRestrict (algebraMap c.O (LevelWeightDiamondAlgebra D c n) o)) = algebraMap c.O R o} {ε : FiniteAdelicGL₁₁ D → Rˣ}

theorem coefficientChangeMap_sub (m m' : @MaW B D c _ _ (DescendedBasicLattice c W0) (chS f).range _ (imageRingAlgebra f)) :
    coefficientChangeMap₂ W0 f φR hφ (m - m') = coefficientChangeMap₂ W0 f φR hφ m - coefficientChangeMap₂ W0 f φR hφ m' := by
  letI := imageRingAlgebra f
  exact map_sub (LinearMap.rTensor (DescendedBasicLattice c W0) (bcO f φR hφ)) m m'

theorem rel_cochainMap (ψR : TwistedWeightCochains c W0 n cc ε ⟶ TwistedWeightCochains c W0 n cc ε)
    (ψA : (letI := imageRingAlgebra f; TwistedWeightCochains (R := (chS f).range) c W0 n cc (epsA f) ⟶ TwistedWeightCochains (R := (chS f).range) c W0 n cc (epsA f)))
    (h : ∀ y' y, IsCoefficientChange W0 f cc φR hφ ε y' y → IsCoefficientChange W0 f cc φR hφ ε (ArtinGalois.Fam.Rep.fn D ψR y') (ArtinGalois.Fam.Rep.fn D ψA y))
    (q : ℕ) (y' y) (hy : IsCochainCoefficientChange W0 f cc φR hφ ε q y' y) :
    IsCochainCoefficientChange W0 f cc φR hφ ε q (((cochainMapOfHom D ψR).f q).hom y') (((letI := imageRingAlgebra f; cochainMapOfHom D ψA).f q).hom y) :=
  fun σ => h _ _ (hy σ)

theorem rel_lin (FR GR : LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε) ⟶
      LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε))
    (FA GA : (letI := imageRingAlgebra f; LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f)) ⟶
      LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f))))
    (sA tA : (chS f).range) (s t : R) (hs : φR sA = s) (ht : φR tA = t)
    (hF : ∀ q y' y, IsCochainCoefficientChange W0 f cc φR hφ ε q y' y → IsCochainCoefficientChange W0 f cc φR hφ ε q ((FR.f q).hom y') ((FA.f q).hom y))
    (hG : ∀ q y' y, IsCochainCoefficientChange W0 f cc φR hφ ε q y' y → IsCochainCoefficientChange W0 f cc φR hφ ε q ((GR.f q).hom y') ((GA.f q).hom y))
    (q : ℕ) (y' y) (hy : IsCochainCoefficientChange W0 f cc φR hφ ε q y' y) :
    IsCochainCoefficientChange W0 f cc φR hφ ε q (((s • FR - t • GR).f q).hom y') (((letI := imageRingAlgebra f; sA • FA - tA • GA).f q).hom y) := by
  letI := imageRingAlgebra f
  intro σ g
  have e1 := hF q y' y hy σ g
  have e2 := hG q y' y hy σ g
  change (s • ((FR.f q).hom y' σ).1 g - t • ((GR.f q).hom y' σ).1 g) =
    coefficientChangeMap₂ W0 f φR hφ (sA • ((FA.f q).hom y σ).1 g - tA • ((GA.f q).hom y σ).1 g)
  rw [coefficientChangeMap_sub, coefficientChangeMap_map_smul, coefficientChangeMap_map_smul, hs, ht, ← e1, ← e2]

theorem map_qz_of_isUnit₃ {A : Type} [CommRing A] (φ : A →+* R) (x : A) (hx : IsUnit x) (e : ℤ) : φ (ringZPow x e) = ringZPow (φ x) e := by
  unfold ringZPow
  split_ifs
  · exact map_pow _ _ _
  · rw [map_pow]
    congr 1
    obtain ⟨u, rfl⟩ := hx
    rw [Ring.inverse_unit]
    have : φ (u : A) = ((Units.map φ.toMonoidHom u : Rˣ) : R) := rfl
    rw [this, Ring.inverse_unit]
    rfl
end cd2
end ArtinGaloisProofs.ModelChainMapMatrices
