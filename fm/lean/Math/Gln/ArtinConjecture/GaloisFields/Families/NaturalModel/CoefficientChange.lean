import Gln.ArtinConjecture.GaloisFields.Families.NaturalModel.ChainMapMatrices
set_option autoImplicit false
open CategoryTheory Matrix NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ModelOperatorsCoeffChange
open ArtinGalois.Fam.FiniteModelHeckeGalois (pw uOperatorChainMaps nOperatorChainMaps)
open ArtinGalois.Fam
open DworkFamily.St (Ql)

section gen
variable {k G H : Type} [CommRing k] [Group G] [Group H] {M : Rep k H} {N : Rep k G}

theorem cochains_apply (g : G →* H) (φ : Rep.res g M ⟶ N) (q : ℕ)
    (y : (groupCohomology.inhomogeneousCochains M).X q) (σ : Fin q → G) :
    ((groupCohomology.cochainsMap g φ).f q).hom y σ = φ.hom.toLinearMap ((y : (Fin q → H) → M) (g ∘ σ)) := rfl

theorem cochainsFunctor_map_f_apply {M' : Rep k H} (ψ : M ⟶ M') (q : ℕ)
    (y : (groupCohomology.inhomogeneousCochains M).X q) (σ : Fin q → H) :
    (((groupCohomology.cochainsFunctor k H).map ψ).f q).hom y σ = ψ.hom.toLinearMap ((y : (Fin q → H) → M) σ) := rfl

end gen

section rel
variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ} {W0 : BasicWeightData D} {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p} {cc : ℕ}
  {R : Type} [CommRing R] [Algebra c.O R] (φR : (chS f).range →+* R)
  (hφ : ∀ o : c.O, φR ((chS f).rangeRestrict (algebraMap c.O (LevelWeightDiamondAlgebra D c n) o)) = algebraMap c.O R o) (ε : FiniteAdelicGL₁₁ D → Rˣ)

theorem coefficientChange_smul (a : (chS f).range) :
    letI := imageRingAlgebra f
    ∀ m : MaW D c (DescendedBasicLattice c W0) (chS f).range, coefficientChangeMap₂ W0 f φR hφ (a • m) = φR a • coefficientChangeMap₂ W0 f φR hφ m := by
  letI := imageRingAlgebra f
  intro m
  induction m using TensorProduct.induction_on with
  | zero => simp [coefficientChangeMap₂]
  | tmul x v =>
    simp only [coefficientChangeMap₂, TensorProduct.smul_tmul', LinearMap.rTensor_tmul, smul_eq_mul]
    congr 1
    exact map_mul φR a x
  | add x y hx hy =>
    simp only [coefficientChangeMap₂] at hx hy ⊢
    rw [smul_add, map_add, map_add, hx, hy, smul_add]

def Compat (XR : LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε) ⟶
      LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε))
    (XA : (letI := imageRingAlgebra f; LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f)) ⟶
      LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f)))) : Prop :=
  letI := imageRingAlgebra f
  ∀ q y' y, IsCochainCoefficientChange W0 f cc φR hφ ε q y' y → IsCochainCoefficientChange W0 f cc φR hφ ε q ((XR.f q).hom y') ((XA.f q).hom y)

theorem coefficientChange_compatible_id :
    letI := imageRingAlgebra f
    Compat (W0 := W0) (cc := cc) φR hφ ε (𝟙 _) (𝟙 _) := by
  intro q y' y h
  exact h

theorem compatible_smul {XR : LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε) ⟶
      LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε)}
    {XA : (letI := imageRingAlgebra f; LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f)) ⟶
      LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f)))}
    (h : Compat φR hφ ε XR XA) {r : R} {a : (chS f).range} (hr : r = φR a) :
    letI := imageRingAlgebra f
    Compat φR hφ ε (r • XR) (a • XA) := by
  letI := imageRingAlgebra f
  intro q y' y hy σ g
  subst hr
  have e := h q y' y hy σ g
  exact (congrArg (φR a • ·) e).trans (coefficientChange_smul φR hφ a _).symm

theorem coefficientChange_compatible_sub {XR YR : LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε) ⟶
      LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) R n cc ε)}
    {XA YA : (letI := imageRingAlgebra f; LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f)) ⟶
      LevelCochainComplex₃ D (LevelSubgroup D n cc) (twistedWeightModuleRep D c (DescendedBasicLattice c W0) (chS f).range n cc (epsA f)))}
    (h : Compat φR hφ ε XR XA) (h' : Compat φR hφ ε YR YA) :
    letI := imageRingAlgebra f
    Compat φR hφ ε (XR - YR) (XA - YA) := by
  letI := imageRingAlgebra f
  intro q y' y hy σ g
  exact (congrArg₂ (· - ·) (h q y' y hy σ g) (h' q y' y hy σ g)).trans
    (map_sub (LinearMap.rTensor (DescendedBasicLattice c W0) (bcO f φR hφ)) _ _).symm

theorem coefficientChange_compatible_cochainMap {ψR : TwistedWeightCochains c W0 n cc ε ⟶ TwistedWeightCochains c W0 n cc ε}
    {ψA : (letI := imageRingAlgebra f; TwistedWeightCochains (R := (chS f).range) c W0 n cc (epsA f) ⟶ TwistedWeightCochains (R := (chS f).range) c W0 n cc (epsA f))}
    (h : letI := imageRingAlgebra f
      ∀ y' y, IsCoefficientChange W0 f cc φR hφ ε y' y → IsCoefficientChange W0 f cc φR hφ ε (ArtinGalois.Fam.Rep.fn D ψR y') (ArtinGalois.Fam.Rep.fn D ψA y)) :
    letI := imageRingAlgebra f
    Compat φR hφ ε (cochainMapOfHom D ψR) (cochainMapOfHom D ψA) := by
  intro q y' y hy σ
  exact h _ _ (hy σ)

theorem coefficientChange_compatible_galois (γ : DworkFamily.St.AbsGaloisRat) (hγ' : GalK D γ⁻¹)
    {φ : Rep.res (gK D γ⁻¹ hγ') (TwistedWeightCochains c W0 n cc ε) ⟶ TwistedWeightCochains c W0 n cc ε}
    {φA : (letI := imageRingAlgebra f; Rep.res (gK D γ⁻¹ hγ') (TwistedWeightCochains (R := (chS f).range) c W0 n cc (epsA f)) ⟶
      TwistedWeightCochains (R := (chS f).range) c W0 n cc (epsA f))}
    (h : letI := imageRingAlgebra f
      ∀ y' y, IsCoefficientChange W0 f cc φR hφ ε y' y → IsCoefficientChange W0 f cc φR hφ ε (φ.hom.toLinearMap y') (φA.hom.toLinearMap y)) :
    letI := imageRingAlgebra f
    Compat φR hφ ε (groupCohomology.cochainsMap (gK D γ⁻¹ hγ') φ) (groupCohomology.cochainsMap (gK D γ⁻¹ hγ') φA) := by
  intro q y' y hy σ
  rw [cochains_apply, cochains_apply]
  exact h _ _ (hy _)

theorem map_ringZpow {A : Type} [CommRing A] (φ : A →+* R) {x : A} (hx : IsUnit x) (z : ℤ) :
    φ (ringZPow x z) = ringZPow (φ x) z := by
  obtain ⟨u, rfl⟩ := hx
  unfold ringZPow
  split_ifs
  · exact map_pow φ _ _
  · rw [map_pow, Ring.inverse_unit]
    congr 1
    exact (Ring.inverse_unit (Units.map φ.toMonoidHom u)).symm

theorem compat_uOperator {ψT : PlaceOutsideLevel D n → Fin D.N → (TwistedWeightCochains c W0 n cc ε ⟶ TwistedWeightCochains c W0 n cc ε)}
    {ψU : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} → (TwistedWeightCochains c W0 n cc ε ⟶ TwistedWeightCochains c W0 n cc ε)}
    {ψP ψM : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} → ℕ → (TwistedWeightCochains c W0 n cc ε ⟶ TwistedWeightCochains c W0 n cc ε)}
    {opA : (letI := imageRingAlgebra f; FiniteModelOperatorIndex₂ D n → (TwistedWeightCochains (R := (chS f).range) c W0 n cc (epsA f) ⟶
      TwistedWeightCochains (R := (chS f).range) c W0 n cc (epsA f)))}
    (h : letI := imageRingAlgebra f
      ∀ (x : FiniteModelOperatorIndex₂ D n) y' y, IsCoefficientChange W0 f cc φR hφ ε y' y →
        IsCoefficientChange W0 f cc φR hφ ε (ArtinGalois.Fam.Rep.fn D (opOf ψT ψU ψP ψM x) y') (ArtinGalois.Fam.Rep.fn D (opA x) y)) :
    letI := imageRingAlgebra f
    (∀ j, Compat φR hφ ε (UOperatorOverRing ψU ψP j) (uOperatorChainMaps opA j)) ∧
      ((∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w}, IsUnit ((Ideal.absNorm w.1.asIdeal : ℕ) : (chS f).range)) →
        ∀ k, Compat φR hφ ε (NOperatorOverRing ψP ψM k) (nOperatorChainMaps opA k)) := by
  letI := imageRingAlgebra f
  refine ⟨?_, fun hu => ?_⟩
  · rintro (w | w)
    · exact coefficientChange_compatible_cochainMap φR hφ ε (h (Sum.inr (Sum.inl w)))
    · have hb : B.b + 1 < B.b + 2 := by omega
      simp only [uOperatorChainMaps, UOperatorOverRing, dif_pos hb]
      exact coefficientChange_compatible_cochainMap φR hφ ε (h (Sum.inr (Sum.inr (Sum.inl (w, ⟨B.b + 1, hb⟩)))))
  · rintro (⟨w, i⟩ | ⟨w, i⟩)
    · simp only [nOperatorChainMaps, NOperatorOverRing, dif_pos i.2, Fin.eta]
      exact coefficientChange_compatible_sub φR hφ ε
        (compatible_smul φR hφ ε (coefficientChange_compatible_cochainMap φR hφ ε (h (Sum.inr (Sum.inr (Sum.inl (w, i))))))
          (by rw [map_mul, map_pow, map_neg, map_one, map_ringZpow φR (hu w), map_natCast]))
        (compatible_smul φR hφ ε (coefficientChange_compatible_id φR hφ ε) (by rw [map_mul, map_pow, map_neg, map_one, map_natCast]))
    · have hb : B.b + 1 < B.b + 2 := by omega
      simp only [nOperatorChainMaps, NOperatorOverRing, dif_pos i.2, dif_pos hb, Fin.eta]
      exact coefficientChange_compatible_sub φR hφ ε
        (compatible_smul φR hφ ε (coefficientChange_compatible_cochainMap φR hφ ε (h (Sum.inr (Sum.inr (Sum.inr (w, i))))))
          (by rw [map_mul, map_pow, map_neg, map_one, map_ringZpow φR (hu w), map_natCast]))
        (compatible_smul φR hφ ε (coefficientChange_compatible_cochainMap φR hφ ε (h (Sum.inr (Sum.inr (Sum.inl (w, ⟨B.b + 1, hb⟩))))))
          (by rw [map_natCast]))

end rel
end ArtinGaloisProofs.ModelOperatorsCoeffChange
