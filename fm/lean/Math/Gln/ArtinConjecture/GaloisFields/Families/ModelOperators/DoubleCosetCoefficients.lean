import Gln.ArtinConjecture.GaloisFields.Families.ModelOperators.Commutation
import Gln.ArtinConjecture.GaloisFields.Families.LevelSubgroups.LocalElements
import Gln.ArtinConjecture.GaloisFields.LocalFields.CompletionEmbeddings.Uniformizer
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorExistence.FiniteCosets
set_option autoImplicit false
open CategoryTheory Matrix NumberField TensorProduct
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ModelOperatorBaseChange
open ArtinGalois.Fam
open DworkFamily.St (Ql)

attribute [local instance] ArtinGalois.Fam.imageRingAlgebra

variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ}

def dct {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (U : Subgroup (FiniteAdelicGL₁₁ D)) (ρ : Representation R U M)
    (t : FiniteAdelicGL₁₁ D) (Aop : M →ₗ[R] M) (x : FiniteAdelicGL₁₁ D) : M →ₗ[R] M :=
  if h : x * t⁻¹ ∈ U then ρ ⟨_, h⟩ ∘ₗ Aop else 0

section defs
variable (W0 : BasicWeightData D) (cc : ℕ) {R : Type} [CommRing R] [Algebra c.O R]

def actOf (x : FiniteModelOperatorIndex₂ D n) (t : FiniteAdelicGL₁₁ D) (ρ : Representation R (LevelSubgroup D n cc) (MaW D c (DescendedBasicLattice c W0) R))
    (z : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} → MaW D c (DescendedBasicLattice c W0) R →ₗ[R] MaW D c (DescendedBasicLattice c W0) R)
    (mact : FiniteAdelicGL₁₁ D → MaW D c (DescendedBasicLattice c W0) R →ₗ[R] MaW D c (DescendedBasicLattice c W0) R) :
    FiniteAdelicGL₁₁ D → MaW D c (DescendedBasicLattice c W0) R →ₗ[R] MaW D c (DescendedBasicLattice c W0) R :=
  match x with
  | Sum.inl _ => dct (LevelSubgroup D n cc) ρ t LinearMap.id
  | Sum.inr (Sum.inl w) => dct (LevelSubgroup D n cc) ρ t (z w)
  | Sum.inr (Sum.inr _) => mact

def OpProp (x : FiniteModelOperatorIndex₂ D n) (πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K)
    (ρ : Representation R (LevelSubgroup D n cc) (MaW D c (DescendedBasicLattice c W0) R))
    (z : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} → MaW D c (DescendedBasicLattice c W0) R →ₗ[R] MaW D c (DescendedBasicLattice c W0) R)
    (mact : FiniteAdelicGL₁₁ D → MaW D c (DescendedBasicLattice c W0) R →ₗ[R] MaW D c (DescendedBasicLattice c W0) R)
    (ψ : FuR D (LevelSubgroup D n cc) ρ ⟶ FuR D (LevelSubgroup D n cc) ρ) : Prop :=
  match x with
  | Sum.inl (w, j) => IsTop D (LevelSubgroup D n cc) ρ w.1 (j.val + 1) ψ
  | Sum.inr (Sum.inl w) => IsUpOperator D (LevelSubgroup D n cc) ρ w.1 (πU w) (z w) ψ
  | Sum.inr (Sum.inr (Sum.inl (w, i))) => IsPositiveDiagonalOperator D (LevelSubgroup D n cc) ρ w.1 i.val mact ψ
  | Sum.inr (Sum.inr (Sum.inr (w, i))) => IsShiftedNegativeDiagonalOperator D (LevelSubgroup D n cc) ρ w.1 i.val mact ψ
end defs

def GoodT (x : FiniteModelOperatorIndex₂ D n) (πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K) (t : FiniteAdelicGL₁₁ D) : Prop :=
  match x with
  | Sum.inl (w, j) => ∃ π, IsUnif π ∧ IsLocAt D w.1 (Matrix.diagonal fun k => if k.val < j.val + 1 then π else 1) t
  | Sum.inr (Sum.inl w) => IsLocAt D w.1
      (Matrix.diagonal fun k => if k = lastIndex₂ D then 1 else if Str D w.1 then πU w else (πU w)⁻¹) t
  | Sum.inr (Sum.inr (Sum.inl (w, i))) => ∃ (j : Fin D.r) (e : (D.q j n).adicCompletion D.F →+* w.1.adicCompletion D.K),
      PlaceLiesAbove w.1 (D.q j n) ∧ (∀ x : D.F, e (algebraMap D.F _ x) = baseToCompletion (D := D) w.1 x) ∧
      IsLocAt D w.1 (Matrix.diagonal fun j' : Fin D.N => if j'.val < i.val then
        (if Str D w.1 then e (D.unif j n) else (e (D.unif j n))⁻¹) else 1) t
  | Sum.inr (Sum.inr (Sum.inr (w, i))) => ∃ (j : Fin D.r) (e : (D.q j n).adicCompletion D.F →+* w.1.adicCompletion D.K),
      PlaceLiesAbove w.1 (D.q j n) ∧ (∀ x : D.F, e (algebraMap D.F _ x) = baseToCompletion (D := D) w.1 x) ∧
      IsLocAt D w.1 (Matrix.diagonal fun j' : Fin D.N => if j'.val < B.b + 1 + i.val then
        (if Str D w.1 then e (D.unif j n) else (e (D.unif j n))⁻¹) else 1) t

theorem fits (W0 : BasicWeightData D) (cc : ℕ) {R : Type} [CommRing R] [Algebra c.O R] (x : FiniteModelOperatorIndex₂ D n)
    (πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K) (t : FiniteAdelicGL₁₁ D) (Rs : Finset (FiniteAdelicGL₁₁ D))
    (ρ : Representation R (LevelSubgroup D n cc) (MaW D c (DescendedBasicLattice c W0) R))
    (z : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} → MaW D c (DescendedBasicLattice c W0) R →ₗ[R] MaW D c (DescendedBasicLattice c W0) R)
    (mact : FiniteAdelicGL₁₁ D → MaW D c (DescendedBasicLattice c W0) R →ₗ[R] MaW D c (DescendedBasicLattice c W0) R)
    (ψ : FuR D (LevelSubgroup D n cc) ρ ⟶ FuR D (LevelSubgroup D n cc) ρ)
    (hG : GoodT x πU t) (hR : IsReps D (LevelSubgroup D n cc) t Rs) (hU : ∀ y ∈ Rs, y * t⁻¹ ∈ LevelSubgroup D n cc)
    (hψ : OpProp W0 cc x πU ρ z mact ψ) :
    ∀ F g, (Rep.fn D ψ F).1 g = ∑ y ∈ Rs, actOf W0 cc x t ρ z mact y (F.1 (g * y)) := by
  rcases x with ⟨w, j⟩ | w | ⟨w, i⟩ | ⟨w, i⟩
  · obtain ⟨π, hπ, ht⟩ := hG
    exact hψ π hπ t ht Rs hR hU
  · exact hψ.2 t hG Rs hR hU
  · obtain ⟨j, e, hov, he, ht⟩ := hG
    exact hψ.2 n j hov e he t ht Rs hR
  · obtain ⟨j, e, hov, he, ht⟩ := hG
    exact hψ.2 n j hov e he t ht Rs hR

theorem goodEx (πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K) (hπU : ∀ w, IsUnif (D := D) (πU w))
    (x : FiniteModelOperatorIndex₂ D n) : ∃ t, GoodT x πU t := by
  rcases x with ⟨w, j⟩ | w | ⟨w, i⟩ | ⟨w, i⟩
  · obtain ⟨π, hπ⟩ := ArtinGaloisProofs.DoubleCosetLeftReps.exists_unif w.1
    have he : ∀ k : Fin D.N, (if k.val < j.val + 1 then π else 1) ≠ 0 := fun k => by
      split_ifs
      · exact ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne hπ
      · exact one_ne_zero
    obtain ⟨t, ht⟩ := ArtinGalois.Fam.locEx_holds B D w.1 (ArtinGaloisProofs.DoubleCosetLeftReps.dg _ he)
    exact ⟨t, π, hπ, ht⟩
  · have he : ∀ k : Fin D.N, (if k = lastIndex₂ D then 1 else if Str D w.1 then πU w else (πU w)⁻¹) ≠ 0 := fun k => by
      split_ifs
      · exact one_ne_zero
      · exact ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne (hπU w)
      · exact inv_ne_zero (ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne (hπU w))
    obtain ⟨t, ht⟩ := ArtinGalois.Fam.locEx_holds B D w.1 (ArtinGaloisProofs.DoubleCosetLeftReps.dg _ he)
    exact ⟨t, ht⟩
  all_goals
    obtain ⟨v, hv, hov⟩ := w.2
    unfold Datum.AuxiliaryPlaceSet₂ at hv
    split at hv
    · exact hv.elim
    obtain ⟨j, rfl⟩ := hv
    obtain ⟨e, hee⟩ := (ArtinGalois.Fam.eUnif_holds B D j n w.1 hov).1
    have hu : D.unif j n ≠ 0 := fun h0 => by
      have := D.hunif j n
      rw [h0, map_zero] at this
      exact WithZero.exp_ne_zero this.symm
    have he0 : e (D.unif j n) ≠ 0 := (map_ne_zero e).2 hu
    refine ⟨_, ⟨j, e, hov, hee, (ArtinGalois.Fam.locEx_holds B D w.1 (ArtinGaloisProofs.DoubleCosetLeftReps.dg _ fun k => ?_)).choose_spec⟩⟩
    split_ifs
    · exact he0
    · exact inv_ne_zero he0
    · exact one_ne_zero

section bc
variable (W0 : BasicWeightData D) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (cc : ℕ) {R : Type} [CommRing R] [Algebra c.O R]
  (φR : (chS f).range →+* R)
  (hφ : ∀ o : c.O, φR ((chS f).rangeRestrict (algebraMap c.O (LevelWeightDiamondAlgebra D c n) o)) = algebraMap c.O R o)

theorem coefficientChangeMap_dct (ρA : Representation (chS f).range (LevelSubgroup D n cc) (MaW D c (DescendedBasicLattice c W0) (chS f).range))
    (ρR : Representation R (LevelSubgroup D n cc) (MaW D c (DescendedBasicLattice c W0) R))
    (hρ : ∀ u X, coefficientChangeMap₂ W0 f φR hφ (ρA u X) = ρR u (coefficientChangeMap₂ W0 f φR hφ X))
    (AA : MaW D c (DescendedBasicLattice c W0) (chS f).range →ₗ[(chS f).range] MaW D c (DescendedBasicLattice c W0) (chS f).range)
    (AR : MaW D c (DescendedBasicLattice c W0) R →ₗ[R] MaW D c (DescendedBasicLattice c W0) R)
    (hA : ∀ X, coefficientChangeMap₂ W0 f φR hφ (AA X) = AR (coefficientChangeMap₂ W0 f φR hφ X)) (t x : FiniteAdelicGL₁₁ D) (X : MaW D c (DescendedBasicLattice c W0) (chS f).range) :
    coefficientChangeMap₂ W0 f φR hφ (dct (LevelSubgroup D n cc) ρA t AA x X) = dct (LevelSubgroup D n cc) ρR t AR x (coefficientChangeMap₂ W0 f φR hφ X) := by
  unfold dct
  split_ifs with h
  · simp only [LinearMap.comp_apply]
    rw [hρ, hA]
  · rw [LinearMap.zero_apply, LinearMap.zero_apply, coefficientChangeMap_zero₂]

theorem coefficientChangeMap_actOf (x : FiniteModelOperatorIndex₂ D n) (t : FiniteAdelicGL₁₁ D)
    (ρA : Representation (chS f).range (LevelSubgroup D n cc) (MaW D c (DescendedBasicLattice c W0) (chS f).range))
    (ρR : Representation R (LevelSubgroup D n cc) (MaW D c (DescendedBasicLattice c W0) R))
    (hρ : ∀ u X, coefficientChangeMap₂ W0 f φR hφ (ρA u X) = ρR u (coefficientChangeMap₂ W0 f φR hφ X))
    (zA : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} → MaW D c (DescendedBasicLattice c W0) (chS f).range →ₗ[(chS f).range] MaW D c (DescendedBasicLattice c W0) (chS f).range)
    (zR : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} → MaW D c (DescendedBasicLattice c W0) R →ₗ[R] MaW D c (DescendedBasicLattice c W0) R)
    (hz : ∀ w X, coefficientChangeMap₂ W0 f φR hφ (zA w X) = zR w (coefficientChangeMap₂ W0 f φR hφ X))
    (mA : FiniteAdelicGL₁₁ D → MaW D c (DescendedBasicLattice c W0) (chS f).range →ₗ[(chS f).range] MaW D c (DescendedBasicLattice c W0) (chS f).range)
    (mR : FiniteAdelicGL₁₁ D → MaW D c (DescendedBasicLattice c W0) R →ₗ[R] MaW D c (DescendedBasicLattice c W0) R)
    (hm : ∀ y X, coefficientChangeMap₂ W0 f φR hφ (mA y X) = mR y (coefficientChangeMap₂ W0 f φR hφ X)) (y : FiniteAdelicGL₁₁ D) (X : MaW D c (DescendedBasicLattice c W0) (chS f).range) :
    coefficientChangeMap₂ W0 f φR hφ (actOf W0 cc x t ρA zA mA y X) = actOf W0 cc x t ρR zR mR y (coefficientChangeMap₂ W0 f φR hφ X) := by
  rcases x with ⟨w, j⟩ | w | ⟨w, i⟩ | ⟨w, i⟩
  · exact coefficientChangeMap_dct W0 f cc φR hφ ρA ρR hρ _ _ (fun _ => rfl) t y X
  · exact coefficientChangeMap_dct W0 f cc φR hφ ρA ρR hρ _ _ (hz w) t y X
  · exact hm y X
  · exact hm y X

theorem coefficientChangeMap_zRg (w : RamanujanSelberg.Pl D.K) (π : w.adicCompletion D.K) (X : MaW D c (DescendedBasicLattice c W0) (chS f).range) :
    coefficientChangeMap₂ W0 f φR hφ (zRg D c W0 (chS f).range w π X) = zRg D c W0 R w π (coefficientChangeMap₂ W0 f φR hφ X) := by
  unfold zRg
  split_ifs with h
  · exact coefficientChangeMap_scAct W0 f φR hφ _ _ X
  · rw [LinearMap.zero_apply, LinearMap.zero_apply, coefficientChangeMap_zero₂]

def modelMonoidActionOverRange (x : FiniteAdelicGL₁₁ D) : MaW D c (DescendedBasicLattice c W0) (chS f).range →ₗ[(chS f).range] MaW D c (DescendedBasicLattice c W0) (chS f).range :=
  (chS f).rangeRestrict (monoidActionScalar D c n x) • scAct D (DescendedBasicLattice c W0) (chS f).range 1 (pPart D x)

theorem coefficientChangeMap_modelMonoidActionOverRange (mact : FiniteAdelicGL₁₁ D → MaW D c (DescendedBasicLattice c W0) R →ₗ[R] MaW D c (DescendedBasicLattice c W0) R)
    (hm : ∀ x, mact x = φR ((chS f).rangeRestrict (monoidActionScalar D c n x)) • scAct D (DescendedBasicLattice c W0) R 1 (pPart D x))
    (x : FiniteAdelicGL₁₁ D) (X : MaW D c (DescendedBasicLattice c W0) (chS f).range) :
    coefficientChangeMap₂ W0 f φR hφ (modelMonoidActionOverRange W0 f x X) = mact x (coefficientChangeMap₂ W0 f φR hφ X) := by
  rw [hm]
  simp only [modelMonoidActionOverRange, LinearMap.smul_apply]
  rw [coefficientChangeMap_smul₂, coefficientChangeMap_scAct]
end bc

theorem zMa_eq (W0 : BasicWeightData D) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (w : RamanujanSelberg.Pl D.K) (π : w.adicCompletion D.K) :
    normalizedActionOnCoefficients D c W0 n 𝔞 w π = zRg D c W0 (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) w π := rfl

theorem positiveMonoidAction_eq (W0 : BasicWeightData D) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (I : ℕ → Ideal (chS f).range) (m : ℕ) (x : FiniteAdelicGL₁₁ D) :
    positiveMonoidAction D c W0 n (aI f I m) x =
      toLevelQuotient f I m ((chS f).rangeRestrict (monoidActionScalar D c n x)) • scAct D (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ aI f I m) 1 (pPart D x) := by
  rw [phm_rangeRestrict_eq_mk]; rfl

end ArtinGaloisProofs.ModelOperatorBaseChange
