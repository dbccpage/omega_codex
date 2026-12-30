import Gln.ArtinConjecture.GaloisFields.RealGroups.KTypeHighestWeight.CompactSubmonoid
import Gln.ArtinConjecture.GaloisFields.RealGroups.KTypeHighestWeight.UnitaryMaschke
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.KTypeHighestWeight
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam
variable {B : Base} (D : Datum B)

abbrev MatrixUnitIndex : Type := (D.K →+* ℂ) × Fin D.N × Fin D.N

def matrixUnitCoordinate (i : MatrixUnitIndex D) : Module.Dual ℂ (ComplexLieAlgebraCoordinates D) where
  toFun X := X i.1 i.2.1 i.2.2
  map_add' X Y := rfl
  map_smul' c X := rfl

def bv (i : MatrixUnitIndex D) : ComplexLieAlgebraCoordinates D := fun ι => if ι = i.1 then Matrix.single i.2.1 i.2.2 (1 : ℂ) else 0

theorem matrixCoordinate_apply (i : MatrixUnitIndex D) (X : ComplexLieAlgebraCoordinates D) : matrixUnitCoordinate D i X = X i.1 i.2.1 i.2.2 := rfl

theorem bv_apply_eq_ite (i : MatrixUnitIndex D) (ι : D.K →+* ℂ) (a c : Fin D.N) :
    bv D i ι a c = if i = (ι, a, c) then 1 else 0 := by
  obtain ⟨ι', a', c'⟩ := i
  simp only [bv]
  by_cases h : ι = ι'
  · subst h; simp [Matrix.single_apply, eq_comm]
  · simp [h, Ne.symm h]

theorem expand (X : ComplexLieAlgebraCoordinates D) : X = ∑ i, matrixUnitCoordinate D i X • bv D i := by
  funext ι; ext a c
  rw [Finset.sum_apply, Matrix.sum_apply, Fintype.sum_eq_single (ι, a, c)]
  · simp [bv_apply_eq_ite, matrixCoordinate_apply]
  · intro i hi
    simp [bv_apply_eq_ite, hi]

theorem adjointAction_apply₃ (k : (D.K →+* ℂ) → GL (Fin D.N) ℂ) (X : ComplexLieAlgebraCoordinates D) (ι : D.K →+* ℂ) :
    adL D k X ι = (k ι : Matrix (Fin D.N) (Fin D.N) ℂ) * X ι *
      (((k ι)⁻¹ : GL (Fin D.N) ℂ) : Matrix (Fin D.N) (Fin D.N) ℂ) := rfl

def AdjointMatrixEntry (k : (D.K →+* ℂ) → GL (Fin D.N) ℂ) (i i' : MatrixUnitIndex D) : ℂ := matrixUnitCoordinate D i (adL D k (bv D i'))

theorem crd_adL_eq_sum (k : (D.K →+* ℂ) → GL (Fin D.N) ℂ) (i : MatrixUnitIndex D) (X : ComplexLieAlgebraCoordinates D) :
    matrixUnitCoordinate D i (adL D k X) = ∑ i', AdjointMatrixEntry D k i i' * matrixUnitCoordinate D i' X := by
  conv_lhs => rw [expand D X]
  simp [map_sum, map_smul, AdjointMatrixEntry, mul_comm]

theorem adjointMatrixEntry_eq (k : (D.K →+* ℂ) → GL (Fin D.N) ℂ) (i i' : MatrixUnitIndex D) :
    AdjointMatrixEntry D k i i' = if i.1 = i'.1 then (k i.1 : Matrix (Fin D.N) (Fin D.N) ℂ) i.2.1 i'.2.1 *
      (((k i.1)⁻¹ : GL (Fin D.N) ℂ) : Matrix (Fin D.N) (Fin D.N) ℂ) i'.2.2 i.2.2 else 0 := by
  obtain ⟨ι, a, c⟩ := i
  obtain ⟨ι', a', c'⟩ := i'
  simp only [AdjointMatrixEntry, matrixCoordinate_apply, adjointAction_apply₃, bv]
  by_cases h : ι = ι'
  · subst h; simp [Matrix.mul_apply, Matrix.single_apply, ite_and, ite_mul]
  · simp [h]

end ArtinGaloisProofs.KTypeHighestWeight

namespace ArtinGaloisProofs.KTypeHighestWeight
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam
variable {B : Base} (D : Datum B)

theorem inv_unit {N : ℕ} (g : GL (Fin N) ℂ) (hg : (g : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    ((g⁻¹ : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) = star (g : Matrix (Fin N) (Fin N) ℂ) := by
  rw [Matrix.coe_units_inv]
  exact Matrix.inv_eq_left_inv (Matrix.mem_unitaryGroup_iff'.1 hg)

theorem adjointMatrixEntry_unitary (k : (D.K →+* ℂ) → GL (Fin D.N) ℂ) (hk : InUnitaryCompactSubgroup D k) (i1 i2 : MatrixUnitIndex D) :
    ∑ i, star (AdjointMatrixEntry D k i i1) * AdjointMatrixEntry D k i i2 = if i1 = i2 then 1 else 0 := by
  obtain ⟨ι1, a1, c1⟩ := i1
  obtain ⟨ι2, a2, c2⟩ := i2
  simp only [adjointMatrixEntry_eq]
  rw [Fintype.sum_prod_type]
  by_cases h : ι1 = ι2
  · subst h
    rw [Fintype.sum_eq_single ι1 (fun ι hι => by simp [hι])]
    simp only [if_true]
    rw [inv_unit _ (hk ι1).2, Fintype.sum_prod_type]
    set K : Matrix (Fin D.N) (Fin D.N) ℂ := (k ι1 : Matrix (Fin D.N) (Fin D.N) ℂ)
    have hK : star K * K = 1 := Matrix.mem_unitaryGroup_iff'.1 (hk ι1).2
    have e : ∀ a c, star (K a a1 * star K c1 c) * (K a a2 * star K c2 c) =
        (star (K a a1) * K a a2) * (star (K c c2) * K c c1) := by
      intro a c; simp only [Matrix.star_apply, star_mul', star_star]; ring
    simp only [e, ← Finset.sum_mul_sum]
    have h1 : ∑ a, star (K a a1) * K a a2 = (star K * K) a1 a2 := by simp [Matrix.mul_apply]
    have h2 : ∑ c, star (K c c2) * K c c1 = (star K * K) c2 c1 := by simp [Matrix.mul_apply]
    rw [h1, h2, hK]
    simp only [Matrix.one_apply, Prod.mk.injEq, true_and]
    by_cases ha : a1 = a2 <;> by_cases hc : c1 = c2 <;> simp [ha, hc, eq_comm]
  · have : ((ι1, a1, c1) : MatrixUnitIndex D) ≠ (ι2, a2, c2) := fun e => h (congrArg Prod.fst e)
    rw [if_neg this]
    apply Finset.sum_eq_zero; intro ι _
    apply Finset.sum_eq_zero; intro p _
    by_cases h1 : ι = ι1
    · subst h1; simp [h]
    · simp [h1]

end ArtinGaloisProofs.KTypeHighestWeight

namespace ArtinGaloisProofs.KTypeHighestWeight
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam
open WithLp
variable {B : Base} (D : Datum B)

def AdjointTensorPowerMatrix (m : ℕ) (k : (D.K →+* ℂ) → GL (Fin D.N) ℂ) : Matrix (Fin m → MatrixUnitIndex D) (Fin m → MatrixUnitIndex D) ℂ :=
  Matrix.of fun i r => ∏ l, AdjointMatrixEntry D k (i l) (r l)

theorem conjTranspose_Pm_mul_self (m : ℕ) (k : (D.K →+* ℂ) → GL (Fin D.N) ℂ) (hk : InUnitaryCompactSubgroup D k) :
    (AdjointTensorPowerMatrix D m k).conjTranspose * AdjointTensorPowerMatrix D m k = 1 := by
  ext r s
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, AdjointTensorPowerMatrix, Matrix.of_apply]
  have e : ∀ i : Fin m → MatrixUnitIndex D, star (∏ l, AdjointMatrixEntry D k (i l) (r l)) * ∏ l, AdjointMatrixEntry D k (i l) (s l) =
      ∏ l, (star (AdjointMatrixEntry D k (i l) (r l)) * AdjointMatrixEntry D k (i l) (s l)) := by
    intro i
    rw [Finset.prod_mul_distrib, star_prod]
  simp only [e]
  rw [← Fintype.piFinset_univ, Finset.sum_prod_piFinset Finset.univ
    (fun l a => star (AdjointMatrixEntry D k a (r l)) * AdjointMatrixEntry D k a (s l))]
  simp only [adjointMatrixEntry_unitary D k hk, Finset.prod_boole, Matrix.one_apply, funext_iff]
  simp

def Tm (m : ℕ) (k : (D.K →+* ℂ) → GL (Fin D.N) ℂ) :
    EuclideanSpace ℂ (Fin m → MatrixUnitIndex D) →ₗ[ℂ] EuclideanSpace ℂ (Fin m → MatrixUnitIndex D) :=
  Matrix.toLpLin 2 2 (AdjointTensorPowerMatrix D m k)

theorem inner_Tm_Tm (m : ℕ) (k : (D.K →+* ℂ) → GL (Fin D.N) ℂ) (hk : InUnitaryCompactSubgroup D k) (u v : EuclideanSpace ℂ (Fin m → MatrixUnitIndex D)) :
    inner ℂ (Tm D m k u) (Tm D m k v) = inner ℂ u v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [Tm, Matrix.ofLp_toLpLin, Matrix.toLin'_apply]
  rw [Matrix.star_mulVec, dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, conjTranspose_Pm_mul_self D m k hk,
    Matrix.vecMul_one, dotProduct_comm]

def ExteriorPowerUnitaryModel (m : ℕ) : ⋀[ℂ]^m (ComplexLieAlgebraCoordinates D) →ₗ[ℂ] EuclideanSpace ℂ (Fin m → MatrixUnitIndex D) :=
  (WithLp.linearEquiv 2 ℂ ((Fin m → MatrixUnitIndex D) → ℂ)).symm.toLinearMap ∘ₗ
    LinearMap.pi (fun i => exteriorPower.pairingDual ℂ (ComplexLieAlgebraCoordinates D) m (exteriorPower.ιMulti ℂ m (fun l => matrixUnitCoordinate D (i l))))

theorem exteriorPowerUnitaryModel_apply (m : ℕ) (x : ⋀[ℂ]^m (ComplexLieAlgebraCoordinates D)) (i : Fin m → MatrixUnitIndex D) :
    ofLp (ExteriorPowerUnitaryModel D m x) i = exteriorPower.pairingDual ℂ (ComplexLieAlgebraCoordinates D) m (exteriorPower.ιMulti ℂ m (fun l => matrixUnitCoordinate D (i l))) x := rfl

end ArtinGaloisProofs.KTypeHighestWeight

namespace ArtinGaloisProofs.KTypeHighestWeight
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam
open WithLp
variable {B : Base} (D : Datum B)

theorem det_expand {m : ℕ} {J : Type} [Fintype J] (c : Fin m → J → ℂ) (R : J → Fin m → ℂ) :
    (Matrix.of fun a b => ∑ j, c b j * R j a).det =
      ∑ r : Fin m → J, (∏ b, c b (r b)) * (Matrix.of fun a b => R (r b) a).det := by
  rw [← Matrix.det_transpose]
  have e1 : (Matrix.of fun a b => ∑ j, c b j * R j a).transpose = fun b => ∑ j, c b j • R j := by
    ext b a; simp [Matrix.transpose_apply, Finset.sum_apply]
  have e2 : ∀ r : Fin m → J, (Matrix.of fun a b => R (r b) a).det = Matrix.det (fun b => R (r b)) := by
    intro r; rw [← Matrix.det_transpose]; rfl
  simp only [e2, e1]
  unfold Matrix.det
  have := (Matrix.detRowAlternating (n := Fin m) (R := ℂ)).toMultilinearMap.map_sum (fun b j => c b j • R j)
  simp only [AlternatingMap.coe_multilinearMap] at this
  rw [this]
  congr 1; funext r
  rw [AlternatingMap.map_smul_univ, smul_eq_mul]

theorem Fm_comp_exteriorPower_map_adL (m : ℕ) (k : (D.K →+* ℂ) → GL (Fin D.N) ℂ) :
    ExteriorPowerUnitaryModel D m ∘ₗ exteriorPower.map m (adL D k) = Tm D m k ∘ₗ ExteriorPowerUnitaryModel D m := by
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext; intro v
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, exteriorPower.map_apply_ιMulti]
  apply (WithLp.linearEquiv 2 ℂ ((Fin m → MatrixUnitIndex D) → ℂ)).injective
  funext i
  change ofLp (ExteriorPowerUnitaryModel D m _) i = ofLp (Tm D m k _) i
  simp only [Tm, Matrix.ofLp_toLpLin, Matrix.toLin'_apply, exteriorPowerUnitaryModel_apply,
    exteriorPower.pairingDual_ιMulti_ιMulti, Function.comp_apply, crd_adL_eq_sum, Matrix.mulVec, dotProduct, AdjointTensorPowerMatrix,
    Matrix.of_apply]
  rw [det_expand (fun b j => AdjointMatrixEntry D k (i b) j) (fun j a => matrixUnitCoordinate D j (v a))]

theorem dual_expand (f : Module.Dual ℂ (ComplexLieAlgebraCoordinates D)) : f = ∑ i, f (bv D i) • matrixUnitCoordinate D i := by
  apply LinearMap.ext; intro X
  conv_lhs => rw [expand D X]
  simp [map_sum, mul_comm]

theorem exteriorPowerUnitaryModel_injective (m : ℕ) : Function.Injective (ExteriorPowerUnitaryModel D m) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have h1 : ∀ g : Fin m → Module.Dual ℂ (ComplexLieAlgebraCoordinates D),
      exteriorPower.pairingDual ℂ (ComplexLieAlgebraCoordinates D) m (exteriorPower.ιMulti ℂ m g) x = 0 := by
    intro g
    have eg : g = fun l => ∑ i, g l (bv D i) • matrixUnitCoordinate D i := funext fun l => dual_expand D (g l)
    have := (exteriorPower.ιMulti ℂ m (M := Module.Dual ℂ (ComplexLieAlgebraCoordinates D))).toMultilinearMap.map_sum
      (fun l i => g l (bv D i) • matrixUnitCoordinate D i)
    simp only [AlternatingMap.coe_multilinearMap] at this
    rw [eg, this, map_sum, LinearMap.sum_apply]
    apply Finset.sum_eq_zero; intro r _
    rw [AlternatingMap.map_smul_univ, map_smul, LinearMap.smul_apply, ← exteriorPowerUnitaryModel_apply, hx]
    simp
  let b := Module.finBasis ℂ (ComplexLieAlgebraCoordinates D)
  apply ((b.exteriorPower m).forall_coord_eq_zero_iff).1
  intro s
  rw [exteriorPower.basis_coord]
  exact h1 _

end ArtinGaloisProofs.KTypeHighestWeight

namespace ArtinGaloisProofs.KTypeHighestWeight
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam

theorem maschke : Maschke := by
  intro B D m M hM
  obtain ⟨P, h1, h2, h3⟩ := unit_maschke (G := UnitaryCompactSubmonoid D) (fun k => exteriorPower.map m (adL D k.1)) (ExteriorPowerUnitaryModel D m)
    (exteriorPowerUnitaryModel_injective D m) (fun k => Tm D m k.1)
    (fun k y => by
      have := congrArg (fun L => L y) (Fm_comp_exteriorPower_map_adL D m k.1)
      simpa using this)
    (fun k u v => inner_Tm_Tm D m k.1 k.2 u v) M (fun k y hy => hM k.1 k.2 y hy)
  exact ⟨P, h1, h2, fun k hk => h3 ⟨k, hk⟩⟩

theorem wedgeRaisingMap_of_graph (hG : Graph) : WedgeRaisingMap := wedgeRaisingMap_of_maschke_of_graph maschke hG

end ArtinGaloisProofs.KTypeHighestWeight
