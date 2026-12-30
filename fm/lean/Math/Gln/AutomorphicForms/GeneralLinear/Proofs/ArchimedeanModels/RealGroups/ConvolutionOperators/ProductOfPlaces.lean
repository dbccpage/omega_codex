import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.ConvolutionOperators.ListProducts

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConvolutionIntegralFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels

variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n : ℕ}

def fi (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) : RankinSelbergDefinitions.EE k →+* 𝕜 := (Pi.evalRingHom (fun _ : ι => 𝕜) i).comp A.E.toRingHom

theorem placeCoordinate_apply (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) (z : RankinSelbergDefinitions.EE k) : fi A i z = A.E z i := rfl

def MatrixPlaceLinearEquiv (A : UniformInfinitePlaces k 𝕜 ι) : (ι → Mx n 𝕜) ≃ₗ[ℝ] Matrix (Fin n) (Fin n) (RankinSelbergDefinitions.EE k) where
  toFun x := Matrix.of fun a b => A.E.symm (fun i => x i a b)
  invFun m := fun i a b => A.E (m a b) i
  map_add' x y := by
    refine Matrix.ext fun a b => ?_
    show A.E.symm ((fun i => x i a b) + (fun i => y i a b)) = A.E.symm _ + A.E.symm _
    rw [map_add]
  map_smul' c x := by
    refine Matrix.ext fun a b => ?_
    show A.E.symm (c • (fun i => x i a b)) = c • A.E.symm (fun i => x i a b)
    exact map_real_smul A.E.symm A.conti c _
  left_inv x := by funext i a b; simp
  right_inv m := by
    refine Matrix.ext fun a b => ?_
    show A.E.symm (fun i => A.E (m a b) i) = m a b
    exact A.E.symm_apply_apply _

def L (A : UniformInfinitePlaces k 𝕜 ι) : (ι → Mx n 𝕜) ≃L[ℝ] Matrix (Fin n) (Fin n) (RankinSelbergDefinitions.EE k) := (MatrixPlaceLinearEquiv A).toContinuousLinearEquiv

theorem L_apply (A : UniformInfinitePlaces k 𝕜 ι) (x : ι → Mx n 𝕜) (a b : Fin n) : L A x a b = A.E.symm (fun i => x i a b) := rfl

theorem map_L (A : UniformInfinitePlaces k 𝕜 ι) (x : ι → Mx n 𝕜) (i : ι) : (L A x).map (fi A i) = of (x i) := by
  refine Matrix.ext fun a b => ?_
  simp [L_apply, placeCoordinate_apply]

theorem det_L (A : UniformInfinitePlaces k 𝕜 ι) (x : ι → Mx n 𝕜) (i : ι) : A.E (L A x).det i = (of (x i)).det := by
  rw [← placeCoordinate_apply, RingHom.map_det, RingHom.mapMatrix_apply, map_L]

theorem unit_L (A : UniformInfinitePlaces k 𝕜 ι) (x : ι → Mx n 𝕜) : IsUnit (L A x) ↔ ∀ i, IsUnit (of (x i)) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  simp_rw [Matrix.isUnit_iff_isUnit_det, ← det_L A x]
  rw [← Pi.isUnit_iff]
  exact (MulEquiv.isUnit_map A.E).symm

theorem inj (A : UniformInfinitePlaces k 𝕜 ι) (m m' : Matrix (Fin n) (Fin n) (RankinSelbergDefinitions.EE k)) (h : ∀ i, m.map (fi A i) = m'.map (fi A i)) : m = m' := by
  refine Matrix.ext fun a b => A.E.injective (funext fun i => ?_)
  exact congrFun (congrFun (h i) a) b

theorem gj (A : UniformInfinitePlaces k 𝕜 ι) (i i0 : ι) (y : GL (Fin n) 𝕜) : GeneralLinearGroup.map (fi A i0) (A.infinitePlaceEmbedding₃ i y) = if i = i0 then y else 1 := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  show fi A i0 ((1 : Matrix (Fin n) (Fin n) (RankinSelbergDefinitions.EE k)) a b + A.E.symm (Pi.single i ((y.val - 1) a b))) = _
  rw [map_add, placeCoordinate_apply, placeCoordinate_apply, A.E.apply_symm_apply]
  have h1 : A.E ((1 : Matrix (Fin n) (Fin n) (RankinSelbergDefinitions.EE k)) a b) i0 = (1 : Matrix (Fin n) (Fin n) 𝕜) a b := by
    by_cases hab : a = b
    · subst hab; simp
    · simp [Matrix.one_apply_ne hab]
  rw [h1]
  by_cases h : i = i0
  · subst h; simp
  · have h' : i0 ≠ i := fun e => h e.symm
    simp [h, Pi.single_apply, h']

theorem prodL (A : UniformInfinitePlaces k 𝕜 ι) (x : ι → Mx n 𝕜) (h : ∀ i, IsUnit (of (x i))) (hL : IsUnit (L A x)) :
    ((Finset.univ : Finset ι).toList.map fun i => A.infinitePlaceEmbedding₃ i (h i).unit).prod = hL.unit := by
  refine Units.ext (inj A _ _ fun i0 => ?_)
  have e1 : GeneralLinearGroup.map (fi A i0) ((Finset.univ : Finset ι).toList.map fun i => A.infinitePlaceEmbedding₃ i (h i).unit).prod = (h i0).unit := by
    rw [map_list_prod, List.map_map]
    have : (GeneralLinearGroup.map (fi A i0) ∘ fun i => A.infinitePlaceEmbedding₃ i (h i).unit) = fun i => if i = i0 then (h i0).unit else 1 := by
      funext i
      simp only [Function.comp, gj]
      by_cases hi : i = i0
      · subst hi; simp
      · simp [hi]
    rw [this, prod_ite _ _ _ (Finset.nodup_toList _)]
    simp
  have e2 := congrArg Units.val e1
  rw [IsUnit.unit_spec, map_L]
  exact e2

end GeneralLinearForms.Proofs₂.ConvolutionIntegralFormula
