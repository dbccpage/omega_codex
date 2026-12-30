import Mathlib

universe u

namespace Hironaka

variable {R : Type u} [CommRing R] {σ τ : Type u}

noncomputable section

def GraphAlgebra (_f : τ → MvPolynomial σ R) : Type u := MvPolynomial σ R

instance instCommRingGraphAlgebra (f : τ → MvPolynomial σ R) : CommRing (GraphAlgebra f) :=
  inferInstanceAs (CommRing (MvPolynomial σ R))

instance instAlgebraGraphAlgebra (f : τ → MvPolynomial σ R) : Algebra R (GraphAlgebra f) :=
  inferInstanceAs (Algebra R (MvPolynomial σ R))

def graphEquiv (f : τ → MvPolynomial σ R) : MvPolynomial σ R ≃ₐ[R] GraphAlgebra f :=
  AlgEquiv.refl

def graphBaseHom (f : τ → MvPolynomial σ R) : MvPolynomial τ R →ₐ[R] GraphAlgebra f :=
  (graphEquiv f).toAlgHom.comp (MvPolynomial.aeval f)

instance instAlgebraBaseGraphAlgebra (f : τ → MvPolynomial σ R) :
    Algebra (MvPolynomial τ R) (GraphAlgebra f) :=
  (graphBaseHom f).toRingHom.toAlgebra

theorem algebraMap_graphAlgebra (f : τ → MvPolynomial σ R) (p : MvPolynomial τ R) :
    algebraMap (MvPolynomial τ R) (GraphAlgebra f) p = graphEquiv f (MvPolynomial.aeval f p) :=
  rfl

private theorem graphAlgebra_algebraMap_tower (f : τ → MvPolynomial σ R) (r : R) :
    algebraMap R (GraphAlgebra f) r
      = algebraMap (MvPolynomial τ R) (GraphAlgebra f) (algebraMap R (MvPolynomial τ R) r) := by
  rw [algebraMap_graphAlgebra, AlgHom.commutes, AlgEquiv.commutes]

instance instIsScalarTowerGraphAlgebra (f : τ → MvPolynomial σ R) :
    IsScalarTower R (MvPolynomial τ R) (GraphAlgebra f) :=
  IsScalarTower.of_algebraMap_eq (graphAlgebra_algebraMap_tower f)

def graphRel (f : τ → MvPolynomial σ R) (i : τ) : MvPolynomial σ (MvPolynomial τ R) :=
  MvPolynomial.C (MvPolynomial.X i)
    - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) (f i)

abbrev graphIdeal (f : τ → MvPolynomial σ R) : Ideal (MvPolynomial σ (MvPolynomial τ R)) :=
  Ideal.span (Set.range (graphRel f))

def graphEval (f : τ → MvPolynomial σ R) :
    MvPolynomial σ (MvPolynomial τ R) →ₐ[MvPolynomial τ R] GraphAlgebra f :=
  MvPolynomial.aeval (fun i : σ => graphEquiv f (MvPolynomial.X i))

theorem graphEval_X (f : τ → MvPolynomial σ R) (i : σ) :
    graphEval f (MvPolynomial.X i) = graphEquiv f (MvPolynomial.X i) :=
  MvPolynomial.aeval_X _ i

private theorem graphEval_C (f : τ → MvPolynomial σ R) (a : MvPolynomial τ R) :
    graphEval f (MvPolynomial.C a) = graphEquiv f (MvPolynomial.aeval f a) := by
  have h : graphEval f (MvPolynomial.C a)
      = algebraMap (MvPolynomial τ R) (GraphAlgebra f) a := by
    simp [graphEval]
  rw [h, algebraMap_graphAlgebra]

private theorem graphEval_map_C (f : τ → MvPolynomial σ R) (p : MvPolynomial σ R) :
    graphEval f (MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) p)
      = graphEquiv f p := by
  induction p using MvPolynomial.induction_on with
  | C r =>
      simp only [MvPolynomial.map_C, graphEval_C, MvPolynomial.aeval_C,
        MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, MvPolynomial.map_X, hp, graphEval_X]

theorem graphEval_graphRel (f : τ → MvPolynomial σ R) (i : τ) :
    graphEval f (graphRel f i) = 0 := by
  simp only [graphRel, map_sub, graphEval_C, graphEval_map_C, MvPolynomial.aeval_X, sub_self]

theorem graphEval_surjective (f : τ → MvPolynomial σ R) :
    Function.Surjective (graphEval f) := by
  intro x
  refine ⟨MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) ((graphEquiv f).symm x), ?_⟩
  rw [graphEval_map_C, AlgEquiv.apply_symm_apply]

private theorem graph_aeval_val_section (f : τ → MvPolynomial σ R) (x : GraphAlgebra f) :
    graphEval f (MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R)
      ((graphEquiv f).symm x)) = x := by
  rw [graphEval_map_C, AlgEquiv.apply_symm_apply]

private def graphProj (f : τ → MvPolynomial σ R) :
    MvPolynomial σ (MvPolynomial τ R) →+* MvPolynomial σ R :=
  MvPolynomial.eval₂Hom
    ((MvPolynomial.aeval f : MvPolynomial τ R →ₐ[R] MvPolynomial σ R).toRingHom)
    MvPolynomial.X

private theorem graphProj_C (f : τ → MvPolynomial σ R) (a : MvPolynomial τ R) :
    graphProj f (MvPolynomial.C a) = MvPolynomial.aeval f a := by
  simp [graphProj]

private theorem graphProj_X (f : τ → MvPolynomial σ R) (i : σ) :
    graphProj f (MvPolynomial.X i) = MvPolynomial.X i := by
  simp [graphProj]

private theorem graphEval_eq (f : τ → MvPolynomial σ R)
    (p : MvPolynomial σ (MvPolynomial τ R)) :
    graphEval f p = graphEquiv f (graphProj f p) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [graphEval_C, graphProj_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X q i hq => simp only [map_mul, hq, graphEval_X, graphProj_X]

private theorem graph_C_sub_map_mem (f : τ → MvPolynomial σ R) (a : MvPolynomial τ R) :
    MvPolynomial.C a - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R)
      (MvPolynomial.aeval f a) ∈ graphIdeal f := by
  induction a using MvPolynomial.induction_on with
  | C r =>
      have key : (MvPolynomial.C (MvPolynomial.C r : MvPolynomial τ R) :
            MvPolynomial σ (MvPolynomial τ R))
          - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R)
            (MvPolynomial.aeval f (MvPolynomial.C r : MvPolynomial τ R)) = 0 := by
        simp [MvPolynomial.algebraMap_eq]
      rw [key]
      exact Ideal.zero_mem _
  | add p q hp hq =>
      have key : (MvPolynomial.C (p + q) : MvPolynomial σ (MvPolynomial τ R))
          - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R)
            (MvPolynomial.aeval f (p + q))
          = (MvPolynomial.C p - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R)
              (MvPolynomial.aeval f p))
            + (MvPolynomial.C q - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R)
              (MvPolynomial.aeval f q)) := by
        simp only [map_add]
        ring
      rw [key]
      exact Ideal.add_mem _ hp hq
  | mul_X p j hp =>
      have hrel : graphRel f j ∈ graphIdeal f := Ideal.subset_span ⟨j, rfl⟩
      have key : (MvPolynomial.C (p * MvPolynomial.X j) : MvPolynomial σ (MvPolynomial τ R))
          - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R)
            (MvPolynomial.aeval f (p * MvPolynomial.X j))
          = MvPolynomial.C p * graphRel f j
            + (MvPolynomial.C p - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R)
                (MvPolynomial.aeval f p))
              * MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) (f j) := by
        simp only [graphRel, map_mul, MvPolynomial.aeval_X]
        ring
      rw [key]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hrel) (Ideal.mul_mem_right _ _ hp)

private theorem graph_sub_mem (f : τ → MvPolynomial σ R)
    (p : MvPolynomial σ (MvPolynomial τ R)) :
    p - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) (graphProj f p)
      ∈ graphIdeal f := by
  induction p using MvPolynomial.induction_on with
  | C a =>
      rw [graphProj_C]
      exact graph_C_sub_map_mem f a
  | add p q hp hq =>
      have key : p + q
          - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) (graphProj f (p + q))
          = (p - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) (graphProj f p))
            + (q - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R)
                (graphProj f q)) := by
        simp only [map_add]
        ring
      rw [key]
      exact Ideal.add_mem _ hp hq
  | mul_X q i hq =>
      have key : q * MvPolynomial.X i
          - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R)
              (graphProj f (q * MvPolynomial.X i))
          = (q - MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) (graphProj f q))
            * MvPolynomial.X i := by
        simp only [map_mul, graphProj_X, MvPolynomial.map_X]
        ring
      rw [key]
      exact Ideal.mul_mem_right _ _ hq

def graphGenerators (f : τ → MvPolynomial σ R) :
    Algebra.Generators (MvPolynomial τ R) (GraphAlgebra f) σ where
  val := fun i => graphEquiv f (MvPolynomial.X i)
  σ' := fun x =>
    MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) ((graphEquiv f).symm x)
  aeval_val_σ' := graph_aeval_val_section f

private theorem graph_mem_ker_iff (f : τ → MvPolynomial σ R)
    (p : MvPolynomial σ (MvPolynomial τ R)) :
    p ∈ (graphGenerators f).ker ↔ graphEval f p = 0 := Iff.rfl

private theorem graph_span_range_eq_ker (f : τ → MvPolynomial σ R) :
    Ideal.span (Set.range (graphRel f)) = (graphGenerators f).ker := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro x ⟨i, rfl⟩
    simp only [SetLike.mem_coe]
    exact (graph_mem_ker_iff f _).2 (graphEval_graphRel f i)
  · intro p hp
    have hp' : graphEval f p = 0 := (graph_mem_ker_iff f p).1 hp
    have h0 : graphProj f p = 0 := by
      have h1 := graphEval_eq f p
      rw [hp'] at h1
      have h2 : graphEquiv f (graphProj f p) = graphEquiv f 0 := by
        rw [← h1, map_zero]
      exact (graphEquiv f).injective h2
    have hmem := graph_sub_mem f p
    rwa [h0, map_zero, sub_zero] at hmem

def graphPresentation (f : τ → MvPolynomial σ R) :
    Algebra.Presentation (MvPolynomial τ R) (GraphAlgebra f) σ τ where
  toGenerators := graphGenerators f
  relation := graphRel f
  span_range_relation_eq_ker := graph_span_range_eq_ker f

def graphPreSubmersivePresentation (f : τ → MvPolynomial σ R) (v : τ → σ)
    (hv : Function.Injective v) :
    Algebra.PreSubmersivePresentation (MvPolynomial τ R) (GraphAlgebra f) σ τ where
  toPresentation := graphPresentation f
  map := v
  map_inj := hv

@[simp] theorem graphPreSubmersivePresentation_relation (f : τ → MvPolynomial σ R) (v : τ → σ)
    (hv : Function.Injective v) :
    (graphPreSubmersivePresentation f v hv).relation = graphRel f :=
  rfl

@[simp] theorem graphPreSubmersivePresentation_map (f : τ → MvPolynomial σ R) (v : τ → σ)
    (hv : Function.Injective v) :
    (graphPreSubmersivePresentation f v hv).map = v :=
  rfl

def minorMatrix (f : τ → MvPolynomial σ R) (v : τ → σ) : Matrix τ τ (MvPolynomial σ R) :=
  Matrix.of fun i j => MvPolynomial.pderiv (v i) (f j)

theorem minorMatrix_apply (f : τ → MvPolynomial σ R) (v : τ → σ) (i j : τ) :
    minorMatrix f v i j = MvPolynomial.pderiv (v i) (f j) :=
  rfl

theorem graphPreSubmersivePresentation_jacobiMatrix [Fintype τ] [DecidableEq τ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (hv : Function.Injective v) :
    (graphPreSubmersivePresentation f v hv).jacobiMatrix
      = -((minorMatrix f v).map
          (fun p => MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) p)) := by
  ext i j
  rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
  simp only [graphPreSubmersivePresentation_relation, graphPreSubmersivePresentation_map,
    graphRel, map_sub, MvPolynomial.pderiv_C, MvPolynomial.pderiv_map, zero_sub,
    Matrix.neg_apply, Matrix.map_apply, minorMatrix_apply]

theorem graphPreSubmersivePresentation_jacobian [Fintype τ] [DecidableEq τ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (hv : Function.Injective v) :
    (graphPreSubmersivePresentation f v hv).jacobian
      = (-1 : GraphAlgebra f) ^ Fintype.card τ * graphEquiv f (minorMatrix f v).det := by
  have hmap : ((minorMatrix f v).map
      (fun p => MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) p)).det
      = MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R) (minorMatrix f v).det :=
    (RingHom.map_det (MvPolynomial.map (MvPolynomial.C : R →+* MvPolynomial τ R))
      (minorMatrix f v)).symm
  rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det,
    graphPreSubmersivePresentation_jacobiMatrix, Matrix.det_neg, hmap, map_mul, map_pow,
    map_neg, map_one]
  congr 1
  exact graphEval_map_C f _

theorem isUnit_graphPreSubmersivePresentation_jacobian_iff [Fintype τ] [DecidableEq τ]
    (f : τ → MvPolynomial σ R) (v : τ → σ) (hv : Function.Injective v) :
    IsUnit (graphPreSubmersivePresentation f v hv).jacobian ↔ IsUnit (minorMatrix f v).det := by
  rw [graphPreSubmersivePresentation_jacobian]
  constructor
  · intro h
    have h2 := (isUnit_of_mul_isUnit_right h).map (graphEquiv f).symm
    simpa using h2
  · intro h
    exact (isUnit_one.neg.pow (Fintype.card τ)).mul (h.map (graphEquiv f))

end

end Hironaka
