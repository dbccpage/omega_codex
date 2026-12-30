import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.ThetaSeries
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Matrix MeasureTheory Complex MvPolynomial
noncomputable section
namespace ArtinGaloisProofs.ThetaPoissonAsymptotics
variable {J : Type} [Fintype J] [DecidableEq J]

abbrev ThetaParameterIndex (J : Type) := Unit ⊕ (J × J) ⊕ (J × J × J)

def pt (r : ℝ) (H : J → J → ℂ) (A : J → J → J → ℂ) : ThetaParameterIndex J → ℂ :=
  Sum.elim (fun _ => (r : ℂ)) (Sum.elim (fun p => H p.1 p.2) (fun p => A p.1 p.2.1 p.2.2))

lemma pt_cont : Continuous fun z : ℝ × (J → J → ℂ) × (J → J → J → ℂ) => pt z.1 z.2.1 z.2.2 := by
  refine continuous_pi fun s => ?_
  rcases s with _ | (p | p)
  · exact continuous_ofReal.comp continuous_fst
  · show Continuous fun z : ℝ × (J → J → ℂ) × (J → J → J → ℂ) => z.2.1 p.1 p.2
    fun_prop
  · show Continuous fun z : ℝ × (J → J → ℂ) × (J → J → J → ℂ) => z.2.2 p.1 p.2.1 p.2.2
    fun_prop

def big (P : MvPolynomial (J ⊕ J) ℂ) : MvPolynomial J (MvPolynomial (ThetaParameterIndex J) ℂ) :=
  aeval (R := ℂ) (Sum.elim
    (fun j => ∑ k, C (X (Sum.inl ()) * X (Sum.inr (Sum.inl (j, k)))) * X k) X) P *
  (Matrix.of fun a j => ∑ k, C (X (Sum.inr (Sum.inr (a, j, k)))) * X k :
    Matrix J J (MvPolynomial J (MvPolynomial (ThetaParameterIndex J) ℂ))).det

lemma eval_big (P : MvPolynomial (J ⊕ J) ℂ) (r : ℝ) (H : J → J → ℂ) (A : J → J → J → ℂ) (v : J → ℂ) :
    eval v (map (eval (pt r H A)) (big P)) =
      eval (Sum.elim (Matrix.of (r • H) *ᵥ v) v) P * (Matrix.of fun i => Matrix.of (A i) *ᵥ v).det := by
  rw [eval_map]
  set φ := eval₂Hom (eval (pt r H A)) v
  change φ (big P) = _
  rw [big, map_mul, RingHom.map_det, aeval_def, hom_eval₂]
  congr 1
  · have e1 : φ.comp (algebraMap ℂ (MvPolynomial J (MvPolynomial (ThetaParameterIndex J) ℂ))) = RingHom.id ℂ := by
      ext c
      rw [RingHom.comp_apply, MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
      simp [φ]
    rw [e1]
    show eval₂ (RingHom.id ℂ) _ P = eval₂ (RingHom.id ℂ) _ P
    congr 1
    funext s
    rcases s with j | j
    · simp [φ, pt, Matrix.mulVec, dotProduct]
    · simp [φ]
  · congr 1
    ext a j
    simp [φ, pt, Matrix.mulVec, dotProduct]

lemma coeff_zero_big [Nonempty J] (P : MvPolynomial (J ⊕ J) ℂ) : coeff 0 (big P) = 0 := by
  rw [← CompatibilityTheory.MvPolynomial.constantCoeff_eq, big, map_mul, RingHom.map_det]
  have : (constantCoeff : MvPolynomial J (MvPolynomial (ThetaParameterIndex J) ℂ) →+* _).mapMatrix
      (Matrix.of fun a j => ∑ k, C (X (Sum.inr (Sum.inr (a, j, k)))) * X k :
        Matrix J J (MvPolynomial J (MvPolynomial (ThetaParameterIndex J) ℂ))) = 0 := by
    ext a j; simp
  rw [this, Matrix.det_zero, mul_zero]

def mo (d : J →₀ ℕ) (v : J → ℂ) : ℂ := ∏ j ∈ d.support, v j ^ d j

lemma eval_sub {Q : MvPolynomial J ℂ} {T : Finset (J →₀ ℕ)} (h : Q.support ⊆ T) (v : J → ℂ) :
    eval v Q = ∑ d ∈ T, coeff d Q * mo d v := by
  rw [eval_eq]
  refine Finset.sum_subset h fun d _ hd => ?_
  rw [notMem_support_iff.1 hd, zero_mul]

lemma expand (P : MvPolynomial (J ⊕ J) ℂ) (r : ℝ) (H : J → J → ℂ) (A : J → J → J → ℂ) (v : J → ℂ) :
    eval (Sum.elim (Matrix.of (r • H) *ᵥ v) v) P * (Matrix.of fun i => Matrix.of (A i) *ᵥ v).det =
      ∑ d ∈ (big P).support, eval (pt r H A) (coeff d (big P)) * mo d v := by
  rw [← eval_big, eval_sub (support_map_subset _ _)]
  simp only [coeff_map]

lemma coeff_cont (Q : MvPolynomial (ThetaParameterIndex J) ℂ) :
    Continuous fun z : ℝ × (J → J → ℂ) × (J → J → J → ℂ) => eval (pt z.1 z.2.1 z.2.2) Q :=
  (continuous_eval Q).comp pt_cont

end ArtinGaloisProofs.ThetaPoissonAsymptotics
