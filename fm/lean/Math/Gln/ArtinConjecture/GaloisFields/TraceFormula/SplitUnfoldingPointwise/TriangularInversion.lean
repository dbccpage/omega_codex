import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalIntegrals.PointwiseUnfolding
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalFunctionalEquation.ZetaIntegral
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitUnfolding
open ArtinGalois.EllipticWhittakerLocal

def triSplit (r : ℕ) : QL.Tri (r + 1) ≃ QL.Tri r ⊕ Fin r where
  toFun q := if h : q.1.2.val = r then .inr ⟨q.1.1.val, by have := Fin.lt_def.1 q.2; omega⟩
    else .inl ⟨(⟨q.1.1.val, by have := Fin.lt_def.1 q.2; have := q.1.2.isLt; omega⟩,
      ⟨q.1.2.val, by have := q.1.2.isLt; omega⟩), Fin.mk_lt_mk.2 (Fin.lt_def.1 q.2)⟩
  invFun p := match p with
    | .inl p => ⟨(Fin.castSucc p.1.1, Fin.castSucc p.1.2), Fin.castSucc_lt_castSucc_iff.2 p.2⟩
    | .inr i => ⟨(Fin.castSucc i, Fin.last r), Fin.castSucc_lt_last i⟩
  left_inv q := by
    by_cases h : q.1.2.val = r
    · simp only [h, ↓reduceDIte]
      apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> simp [h]
    · simp only [h, ↓reduceDIte]
      apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> simp
  right_inv p := by
    rcases p with p | i
    · have : (p.1.2.val) ≠ r := by have := p.1.2.isLt; omega
      simp [this]
    · simp


section inv
variable {K : Type} [Field K]

theorem det_unitriangularMatrix₂ {r : ℕ} (b : QL.Tri r → K) : (QL.uT0 b).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [QL.uT0]
  · intro i j hij
    simp only [QL.uT0, Matrix.of_apply]
    have h1 : i ≠ j := fun h => (lt_irrefl _ (h ▸ hij))
    have h2 : ¬ i < j := fun h => lt_asymm h hij
    simp [h1, h2]

def bL {r : ℕ} (b : QL.Tri (r + 1) → K) : QL.Tri r → K := fun p => b ((triSplit r).symm (.inl p))
def bC {r : ℕ} (b : QL.Tri (r + 1) → K) : Fin r → K := fun i => b ((triSplit r).symm (.inr i))

theorem unitriangularMatrix_castSucc_castSucc₂ {r : ℕ} (b : QL.Tri (r + 1) → K) (i j : Fin r) :
    QL.uT0 b i.castSucc j.castSucc = QL.uT0 (bL b) i j := by
  simp only [QL.uT0, Matrix.of_apply, Fin.castSucc_inj, Fin.castSucc_lt_castSucc_iff, bL]
  split_ifs <;> rfl

theorem unitriangularMatrix_castSucc_last {r : ℕ} (b : QL.Tri (r + 1) → K) (i : Fin r) :
    QL.uT0 b i.castSucc (Fin.last r) = bC b i := by
  simp only [QL.uT0, Matrix.of_apply, bC]
  rw [if_neg (Fin.castSucc_lt_last i).ne, dif_pos (Fin.castSucc_lt_last i)]
  rfl

theorem unitriangularMatrix_last_castSucc {r : ℕ} (b : QL.Tri (r + 1) → K) (j : Fin r) :
    QL.uT0 b (Fin.last r) j.castSucc = 0 := by
  simp only [QL.uT0, Matrix.of_apply]
  rw [if_neg (Fin.castSucc_lt_last j).ne', dif_neg (not_lt.2 (Fin.castSucc_lt_last j).le)]

theorem unitriangularMatrix_last_last {r : ℕ} (b : QL.Tri (r + 1) → K) : QL.uT0 b (Fin.last r) (Fin.last r) = 1 := by
  simp [QL.uT0]

def invM {r : ℕ} (b : QL.Tri (r + 1) → K) : Matrix (Fin (r + 1)) (Fin (r + 1)) K := Matrix.of fun i j =>
  Fin.lastCases (if j = Fin.last r then 1 else 0)
    (fun i' => Fin.lastCases (-((QL.uT0 (bL b))⁻¹ *ᵥ bC b) i') (fun j' => (QL.uT0 (bL b))⁻¹ i' j') j) i

theorem unitriangularMatrix_inv_eq {r : ℕ} (b : QL.Tri (r + 1) → K) : (QL.uT0 b)⁻¹ = invM b := by
  have hu : QL.uT0 (bL b) * (QL.uT0 (bL b))⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (by rw [det_unitriangularMatrix₂]; exact isUnit_one)
  apply Matrix.inv_eq_right_inv
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun i' => ?_) i
  · simp only [unitriangularMatrix_last_castSucc, zero_mul, Finset.sum_const_zero, unitriangularMatrix_last_last, one_mul, zero_add, invM, Matrix.of_apply,
      Fin.lastCases_last, Matrix.one_apply]
    split_ifs <;> simp_all
  · refine Fin.lastCases ?_ (fun j' => ?_) j
    · simp only [unitriangularMatrix_castSucc_castSucc₂, unitriangularMatrix_castSucc_last, invM, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last,
        Matrix.one_apply, (Fin.castSucc_lt_last i').ne, if_false]
      have h2 : ∑ x, QL.uT0 (bL b) i' x * ((QL.uT0 (bL b))⁻¹ *ᵥ bC b) x = bC b i' :=
        congrFun (show QL.uT0 (bL b) *ᵥ ((QL.uT0 (bL b))⁻¹ *ᵥ bC b) = bC b by
          rw [Matrix.mulVec_mulVec, hu, Matrix.one_mulVec]) i'
      simp only [mul_neg, Finset.sum_neg_distrib, h2]
      simp
    · simp only [unitriangularMatrix_castSucc_castSucc₂, unitriangularMatrix_castSucc_last, invM, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last,
        (Fin.castSucc_lt_last j').ne, if_false, mul_zero, add_zero, Matrix.one_apply, Fin.castSucc_inj]
      have := congrFun (congrFun hu i') j'
      rw [Matrix.mul_apply, Matrix.one_apply] at this
      exact this

end inv

section mp
variable {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x)

def triInv (r : ℕ) (b : QL.Tri r → x.K) : QL.Tri r → x.K := fun q => (QL.uT0 b)⁻¹ q.1.1 q.1.2

theorem continuous_unitriangularMatrix (r : ℕ) : Continuous fun b : QL.Tri r → x.K => QL.uT0 b := by
  refine continuous_matrix fun i j => ?_
  simp only [QL.uT0, Matrix.of_apply]
  split_ifs <;> fun_prop

theorem continuous_unitriangularMatrix_inv (r : ℕ) : Continuous fun b : QL.Tri r → x.K => (QL.uT0 b)⁻¹ := by
  have e : (fun b : QL.Tri r → x.K => (QL.uT0 b)⁻¹) = fun b => (QL.uT0 b).adjugate := funext fun b => by
    simp [Matrix.inv_def, det_unitriangularMatrix₂]
  rw [e]
  exact (continuous_unitriangularMatrix r).matrix_adjugate

def splitE (r : ℕ) : (QL.Tri (r + 1) → x.K) ≃ᵐ (QL.Tri r → x.K) × (Fin r → x.K) :=
  (MeasurableEquiv.piCongrLeft (fun _ => x.K) (triSplit r)).trans (MeasurableEquiv.sumPiEquivProdPi fun _ => x.K)

theorem splitE_apply (r : ℕ) (b : QL.Tri (r + 1) → x.K) : splitE r b = (bL b, bC b) := by
  refine Prod.ext (funext fun p => ?_) (funext fun p => ?_)
  · show (Equiv.piCongrLeft (fun _ => x.K) (triSplit r) b) (Sum.inl p) = _
    rw [Equiv.piCongrLeft_apply_eq_cast, cast_eq]; rfl
  · show (Equiv.piCongrLeft (fun _ => x.K) (triSplit r) b) (Sum.inr p) = _
    rw [Equiv.piCongrLeft_apply_eq_cast, cast_eq]; rfl

theorem splitE_mp (r : ℕ) : MeasurePreserving (splitE (x := x) r) (Measure.pi fun _ => D.dx)
    ((Measure.pi fun _ => D.dx).prod (Measure.pi fun _ => D.dx)) := by
  have := D.haar
  exact (measurePreserving_sumPiEquivProdPi (fun _ : QL.Tri r ⊕ Fin r => D.dx)).comp
    (measurePreserving_piCongrLeft (fun _ : QL.Tri r ⊕ Fin r => D.dx) (triSplit r))

theorem fib_map (r : ℕ) (b : QL.Tri r → x.K) :
    (Measure.pi fun _ : Fin r => D.dx).map (fun v => -((QL.uT0 b)⁻¹ *ᵥ v)) = Measure.pi fun _ => D.dx := by
  let A : Matrix (Fin r) (Fin r) x.K := -((QL.uT0 b)⁻¹)ᵀ
  have hA : A.det ≠ 0 := by
    simp only [A, Matrix.det_neg, Matrix.det_transpose, Matrix.det_nonsing_inv, det_unitriangularMatrix₂, Ring.inverse_one,
      mul_one, Fintype.card_fin]
    exact pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)
  have hd : ‖A.det‖ = 1 := by
    simp only [A, Matrix.det_neg, Matrix.det_transpose, Matrix.det_nonsing_inv, det_unitriangularMatrix₂, Ring.inverse_one,
      mul_one, Fintype.card_fin, norm_pow, norm_neg, norm_one, one_pow]
  have e : (fun v : Fin r → x.K => -((QL.uT0 b)⁻¹ *ᵥ v)) = fun v => v ᵥ* (Matrix.GeneralLinearGroup.mkOfDetNeZero A hA).val := by
    funext v
    simp [A, Matrix.vecMul_neg, Matrix.vecMul_transpose]
  rw [e]
  have := ArtinGaloisProofs.LocalRankinSelbergIntegrals.map_vecMul_idx D (Matrix.GeneralLinearGroup.mkOfDetNeZero A hA)
  simp only [ArtinGaloisProofs.WhittakerUnipotentIntegral₂.mu] at this
  rw [this]
  simp [Matrix.GeneralLinearGroup.mkOfDetNeZero, hd]

theorem triInv_succ (r : ℕ) (b : QL.Tri (r + 1) → x.K) :
    splitE r (triInv (r + 1) b) = (triInv r (bL b), -((QL.uT0 (bL b))⁻¹ *ᵥ bC b)) := by
  rw [splitE_apply]
  refine Prod.ext ?_ ?_
  · funext p
    simp only [bL, triInv, unitriangularMatrix_inv_eq, invM, Matrix.of_apply, triSplit, Equiv.coe_fn_symm_mk, Fin.lastCases_castSucc]
  · funext i
    simp only [bC, triInv, unitriangularMatrix_inv_eq, invM, Matrix.of_apply, triSplit, Equiv.coe_fn_symm_mk, Fin.lastCases_castSucc,
      Fin.lastCases_last]
    rfl

theorem triInv_mp : ∀ r : ℕ, MeasurePreserving (triInv (x := x) r) (Measure.pi fun _ => D.dx) (Measure.pi fun _ => D.dx)
  | 0 => by
    have e : triInv (x := x) 0 = id := funext fun b => funext fun q => q.1.1.elim0
    rw [e]; exact MeasurePreserving.id _
  | r + 1 => by
    have := D.haar
    have ih := triInv_mp r
    have hF : MeasurePreserving (fun p : (QL.Tri r → x.K) × (Fin r → x.K) => (triInv r p.1, -((QL.uT0 p.1)⁻¹ *ᵥ p.2)))
        ((Measure.pi fun _ => D.dx).prod (Measure.pi fun _ => D.dx)) ((Measure.pi fun _ => D.dx).prod (Measure.pi fun _ => D.dx)) :=
      ih.skew_product (g := fun b v => -((QL.uT0 b)⁻¹ *ᵥ v))
        ((((continuous_unitriangularMatrix_inv r).comp continuous_fst).matrix_mulVec continuous_snd).neg.measurable)
        (Filter.Eventually.of_forall fun b => fib_map D r b)
    have h3 := ((splitE_mp D r).symm (splitE r)).comp (hF.comp (splitE_mp D r))
    convert h3 using 1
    funext b
    simp only [Function.comp]
    rw [splitE_apply]
    dsimp only
    rw [← triInv_succ, MeasurableEquiv.symm_apply_apply]

end mp

end ArtinGaloisProofs.SplitUnfolding
