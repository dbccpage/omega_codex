import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.ThetaSeries
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.GindikinIntegralSplit
open ArtinGalois.Z

def PosDefHermitianCone (N : ℕ) : Set (Fin N → Fin N → ℝ) := {y | (hm y).PosDef}

def eR {N : ℕ} (p : Fin N × Fin N) : Fin N → Fin N → ℝ := fun a b => if (a, b) = p then 1 else 0

def tE {N d : ℕ} (ξ : GL (Fin N) ℂ →* Matrix (Fin d) (Fin d) ℂ) (M : Matrix (Fin N) (Fin N) ℂ) (a b : Fin d) : ℂ :=
  if h : M.det ≠ 0 then ξ (GeneralLinearGroup.mkOfDetNeZero M h) a b else 0

def HermitianTangentDet : Prop := ∀ (N : ℕ) (x : Fin N → Fin N → ℝ), (hm x).PosDef →
  (Matrix.of fun p q : Fin N × Fin N => (hm (eR p) * (hm x)⁻¹) q.1 q.2).det = I ^ (N * (N - 1) / 2) * ((hm x).det ^ N)⁻¹

def Sig : Prop := ∀ (N : ℕ), 0 < N → ∀ (k : Fin N → ℤ), StrictAnti k → ∀ (d : ℕ) (ξ : GL (Fin N) ℂ →* Matrix (Fin d) (Fin d) ℂ),
  (∃ ξ' : GL (Fin N) ℂ →* Matrix (Fin d) (Fin d) ℂ, (∀ g, ξ' g = (ξ g⁻¹)ᵀ) ∧ IsHighestWeightRep₂ (fun i => k i + i.val) ξ') →
  ArtinGalois.AutZ.ArchimedeanIntegralFormula → ∃ r : ℝ, ∀ s : ℂ, r < s.re → ∀ x : Fin N → Fin N → ℝ, (hm x).PosDef → ∀ a b : Fin d,
  ∫ y in PosDefHermitianCone N, (((hm y).det.re / (hm x).det.re : ℝ) : ℂ) ^ s * cexp (-(hm y * (hm x)⁻¹).trace) *
    (I ^ (N * (N - 1) / 2) * ((hm x).det ^ N)⁻¹) * ((hm y * (hm x)⁻¹).det ^ (-(N : ℤ)) * tE ξ (hm y * (hm x)⁻¹)⁻¹ a b) =
    if a = b then (2 * Real.pi * I) ^ (N * (N - 1) / 2) * ∏ i, Gamma (s + ((k i : ℤ) : ℂ)) else 0

theorem isHermitian_hermitianMatrix₂ {N : ℕ} (y : Fin N → Fin N → ℝ) : (hm y).IsHermitian := by
  ext a b
  simp only [hm, conjTranspose_apply, of_apply, star_add, star_mul', Complex.star_def, conj_ofReal, conj_I]
  push_cast; ring

theorem continuous_hermitianMatrix (N : ℕ) : Continuous (fun y : Fin N → Fin N → ℝ => hm y) := by
  unfold hm
  refine continuous_pi fun a => continuous_pi fun b => ?_
  simp only [of_apply]
  fun_prop

theorem measurableSet_posDefHermitianCone (N : ℕ) : MeasurableSet (PosDefHermitianCone N) := by
  have h1 : PosDefHermitianCone N = {y | (hm y).PosSemidef} ∩ {y | (hm y).det ≠ 0} := by
    ext y
    simp only [PosDefHermitianCone, Set.mem_setOf_eq, Set.mem_inter_iff]
    constructor
    · intro h; exact ⟨h.posSemidef, h.det_pos.ne'⟩
    · intro h; exact (h.1.posDef_iff_det_ne_zero).2 h.2
  have h2 : {y : Fin N → Fin N → ℝ | (hm y).PosSemidef} = ⋂ v : Fin N → ℂ, {y | 0 ≤ star v ⬝ᵥ (hm y *ᵥ v)} := by
    ext y
    simp only [Set.mem_setOf_eq, Set.mem_iInter, posSemidef_iff_dotProduct_mulVec]
    exact ⟨fun h => h.2, fun h => ⟨isHermitian_hermitianMatrix₂ y, h⟩⟩
  rw [h1, h2]
  refine MeasurableSet.inter (IsClosed.measurableSet (isClosed_iInter fun v => ?_)) (IsOpen.measurableSet ?_)
  · exact isClosed_le continuous_const (by
      have := continuous_hermitianMatrix N
      unfold dotProduct mulVec dotProduct
      fun_prop)
  · exact isOpen_ne_fun (Continuous.matrix_det (continuous_hermitianMatrix N)) continuous_const

theorem cpow_prod {ι : Type} (t : Finset ι) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) (z : ℂ) :
    (((∏ i ∈ t, f i : ℝ)) : ℂ) ^ z = ∏ i ∈ t, ((f i : ℝ) : ℂ) ^ z := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert j t hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, ofReal_mul, mul_cpow_ofReal_nonneg (hf j)
      (Finset.prod_nonneg fun i _ => hf i), ih]

end ArtinGaloisProofs.GindikinIntegralSplit
