import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.MackeyCoefficient
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerInversion.PeriodFunctional
import Gln.ArtinConjecture.GaloisFields.LFunctions.FlickerIntegrals.WhittakerTransport
set_option autoImplicit false
open MeasureTheory Matrix Filter NumberField
open scoped Topology
noncomputable section
namespace ArtinGaloisProofs.DeepPlaceGluing
open ArtinGalois.EllipticWhittakerLocal
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem det_le (M : Matrix (Fin n) (Fin n) x.K) (h : ∀ i j, ‖M i j‖ ≤ 1) : ‖M.det‖ ≤ 1 := by
  rw [Matrix.det_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun σ _ => ?_
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> rw [h1] <;>
    simp only [Units.neg_smul, one_smul, norm_neg, norm_prod] <;>
    exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => h _ _

theorem inv_int (g : Matrix (Fin n) (Fin n) x.K) (h : IsIntegralUnitDet g) (i j : Fin n) : ‖g⁻¹ i j‖ ≤ 1 := by
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, norm_mul, Ring.inverse_eq_inv', norm_inv, h.2, inv_one, one_mul,
    Matrix.adjugate_apply]
  refine det_le _ fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs with hh
  · rw [Pi.single_apply]; split_ifs <;> simp
  · exact h.1 a b

def cj (t : Fin n → x.Kˣ) (M : Matrix (Fin n) (Fin n) x.K) : Matrix (Fin n) (Fin n) x.K :=
  Matrix.diagonal (fun i => (t i : x.K)) * M * Matrix.diagonal (fun i => ((t i)⁻¹ : x.K))

theorem diagonalConj_apply (t : Fin n → x.Kˣ) (M : Matrix (Fin n) (Fin n) x.K) (i j : Fin n) :
    cj t M i j = (t i : x.K) * M i j * ((t j : x.K))⁻¹ := by
  simp [cj, Matrix.mul_diagonal, Matrix.diagonal_mul]

theorem diagonalConj_mul (t : Fin n → x.Kˣ) (A B : Matrix (Fin n) (Fin n) x.K) : cj t A * cj t B = cj t (A * B) := by
  have h : Matrix.diagonal (fun i => ((t i)⁻¹ : x.K)) * Matrix.diagonal (fun i => (t i : x.K)) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    exact inv_mul_cancel₀ (t i).ne_zero
  unfold cj
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Matrix.diagonal fun i => ((t i)⁻¹ : x.K)), h, Matrix.one_mul]

theorem diagonalConj_one (t : Fin n → x.Kˣ) : cj t (1 : Matrix (Fin n) (Fin n) x.K) = 1 := by
  ext i j
  rw [diagonalConj_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

theorem det_diagonalConj (t : Fin n → x.Kˣ) (M : Matrix (Fin n) (Fin n) x.K) : (cj t M).det = M.det := by
  rw [cj, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal, mul_right_comm,
    ← Finset.prod_mul_distrib, Finset.prod_eq_one fun i _ => mul_inv_cancel₀ (t i).ne_zero, one_mul]

theorem inv_smul_diagonalConj (t : Fin n → x.Kˣ) (z : x.Kˣ) (g : Matrix (Fin n) (Fin n) x.K) (hg : IsIntegralUnitDet g) :
    ((z : x.K) • cj t g)⁻¹ = ((z⁻¹ : x.Kˣ) : x.K) • cj t g⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  have hu : IsUnit g.det := isUnit_iff_ne_zero.2 fun h => by simpa [h] using hg.2
  rw [smul_mul_smul_comm, Units.mul_inv, one_smul, diagonalConj_mul, Matrix.mul_nonsing_inv _ hu, diagonalConj_one]

theorem chain {m : ℕ} (t : Fin (m + 1) → x.Kˣ) (A : ℝ) (hA : 0 ≤ A)
    (h : ∀ (i : Fin (m + 1)) (hi : i.val + 1 < m + 1), ‖(t ⟨i.val + 1, hi⟩ : x.K)‖ ≤ A * ‖(t i : x.K)‖) :
    ∀ (d i : ℕ) (hi : i + d < m + 1), ‖(t ⟨i + d, hi⟩ : x.K)‖ ≤ A ^ d * ‖(t ⟨i, by omega⟩ : x.K)‖ := by
  intro d
  induction d with
  | zero => intro i hi; simp
  | succ d ih =>
    intro i hi
    refine (h ⟨i + d, by omega⟩ (by simpa [add_assoc] using hi)).trans ?_
    rw [pow_succ' A d, mul_assoc]
    exact mul_le_mul_of_nonneg_left (ih i (by omega)) hA

theorem minor_le {m : ℕ} (t : Fin (m + 1) → x.Kˣ) (A : ℝ) (hA : 0 ≤ A)
    (h : ∀ (i : Fin (m + 1)) (hi : i.val + 1 < m + 1), ‖(t ⟨i.val + 1, hi⟩ : x.K)‖ ≤ A * ‖(t i : x.K)‖)
    (z : x.Kˣ) (g : Matrix (Fin (m + 1)) (Fin (m + 1)) x.K) (hg : ∀ i j, ‖g i j‖ ≤ 1) (r : ℕ) (hr : r ≤ m + 1) :
    ‖ArtinGalois.KA.lowMinor ((z : x.K) • cj t g) r hr‖ ≤ ‖(z : x.K)‖ ^ r * (A ^ (m + 1 - r)) ^ r := by
  unfold ArtinGalois.KA.lowMinor
  let R : Fin r → Fin (m + 1) := fun a => ⟨m + 1 - r + a.val, by omega⟩
  let L : Fin r → Fin (m + 1) := fun a => ⟨a.val, by omega⟩
  have e : (Matrix.of fun a b : Fin r => ((z : x.K) • cj t g) (R a) (L b)) =
      Matrix.diagonal (fun a => (z : x.K) * (t (R a) : x.K)) * (Matrix.of fun a b => g (R a) (L b)) *
        Matrix.diagonal (fun a => ((t (L a) : x.K))⁻¹) := by
    ext a b
    simp [Matrix.mul_diagonal, Matrix.diagonal_mul, diagonalConj_apply, mul_assoc]
  show ‖(Matrix.of fun a b : Fin r => ((z : x.K) • cj t g) (R a) (L b)).det‖ ≤ _
  rw [e, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal, mul_right_comm,
    ← Finset.prod_mul_distrib, norm_mul, norm_prod]
  calc (∏ a : Fin r, ‖(z : x.K) * (t (R a) : x.K) * ((t (L a) : x.K))⁻¹‖) *
        ‖(Matrix.of fun a b => g (R a) (L b)).det‖
      ≤ (∏ _a : Fin r, ‖(z : x.K)‖ * A ^ (m + 1 - r)) * 1 := by
        refine mul_le_mul ?_ (det_le _ fun a b => hg _ _) (norm_nonneg _)
          (Finset.prod_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (pow_nonneg hA _))
        refine Finset.prod_le_prod₀ (fun a _ => norm_nonneg _) fun a _ => ?_
        rw [norm_mul, norm_mul, norm_inv, mul_assoc, ← div_eq_mul_inv]
        refine mul_le_mul_of_nonneg_left ((div_le_iff₀ (norm_pos_iff.2 (t (L a)).ne_zero)).2 ?_) (norm_nonneg _)
        have := chain t A hA h (m + 1 - r) a.val (by omega)
        have eR : R a = ⟨a.val + (m + 1 - r), by omega⟩ := Fin.ext (Nat.add_comm _ _)
        rw [eR]
        exact this
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, mul_one]

theorem compact_int (t : Fin n → x.Kˣ) : IsCompact ((cj t) '' {g : Matrix (Fin n) (Fin n) x.K | IsIntegralUnitDet g}) := by
  refine IsCompact.image ?_ ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const)
  have h1 : IsCompact (Set.univ.pi fun _ : Fin n => Set.univ.pi fun _ : Fin n => Metric.closedBall (0 : x.K) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine h1.of_isClosed_subset ?_ fun g hg i _ j _ => mem_closedBall_zero_iff.2 (hg.1 i j)
  simp only [IsIntegralUnitDet, Set.setOf_and, Set.setOf_forall]
  exact (isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_le ((continuous_id.matrix_elem i j).norm) continuous_const).inter
    (isClosed_eq (continuous_id.matrix_det.norm) continuous_const)

end ArtinGaloisProofs.DeepPlaceGluing
