import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.FirstRowIntegral

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetIteratedIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

lemma nN_val {n : ℕ} (x : {p : Fin n × Fin n // p.1 < p.2} → 𝕜) (a b : Fin n) :
    (nN x).val a b = if a = b then 1 else if h : a < b then x ⟨(a, b), h⟩ else 0 := by
  have hu : IsUnit (of fun a b : Fin n => if a = b then (1 : 𝕜) else if h : a < b then x ⟨(a, b), h⟩ else 0) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular]
    · simp
    · intro i j hij
      have h1 : ¬ i = j := fun e => by subst e; exact lt_irrefl _ hij
      have h2 : ¬ i < j := fun e => lt_asymm e hij
      simp [h1, h2]
  unfold nN gm
  rw [dif_pos hu]
  rfl

lemma det_nN (x : {p : Fin n × Fin n // p.1 < p.2} → 𝕜) : (nN x).val.det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · exact Finset.prod_eq_one fun i _ => by rw [nN_val, if_pos rfl]
  · intro i j hij
    have hij' : j < i := hij
    rw [nN_val, if_neg (ne_of_gt hij'), dif_neg (not_lt.mpr hij'.le)]

lemma modulusPower_det_longWeyl_mul_unipotent (x : {p : Fin n × Fin n // p.1 < p.2} → 𝕜) (s : ℂ) : mp (wl n * nN x : GL (Fin n) 𝕜).val.det s = 1 := by
  have h1 : ‖(wl n * nN x : GL (Fin n) 𝕜).val.det‖ = 1 := by
    rw [Units.val_mul, Matrix.det_mul, det_nN, mul_one]
    have : (wl n : GL (Fin n) 𝕜).val = (1 : Matrix (Fin n) (Fin n) 𝕜).submatrix Fin.revPerm id := rfl
    rw [this, Matrix.det_permute, Matrix.det_one, mul_one]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n))) with h | h <;> simp [h]
  unfold mp md
  rw [h1]; simp

lemma addChar_add₄ (u v : 𝕜) : ek (u + v) = ek u * ek v := by
  unfold ek
  rw [← Complex.exp_add]
  congr 1
  rw [map_add]; push_cast; ring

lemma addChar_ne_zero (u : 𝕜) : ek u ≠ 0 := Complex.exp_ne_zero _

theorem main : UnipotentCoordinatesSplitting → St_res → FirstRowIntegralEqJacquetIntegral := by
  intro hNd hres 𝕜 _ _ _ μ n c l hSD hl M F hF hint
  haveI := hSD.1
  obtain ⟨e, hmp, he⟩ := hNd 𝕜 μ n inferInstance
  set q : (Fin n → 𝕜) → ℂ := fun x => ek (-(c * sup 0 (ur x))) with hq
  set inn : (Fin n → 𝕜) → ({p : Fin n × Fin n // p.1 < p.2} → 𝕜) → ℂ := fun x y => JacquetFunctionals.res F x (wl n * nN y) * ek (-(c * sup 0 (nN y))) with hinn
  set K : (Fin n → 𝕜) × ({p : Fin n × Fin n // p.1 < p.2} → 𝕜) → ℂ := fun p => inn p.1 p.2 * q p.1 with hK
  have hHK : ∀ y, F (wl (n + 1) * nN y) * ek (-(c * sup 0 (nN y))) = K (e y) := by
    intro y
    obtain ⟨-, h2, h3⟩ := he y
    simp only [hK, hinn, hq, JacquetFunctionals.res]
    rw [h2, h3, modulusPower_det_longWeyl_mul_unipotent, mul_one, mul_add, neg_add, addChar_add₄]; ring
  have hKi : Integrable K ((Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ)) := by
    rw [← hmp.integrable_comp_emb e.measurableEmbedding]
    have : (K ∘ e) = fun y => F (wl (n + 1) * nN y) * ek (-(c * sup 0 (nN y))) := funext fun y => (hHK y).symm
    rw [this]; exact hint
  unfold UnipotentIntegral₂ FirstRowIntegral
  simp only [hHK]
  rw [hmp.integral_comp' K, integral_prod K hKi]
  refine integral_congr_ae ?_
  filter_upwards [hKi.prod_right_ae] with x hx
  have hi : Integrable (fun y => inn x y) (Measure.pi fun _ => μ) := by
    have := hx.mul_const (q x)⁻¹
    refine this.congr (Filter.Eventually.of_forall fun y => ?_)
    simp only [hK]
    rw [mul_assoc, mul_inv_cancel₀ (addChar_ne_zero _), mul_one]
  have h1 := hl.int M _ ((hres 𝕜 n M x).1 F hF) hi
  rw [h1]
  unfold UnipotentIntegral₂
  simp only [hK]
  rw [integral_mul_const]

end GeneralLinearForms.Proofs₂.JacquetIteratedIntegral
