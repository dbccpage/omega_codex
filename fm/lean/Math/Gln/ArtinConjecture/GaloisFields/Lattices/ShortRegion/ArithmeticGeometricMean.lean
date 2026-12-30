import Gln.ArtinConjecture.GaloisFields.Lattices.ShortRegion.DeterminantBound
set_option autoImplicit false
open NumberField Matrix IsDedekindDomain
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.CuspCutOff
open ArtinGalois.Z ArtinGalois.BorelNearCutoff ArtinSoluble

variable {K : Type} [Field K] [NumberField K]

lemma abs_norm_eq_prod (t : K) : |(Algebra.norm ℚ t : ℝ)| = ∏ φ : K →+* ℂ, ‖φ t‖ := by
  have h := congr_arg (‖·‖) (Algebra.norm_eq_prod_embeddings ℚ ℂ t)
  simp only [norm_prod] at h
  rw [Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ) (fun f => ‖f t‖) (fun φ => ‖φ t‖)
    (fun _ => by simp [RingHom.equivRatAlgHom_apply]), ← h]
  rw [eq_ratCast, ← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]

lemma prod_Phi_sq (Φ : Finset (K →+* ℂ)) (typ : ∀ σ, σ ∈ Φ ↔ (starRingEnd ℂ).comp σ ∉ Φ) (t : K) :
    (∏ σ ∈ Φ, ‖σ t‖) ^ 2 = ∏ φ : K →+* ℂ, ‖φ t‖ := by
  rw [← Finset.prod_mul_prod_compl Φ, sq]
  congr 1
  refine Finset.prod_nbij' (fun σ => (starRingEnd ℂ).comp σ) (fun σ => (starRingEnd ℂ).comp σ)
    (fun σ hσ => Finset.mem_compl.2 ((typ σ).1 hσ))
    (fun σ hσ => by
      by_contra h
      exact (Finset.mem_compl.1 hσ) ((typ σ).2 h)) ?_ ?_ ?_
  · intro σ _; ext x; simp
  · intro σ _; ext x; simp
  · intro σ _; simp

lemma hermitianMatrix_fin_one (x : Fin 1 → Fin 1 → ℝ) : hm x = Matrix.of fun _ _ => ((x 0 0 : ℝ) : ℂ) := by
  ext a b
  rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
  simp only [hm, Matrix.of_apply, sub_self, zero_div, Complex.ofReal_zero, mul_zero, add_zero]
  congr 1
  ring

lemma re_dotProduct_inv_mulVec_eq_norm_sq_div (c : ℝ) (hc : 0 < c) (u : ℂ) :
    (star (fun _ : Fin 1 => u) ⬝ᵥ ((Matrix.of fun _ _ : Fin 1 => (c : ℂ))⁻¹ *ᵥ fun _ => u)).re = ‖u‖ ^ 2 / c := by
  rw [Matrix.inv_def, Matrix.det_fin_one, Matrix.adjugate_fin_one]
  simp [Matrix.mulVec, dotProduct, Ring.inverse_eq_inv']
  rw [Complex.sq_norm, Complex.normSq_apply]
  field_simp

lemma arithmeticGeometricMean_key_card_le {ι : Type} [Fintype ι] [Nonempty ι] (p y : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hy : ∀ i, 0 < y i)
    (A : ℝ) (hA : 0 ≤ A) (h1 : 1 ≤ (∏ i, p i) * A) :
    (Fintype.card ι : ℝ) ≤ (∑ i, p i / y i) * ((∏ i, y i) * A) ^ ((1:ℝ) / Fintype.card ι) := by
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have hn0 : 0 < n := by rw [hn]; exact_mod_cast Fintype.card_pos
  have hu : ∀ i, 0 ≤ p i / y i := fun i => div_nonneg (hp i) (hy i).le
  have hg := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ => 1 / n) (fun i => p i / y i)
    (fun _ _ => by positivity) (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hn]; field_simp)
    (fun i _ => hu i)
  rw [Real.finsetProd_rpow _ _ (fun i _ => hu i), ← Finset.mul_sum] at hg
  have hY : 0 ≤ ∏ i, y i := Finset.prod_nonneg fun i _ => (hy i).le
  have key : (∏ i, p i / y i) * ((∏ i, y i) * A) = (∏ i, p i) * A := by
    rw [← mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    field_simp [(hy i).ne']
  have hge : 1 ≤ ((∏ i, p i / y i) * ((∏ i, y i) * A)) ^ (1 / n) := by
    rw [key]; exact Real.one_le_rpow h1 (by positivity)
  rw [Real.mul_rpow (Finset.prod_nonneg fun i _ => hu i) (mul_nonneg hY hA)] at hge
  have hM : 0 ≤ ((∏ i, y i) * A) ^ (1 / n) := Real.rpow_nonneg (mul_nonneg hY hA) _
  calc n = n * 1 := (mul_one n).symm
    _ ≤ n * ((∏ i, p i / y i) ^ (1 / n) * ((∏ i, y i) * A) ^ (1 / n)) := by gcongr
    _ = (n * (∏ i, p i / y i) ^ (1 / n)) * ((∏ i, y i) * A) ^ (1 / n) := by ring
    _ ≤ (∑ i, p i / y i) * ((∏ i, y i) * A) ^ (1 / n) := by
        gcongr
        calc n * (∏ i, p i / y i) ^ (1 / n) ≤ n * (1 / n * ∑ i, p i / y i) := by gcongr
          _ = ∑ i, p i / y i := by field_simp

end ArtinGaloisProofs.CuspCutOff
