import Gln.ArtinConjecture.GaloisFields.Lattices.BumpFunction.TriangularForm
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix ArtinGalois.Z IsDedekindDomain Filter
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.z4bump
variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem Phi_pos (X : Setup K N) : 0 < X.Φ.card := by
  have hc : 0 < Fintype.card (K →+* ℂ) := by
    rw [NumberField.Embeddings.card]
    exact Module.finrank_pos
  obtain ⟨σ⟩ := Fintype.card_pos_iff.1 hc
  rw [Finset.card_pos]
  by_cases h : σ ∈ X.Φ
  · exact ⟨σ, h⟩
  · refine ⟨(starRingEnd ℂ).comp σ, ?_⟩
    by_contra h'
    exact h ((X.typ σ).2 h')

def tt (X : Setup K N) (a : FiniteAdelicGeneralLinear₂ K N) (k : Fin N) : ℝ := R a k ^ (-(1 : ℝ) / X.Φ.card)

theorem tt_pos (X : Setup K N) (a : FiniteAdelicGeneralLinear₂ K N) (k : Fin N) : 0 < tt X a k := Real.rpow_pos_of_pos (R_pos a k) _

theorem tt_pow (X : Setup K N) (a : FiniteAdelicGeneralLinear₂ K N) (k : Fin N) : tt X a k ^ X.Φ.card * R a k = 1 := by
  have hc : (X.Φ.card : ℝ) ≠ 0 := by exact_mod_cast (Phi_pos X).ne'
  rw [tt, ← Real.rpow_natCast, ← Real.rpow_mul (R_pos a k).le, div_mul_cancel₀ _ hc, Real.rpow_neg_one,
    inv_mul_cancel₀ (R_pos a k).ne']

def pt (X : Setup K N) (a : FiniteAdelicGeneralLinear₂ K N) : X.H := fun _ i j => if i = j then tt X a i else 0

theorem hm_pt_eq_diagonal (X : Setup K N) (a : FiniteAdelicGeneralLinear₂ K N) (σ : X.Φ) :
    hm (pt X a σ) = Matrix.diagonal fun i => ((tt X a i : ℝ) : ℂ) := by
  ext i j
  by_cases h : i = j
  · subst h; simp [hm, pt]
  · simp [hm, pt, h, Ne.symm h]

theorem pt_cone (X : Setup K N) (a : FiniteAdelicGeneralLinear₂ K N) : pt X a ∈ X.cone := fun σ => by
  rw [hm_pt_eq_diagonal]
  exact Matrix.posDef_diagonal_iff.2 fun i => by exact_mod_cast tt_pos X a i

theorem dete_pt_mul_adet_eq_one (X : Setup K N) (a : FiniteAdelicGeneralLinear₂ K N) : X.detProduct₂ (pt X a) * Setup.adet a = 1 := by
  have h1 : X.detProduct₂ (pt X a) = (∏ i, tt X a i) ^ X.Φ.card := by
    unfold Setup.detProduct₂
    simp only [hm_pt_eq_diagonal, Matrix.det_diagonal, ← Complex.ofReal_prod, Complex.ofReal_re]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  have h2 : (∏ i, tt X a i) ^ X.Φ.card * ∏ i, R a i = 1 := by
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => tt_pow X a i
  rw [h1, ← prod_R]; exact h2

theorem inv_diag_eq {M : Type} [Fintype M] [DecidableEq M] (d : M → ℂ) (hd : ∀ i, d i ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal fun i => (d i)⁻¹ := by
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with i
  exact inv_mul_cancel₀ (hd i)

theorem vlen_pt_eq_sum_norm_sq_div (X : Setup K N) (a : FiniteAdelicGeneralLinear₂ K N) (v : Fin N → K) :
    X.columnLength (pt X a) v = ∑ σ : X.Φ, ∑ i, ‖σ.1 (v i)‖ ^ 2 / tt X a i := by
  unfold Setup.columnLength
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [hm_pt_eq_diagonal, inv_diag_eq _ fun i => by exact_mod_cast (tt_pos X a i).ne']
  simp only [dotProduct, Matrix.mulVec_diagonal, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm, Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_inv,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re, div_eq_inv_mul]

theorem pt_good (X : Setup K N) (a : FiniteAdelicGeneralLinear₂ K N) (v : Fin N → K) (hv0 : v ≠ 0) (hv : Setup.InLat a v) :
    (X.Φ.card : ℝ) ≤ X.columnLength (pt X a) v := by
  set S := Finset.univ.filter fun i => v i ≠ 0 with hSdef
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hv0
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
  set k := S.max' hS
  have hk0 : v k ≠ 0 := (Finset.mem_filter.1 (S.max'_mem hS)).2
  have hk : ∀ j, k < j → v j = 0 := fun j hj => by
    by_contra h
    exact absurd (S.le_max' j (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)) (not_le.2 hj)
  have hN := lat_bound a hv k hk0 hk
  have hNpos : 0 < |(Algebra.norm ℚ (v k) : ℝ)| :=
    abs_pos.2 (by exact_mod_cast (Algebra.norm_ne_zero_iff.2 hk0))
  haveI : Nonempty X.Φ := ⟨⟨_, (Finset.card_pos.1 (Phi_pos X)).choose_spec⟩⟩
  have hp : ∏ σ : X.Φ, ‖σ.1 (v k)‖ ^ 2 = |(Algebra.norm ℚ (v k) : ℝ)| := by
    rw [Finset.prod_pow, Finset.prod_coe_sort X.Φ (fun σ => ‖σ (v k)‖), ArtinGaloisProofs.CuspCutOff.prod_Phi_sq X.Φ X.typ,
      ← ArtinGaloisProofs.CuspCutOff.abs_norm_eq_prod]
  have h1 : 1 ≤ (∏ σ : X.Φ, ‖σ.1 (v k)‖ ^ 2) * R a k := by
    rw [hp]
    rw [inv_le_iff_one_le_mul₀' hNpos] at hN
    exact hN
  have key := ArtinGaloisProofs.CuspCutOff.arithmeticGeometricMean_key_card_le (ι := X.Φ) (fun σ => ‖σ.1 (v k)‖ ^ 2) (fun _ => tt X a k)
    (fun _ => by positivity) (fun _ => tt_pos X a k) (R a k) (R_pos a k).le h1
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, tt_pow, Real.one_rpow, mul_one] at key
  refine key.trans ?_
  rw [vlen_pt_eq_sum_norm_sq_div]
  refine Finset.sum_le_sum fun σ _ => ?_
  exact Finset.single_le_sum (f := fun i => ‖σ.1 (v i)‖ ^ 2 / tt X a i)
    (fun i _ => div_nonneg (by positivity) (tt_pos X a i).le) (Finset.mem_univ k)

end ArtinGaloisProofs.z4bump
