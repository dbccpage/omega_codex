import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.RankEstimates.Defs

open Matrix Fintype
open scoped Kronecker

noncomputable section
namespace MumfordTateTateForms.N
variable {ι κ μ ν β k : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] [Fintype β]

open ComplexOrder in
theorem complex_rank_conjTranspose_mul_self (B : Matrix κ ι ℂ) : (Bᴴ * B).rank = B.rank :=
  Matrix.rank_conjTranspose_mul_self B

theorem ofReal_vecNormSq_eq_star_dotProduct (x : ι → ℂ) : ((n2 x : ℝ) : ℂ) = star x ⬝ᵥ x := by
  simp only [n2, dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul']
  push_cast
  rfl

theorem star_mulVec_dotProduct_of_unitary [DecidableEq ι] (U : Matrix ι ι ℂ) (hU : star U * U = 1) (w y : ι → ℂ) :
    star (U *ᵥ w) ⬝ᵥ (U *ᵥ y) = star w ⬝ᵥ y := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← star_eq_conjTranspose, hU, one_mulVec]

theorem star_mulVec_dotProduct_eq_gram (B : Matrix κ ι ℂ) (v : ι → ℂ) :
    star (B *ᵥ v) ⬝ᵥ (B *ᵥ v) = star v ⬝ᵥ ((Bᴴ * B) *ᵥ v) := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]

theorem vecNormSq_mulVec_eigenvectorUnitary [DecidableEq ι] (B : Matrix κ ι ℂ) (hG : (Bᴴ * B).IsHermitian) (w : ι → ℂ) :
    n2 ((hG.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ w) = n2 w ∧
    n2 (B *ᵥ ((hG.eigenvectorUnitary : Matrix ι ι ℂ) *ᵥ w)) =
      ∑ i, hG.eigenvalues i * ‖w i‖ ^ 2 := by
  have hU : star (hG.eigenvectorUnitary : Matrix ι ι ℂ) * hG.eigenvectorUnitary = 1 :=
    Unitary.coe_star_mul_self _
  have hsp := hG.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hsp
  generalize (hG.eigenvectorUnitary : Matrix ι ι ℂ) = U at hU hsp ⊢
  generalize hG.eigenvalues = ev at hsp ⊢
  have hGU : (Bᴴ * B) * U = U * diagonal (RCLike.ofReal ∘ ev) := by
    rw [hsp, mul_assoc, hU, mul_one]
  constructor
  · apply Complex.ofReal_injective
    rw [ofReal_vecNormSq_eq_star_dotProduct, ofReal_vecNormSq_eq_star_dotProduct, star_mulVec_dotProduct_of_unitary U hU]
  · apply Complex.ofReal_injective
    rw [ofReal_vecNormSq_eq_star_dotProduct, star_mulVec_dotProduct_eq_gram, mulVec_mulVec, hGU, ← mulVec_mulVec, star_mulVec_dotProduct_of_unitary U hU]
    simp only [dotProduct, mulVec_diagonal, Pi.star_apply, Complex.star_def, Function.comp_apply]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination ((ev i : ℝ) : ℂ) * Complex.conj_mul' (w i)

theorem lower_bound_of_card_large_eigenvalues [DecidableEq ι] (B : Matrix κ ι ℂ) (U : Matrix ι ι ℂ) (ev : ι → ℝ) {E l : ℝ}
    (hU : star U * U = 1)
    (hq : ∀ w, n2 (U *ᵥ w) = n2 w ∧ n2 (B *ᵥ (U *ᵥ w)) = ∑ i, ev i * ‖w i‖ ^ 2)
    (hE : (card ι : ℝ) ≤ card {i // Real.exp (-(2 * l)) ≤ ev i} + E) : Lo E l B := by
  classical
  let Ex : ({i // Real.exp (-(2 * l)) ≤ ev i} → ℂ) →ₗ[ℂ] (ι → ℂ) :=
    { toFun := fun w i => if h : Real.exp (-(2 * l)) ≤ ev i then w ⟨i, h⟩ else 0
      map_add' := by intro x y; funext i; by_cases h : Real.exp (-(2 * l)) ≤ ev i <;> simp [h]
      map_smul' := by intro c x; funext i; by_cases h : Real.exp (-(2 * l)) ≤ ev i <;> simp [h] }
  let L := (Matrix.mulVecLin U).comp Ex
  have hinj : Function.Injective L := by
    intro x y hxy
    have h1 : Ex x = Ex y := by
      have := congrArg (fun v => star U *ᵥ v) hxy
      simpa [L, mulVec_mulVec, hU] using this
    funext j
    have := congrFun h1 j.1
    simpa [Ex, j.2] using this
  unfold Lo Rel
  refine ⟨LinearMap.range L, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card]
    convert hE using 3
  · intro v hv
    obtain ⟨w, rfl⟩ := LinearMap.mem_range.mp hv
    obtain ⟨h1, h2⟩ := hq (Ex w)
    simp only [L, LinearMap.comp_apply, Matrix.mulVecLin_apply, one_mulVec]
    rw [h1, h2, n2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : Real.exp (-(2 * l)) ≤ ev i
    · have h3 : 1 ≤ Real.exp (2 * l) * ev i := by
        calc (1 : ℝ) = Real.exp (2 * l) * Real.exp (-(2 * l)) := by rw [← Real.exp_add]; simp
          _ ≤ _ := mul_le_mul_of_nonneg_left hi (Real.exp_pos _).le
      calc ‖Ex w i‖ ^ 2 = 1 * ‖Ex w i‖ ^ 2 := (one_mul _).symm
        _ ≤ (Real.exp (2 * l) * ev i) * ‖Ex w i‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = _ := by ring
    · simp [Ex, hi]

theorem gram_eigenvalues_le_of_entry_le [DecidableEq ι] (A : Matrix κ ι ℤ) {h : ℝ}
    (a : ∀ x y, |(A x y : ℝ)| ≤ Real.exp h)
    (hG : ((A.map (Int.cast : ℤ → ℂ))ᴴ * A.map (Int.cast : ℤ → ℂ)).IsHermitian) (i : ι) :
    hG.eigenvalues i ≤ Real.exp h ^ 2 * card ι * card κ := by
  have hnn : ∀ j, 0 ≤ hG.eigenvalues j := fun j =>
    eigenvalues_conjTranspose_mul_self_nonneg (A.map (Int.cast : ℤ → ℂ)) j
  have htr := hG.trace_eq_sum_eigenvalues
  have hsum : ∑ j, hG.eigenvalues j = ∑ y : ι, ∑ x : κ, (A x y : ℝ) ^ 2 := by
    apply Complex.ofReal_injective
    have e : ((∑ j, hG.eigenvalues j : ℝ) : ℂ) =
        ((A.map (Int.cast : ℤ → ℂ))ᴴ * A.map (Int.cast : ℤ → ℂ)).trace := by
      rw [htr]; simp
    rw [e]
    simp [Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply, sq]
  calc hG.eigenvalues i ≤ ∑ j, hG.eigenvalues j :=
        Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
    _ = _ := hsum
    _ ≤ ∑ y : ι, ∑ x : κ, Real.exp h ^ 2 := by
        refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun x _ => ?_
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (a x y) 2
    _ = _ := by simp [Finset.sum_const]; ring

theorem one_le_prod_nonzero_eigenvalues_int [DecidableEq ι] (C0 : Matrix ι ι ℤ) (ev : ι → ℝ) (hnn : ∀ i, 0 ≤ ev i)
    (hcp : C0.charpoly.map (Int.castRingHom ℂ) =
      ∏ i, (Polynomial.X - Polynomial.C ((ev i : ℝ) : ℂ))) :
    1 ≤ ∏ i ∈ Finset.univ.filter (fun i => ev i ≠ 0), ev i := by
  classical
  set Z := Finset.univ.filter (fun i => ev i = 0)
  set T := Finset.univ.filter (fun i => ev i ≠ 0)
  have hsplit : ∏ i, (Polynomial.X - Polynomial.C ((ev i : ℝ) : ℂ)) =
      Polynomial.X ^ Z.card * ∏ i ∈ T, (Polynomial.X - Polynomial.C ((ev i : ℝ) : ℂ)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => ev i = 0)]
    have hz : ∀ i ∈ Z, (Polynomial.X - Polynomial.C ((ev i : ℝ) : ℂ)) = Polynomial.X := by
      intro i hi
      rw [(Finset.mem_filter.mp hi).2]
      simp
    rw [Finset.prod_congr rfl hz, Finset.prod_const]
  have hk : (((C0.charpoly.coeff Z.card : ℤ)) : ℂ) = ∏ i ∈ T, (-((ev i : ℝ) : ℂ)) := by
    have e1 : (((C0.charpoly.coeff Z.card : ℤ)) : ℂ) =
        (C0.charpoly.map (Int.castRingHom ℂ)).coeff (0 + Z.card) := by
      rw [zero_add, Polynomial.coeff_map]
      simp
    rw [e1, hcp, hsplit, Polynomial.coeff_X_pow_mul, Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.eval_prod]
    simp
  have hP : ∏ i ∈ T, ev i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi => (Finset.mem_filter.mp hi).2
  have hnorm : |((C0.charpoly.coeff Z.card : ℤ) : ℝ)| = ∏ i ∈ T, ev i := by
    have := congrArg norm hk
    rw [Complex.norm_intCast, norm_prod] at this
    rw [this]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (hnn i)]
  have hk0 : C0.charpoly.coeff Z.card ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero, abs_zero] at hnorm
    exact hP hnorm.symm
  rw [← hnorm]
  have := Int.one_le_abs hk0
  exact_mod_cast this

theorem card_le_card_large_eigenvalues_add [Nonempty ι] [Nonempty κ] (ev : ι → ℝ) {h l : ℝ} (h0 : 0 ≤ h) (hl : 0 < l)
    (hnn : ∀ i, 0 ≤ ev i) (htop : ∀ i, ev i ≤ Real.exp h ^ 2 * card ι * card κ)
    (hprod : 1 ≤ ∏ i ∈ Finset.univ.filter (fun i => ev i ≠ 0), ev i) :
    (card ι : ℝ) ≤ card {i // Real.exp (-(2 * l)) ≤ ev i} +
      (card ι - card {i // ev i ≠ 0} +
        card ι * (h + Real.log (card ι) + Real.log (card κ)) / l) := by
  classical
  set ε := Real.exp (-(2 * l))
  set M := Real.exp h ^ 2 * card ι * card κ
  set T := Finset.univ.filter (fun i => ev i ≠ 0)
  set Z := Finset.univ.filter (fun i => ev i = 0)
  set Sm := T.filter (fun i => ev i < ε)
  have hn1 : (1 : ℝ) ≤ card ι := by exact_mod_cast Fintype.card_pos
  have hm1 : (1 : ℝ) ≤ card κ := by exact_mod_cast Fintype.card_pos
  have he1 : 1 ≤ Real.exp h ^ 2 := one_le_pow₀ (Real.one_le_exp h0)
  have hM1 : 1 ≤ M := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le he1 hn1) hm1
  have hlogM : Real.log M = 2 * h + Real.log (card ι) + Real.log (card κ) := by
    simp only [M]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_exp]
    push_cast
    ring
  have hpos : ∀ i ∈ T, 0 < ev i := fun i hi =>
    lt_of_le_of_ne (hnn i) (Ne.symm (Finset.mem_filter.mp hi).2)
  have hkey : 2 * l * Sm.card ≤ card ι * Real.log M := by
    have h1 : 0 ≤ ∑ i ∈ T, Real.log (ev i) := by
      rw [← Real.log_prod fun i hi => (Finset.mem_filter.mp hi).2]
      exact Real.log_nonneg hprod
    rw [← Finset.sum_filter_add_sum_filter_not T (fun i => ev i < ε)] at h1
    have h2 : ∑ i ∈ Sm, Real.log (ev i) ≤ Sm.card • (-(2 * l)) := by
      refine Finset.sum_le_card_nsmul Sm _ _ fun i hi => ?_
      obtain ⟨hiT, hlt⟩ := Finset.mem_filter.mp hi
      calc Real.log (ev i) ≤ Real.log ε :=
            (Real.log_le_log_iff (hpos i hiT) (Real.exp_pos _)).mpr hlt.le
        _ = _ := Real.log_exp _
    have h3 : ∑ i ∈ T.filter (fun i => ¬ ev i < ε), Real.log (ev i) ≤
        (T.filter (fun i => ¬ ev i < ε)).card • Real.log M := by
      refine Finset.sum_le_card_nsmul _ _ _ fun i hi => ?_
      obtain ⟨hiT, _⟩ := Finset.mem_filter.mp hi
      exact (Real.log_le_log_iff (hpos i hiT) (by linarith)).mpr (htop i)
    rw [nsmul_eq_mul] at h2 h3
    have h4 : ((T.filter (fun i => ¬ ev i < ε)).card : ℝ) ≤ card ι := by
      exact_mod_cast Finset.card_le_univ _
    have h5 : 0 ≤ Real.log M := Real.log_nonneg hM1
    have h6 := mul_le_mul_of_nonneg_right h4 h5
    linarith
  have hcover : Finset.univ.filter (fun i => ¬ ε ≤ ev i) ⊆ Z ∪ Sm := by
    intro i hi
    have hlt : ev i < ε := lt_of_not_ge (Finset.mem_filter.mp hi).2
    by_cases h0i : ev i = 0
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0i⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0i⟩, hlt⟩)
  have hc1 := (Finset.card_le_card hcover).trans (Finset.card_union_le Z Sm)
  have hc2 := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => ε ≤ ev i)
  have hc3 := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => ev i = 0)
  rw [Fintype.card_subtype, Fintype.card_subtype]
  rw [Finset.card_univ] at hc2 hc3
  have hc1' : ((Finset.univ.filter (fun i => ¬ ε ≤ ev i)).card : ℝ) ≤ Z.card + Sm.card := by
    exact_mod_cast hc1
  have hc2' : ((Finset.univ.filter (fun i => ε ≤ ev i)).card : ℝ) +
      (Finset.univ.filter (fun i => ¬ ε ≤ ev i)).card = card ι := by exact_mod_cast hc2
  have hc3' : (Z.card : ℝ) + T.card = card ι := by exact_mod_cast hc3
  have hlog1 : 0 ≤ Real.log (card ι) := Real.log_nonneg hn1
  have hlog2 : 0 ≤ Real.log (card κ) := Real.log_nonneg hm1
  have hcl : (Sm.card : ℝ) ≤ card ι * (h + Real.log (card ι) + Real.log (card κ)) / l := by
    rw [le_div_iff₀ hl]
    rw [hlogM] at hkey
    nlinarith
  linarith

theorem lo_int [DecidableEq ι] [Nonempty ι] [Nonempty κ] (A : Matrix κ ι ℤ) {h l : ℝ} (h0 : 0 ≤ h) (hl : 0 < l)
    (a : ∀ x y, |(A x y : ℝ)| ≤ Real.exp h) :
    Lo (card ι - (A.map (Int.cast : ℤ → ℂ)).rank + card ι * (h + Real.log (card ι) + Real.log (card κ)) / l) l
      (A.map (Int.cast : ℤ → ℂ)) := by
  classical
  have hG : ((A.map (Int.cast : ℤ → ℂ))ᴴ * A.map (Int.cast : ℤ → ℂ)).IsHermitian :=
    isHermitian_conjTranspose_mul_self _
  have hnn : ∀ i, 0 ≤ hG.eigenvalues i := fun i =>
    eigenvalues_conjTranspose_mul_self_nonneg (A.map (Int.cast : ℤ → ℂ)) i
  have hrk : (A.map (Int.cast : ℤ → ℂ)).rank = card {i // hG.eigenvalues i ≠ 0} := by
    rw [← complex_rank_conjTranspose_mul_self (A.map (Int.cast : ℤ → ℂ))]
    exact hG.rank_eq_card_non_zero_eigs
  have htop := gram_eigenvalues_le_of_entry_le A a hG
  have hprod : 1 ≤ ∏ i ∈ Finset.univ.filter (fun i => hG.eigenvalues i ≠ 0), hG.eigenvalues i := by
    refine one_le_prod_nonzero_eigenvalues_int (Aᵀ * A) _ hnn ?_
    rw [← Matrix.charpoly_map]
    have hmap : (Aᵀ * A).map (Int.castRingHom ℂ) =
        (A.map (Int.cast : ℤ → ℂ))ᴴ * A.map (Int.cast : ℤ → ℂ) := by
      ext x y
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [hmap]
    exact hG.charpoly_eq
  have hq := vecNormSq_mulVec_eigenvectorUnitary (A.map (Int.cast : ℤ → ℂ)) hG
  have hU : star (hG.eigenvectorUnitary : Matrix ι ι ℂ) * hG.eigenvectorUnitary = 1 :=
    Unitary.coe_star_mul_self _
  rw [hrk]
  generalize (hG.eigenvectorUnitary : Matrix ι ι ℂ) = U at hq hU
  generalize hG.eigenvalues = ev at hnn htop hprod hq ⊢
  exact lower_bound_of_card_large_eigenvalues _ U ev hU hq (card_le_card_large_eigenvalues_add ev h0 hl hnn htop hprod)

end MumfordTateTateForms.N
