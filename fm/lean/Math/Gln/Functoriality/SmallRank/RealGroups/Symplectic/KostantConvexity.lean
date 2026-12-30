import Gln.Functoriality.SmallRank.RepresentationTheory.SchurFunctions.DualityAndBounds
import Gln.Functoriality.SmallRank.PadicGroups.MetaplecticCover.ParabolicSubgroups
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.Embeddings
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.InnerProductSpace.Rayleigh
section
open Matrix Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace WhittakerFunctionals
open SymplecticTransfer AdelicSymplecticBasics
section cb
variable {S ι : Type} [Fintype S] [DecidableEq S] [Fintype ι] [DecidableEq ι]
theorem cauchy_binet (A : Matrix S ι ℝ) (B : Matrix ι S ℝ) : (Fintype.card (Equiv.Perm S) : ℝ) * (A * B).det =
    ∑ f : S → ι, (A.submatrix id f).det * (B.submatrix f id).det := by
  have e := (detRowAlternating (n := S) (R := ℝ)).toMultilinearMap.map_sum (fun (i : S) (c : ι) => A i c • B c)
  simp only [MultilinearMap.map_smul_univ, smul_eq_mul] at e
  have e1 : (A * B).det = ∑ f : S → ι, (∏ i, A i (f i)) * (B.submatrix f id).det := by
    refine Eq.trans ?_ e
    change _ = det _
    congr 1; ext i k; simp [mul_apply]
  have e2 : ∀ f : S → ι, (A.submatrix id f).det * (B.submatrix f id).det =
      ∑ σ : Equiv.Perm S, (∏ i, A i (f (σ i))) * (B.submatrix (f ∘ σ) id).det := fun f => by
    rw [← det_transpose, det_apply', sum_mul]
    refine sum_congr rfl fun σ _ => ?_
    have := det_permute σ (B.submatrix f id)
    rw [mul_right_comm, ← this, mul_comm]; rfl
  simp only [e2]
  rw [sum_comm, e1, ← card_univ, ← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun σ _ => (Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl ι)) _ _ fun f => rfl).symm
theorem det_compress {Q : Matrix S ι ℝ} {R : Matrix ι S ℝ} (hQ : Q * Qᵀ = 1) (hR : Rᵀ * R = 1) {d : ι → ℝ} {M : ℝ}
    (M0 : 0 ≤ M) (h : ∀ f : S → ι, Function.Injective f → |∏ i, d (f i)| ≤ M) : (Q * diagonal d * R).det ≤ M := by
  have a := cauchy_binet Q Qᵀ
  have b := cauchy_binet Rᵀ R
  have c := cauchy_binet (Q * diagonal d) R
  rw [hQ, det_one, mul_one] at a
  rw [hR, det_one, mul_one] at b
  have p : (0 : ℝ) < Fintype.card (Equiv.Perm S) := by exact_mod_cast Fintype.card_pos
  refine le_of_mul_le_mul_left ?_ p
  have : (Fintype.card (Equiv.Perm S) : ℝ) * M = ∑ f : S → ι, M * (((Q.submatrix id f).det * (Qᵀ.submatrix f id).det +
      (Rᵀ.submatrix id f).det * (R.submatrix f id).det) / 2) := by
    rw [← mul_sum, ← sum_div, sum_add_distrib, ← a, ← b]; ring
  rw [c, this]
  refine sum_le_sum fun f _ => ?_
  have e1 : ((Q * diagonal d).submatrix id f).det = (∏ i, d (f i)) * (Q.submatrix id f).det := by
    rw [← det_mul_row]; congr 1; ext i j; simp [mul_comm]
  have e2 : (Qᵀ.submatrix f id).det = (Q.submatrix id f).det := det_transpose (Q.submatrix id f)
  have e3 : (Rᵀ.submatrix id f).det = (R.submatrix f id).det := det_transpose (R.submatrix f id)
  rw [e1, e2, e3]
  by_cases hf : Function.Injective f
  · obtain ⟨h1, h2⟩ := abs_le.1 (h f hf)
    nlinarith [mul_nonneg (sub_nonneg.2 h2) (sq_nonneg ((Q.submatrix id f).det + (R.submatrix f id).det)),
      mul_nonneg (sub_nonneg.2 h1) (sq_nonneg ((Q.submatrix id f).det - (R.submatrix f id).det))]
  · obtain ⟨x, y, e, xy⟩ := Function.not_injective_iff.1 hf
    rw [det_zero_of_row_eq (M := R.submatrix f id) xy (by funext j; simp [e])]
    nlinarith [mul_nonneg M0 (mul_self_nonneg (Q.submatrix id f).det)]
end cb
variable {n : ℕ}
theorem realDiagonalSp_val (H : Fin n → ℝ) : (dgR H).val = diagonal fun a => Real.exp (wtL H a) := by
  rw [dgR, siegelLevi_val, ← diagonalGL_inv₃, diagonalGL_val, diagonalGL_val, diagonal_transpose, fromBlocks_diagonal]
  congr 1; ext (a | a)
  · rfl
  · simp [wtL, Real.exp_neg]
theorem weyl_ineq {x : Sp n ℝ} (hx : x ∈ unipotentRadicalSp (wtB n) ℝ) {T H : Fin n → ℝ} {k k' : Sp n ℝ} (hk : k ∈ Kre n)
    (hk' : k' ∈ Kre n) (e : x * dgR T = k * dgR H * k') (s : Finset (Fin n ⊕ Fin n)) {θ : ℝ} (h0 : 0 ≤ θ) :
    ∑ a ∈ s, wtL T a ≤ ∑ i, max (|H i| - θ) 0 + s.card * θ := by
  have e1 : ((x * dgR T).val.submatrix (Subtype.val : s → _) (Subtype.val : s → _)).det = Real.exp (∑ a ∈ s, wtL T a) := by
    have : (x * dgR T).val.submatrix (Subtype.val : s → _) (Subtype.val : s → _) = Matrix.of fun a b : s =>
        Real.exp (wtL T b.1) * (x.val.submatrix (Subtype.val : s → _) (Subtype.val : s → _)) a b := by
      ext a b; simp [realDiagonalSp_val, mul_comm]
    rw [this, det_mul_row, Rad.det (wt := fun a : s => wtB n a.1) fun a b h => by
      rw [submatrix_apply, mem_unipotentRadicalSp.1 hx _ _ h]; exact if_congr Subtype.ext_iff.symm rfl rfl, mul_one,
      Real.exp_sum, prod_coe_sort s fun a => Real.exp (wtL T a)]
  have e2 : (k * dgR H * k').val.submatrix (Subtype.val : s → _) (Subtype.val : s → _) =
      k.val.submatrix Subtype.val id * diagonal (fun a => Real.exp (wtL H a)) * k'.val.submatrix id Subtype.val := by
    rw [Submonoid.coe_mul, Submonoid.coe_mul, realDiagonalSp_val]; ext a b; simp [mul_apply]
  rw [← Real.exp_le_exp, ← e1, e, e2]
  refine det_compress ?_ ?_ (Real.exp_pos _).le fun f hf => ?_
  · rw [transpose_submatrix, ← submatrix_mul _ _ _ _ _ Function.bijective_id, mem_Kre.1 hk,
      submatrix_one _ Subtype.val_injective]
  · rw [transpose_submatrix, ← submatrix_mul _ _ _ _ _ Function.bijective_id, mul_eq_one_comm.1 (mem_Kre.1 hk'),
      submatrix_one _ Subtype.val_injective]
  rw [← Real.exp_sum, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  calc ∑ i, wtL H (f i) ≤ ∑ i, (max (wtL H (f i) - θ) 0 + θ) := sum_le_sum fun i _ => by
        have := le_max_left (wtL H (f i) - θ) 0; linarith
    _ = ∑ a ∈ univ.map ⟨f, hf⟩, max (wtL H a - θ) 0 + s.card * θ := by simp [sum_add_distrib]
    _ ≤ ∑ a, max (wtL H a - θ) 0 + s.card * θ := by
        exact add_le_add_left (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => le_max_right _ _) _
    _ = _ := by
        rw [Fintype.sum_sum_type, ← sum_add_distrib]
        congr 1
        refine sum_congr rfl fun i _ => ?_
        simp only [wtL, Sum.elim_inl, Sum.elim_inr]
        rcases abs_cases (H i) with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a]
        · rw [max_eq_right (a := -H i - θ) (by linarith), add_zero]
        · rw [max_eq_right (a := H i - θ) (by linarith), zero_add]
theorem abel (N : ℕ) : ∀ (α β : Fin N → ℝ) (c : ℝ), 0 ≤ c → Antitone α → (∀ i, c ≤ α i) →
    (∀ j, ∑ i ∈ Iic j, β i ≤ 0) → ∑ i, α i * β i ≤ c * ∑ i, β i := by
  induction N with
  | zero => simp
  | succ N ih =>
    intro α β c c0 h1 h2 h3
    have a := ih (fun i => α i.castSucc) (fun i => β i.castSucc) (α (Fin.last N)) (c0.trans (h2 _))
      (fun i j h => h1 (Fin.castSucc_le_castSucc_iff.2 h)) (fun i => h1 (Fin.le_last _)) fun j => by
        have := h3 j.castSucc
        rwa [← Fin.map_castSuccEmb_Iic, sum_map] at this
    have b := h3 (Fin.last N)
    rw [show Iic (Fin.last N) = univ from Iic_top] at b
    have := mul_le_mul_of_nonpos_right (h2 (Fin.last N)) b
    rw [Fin.sum_univ_castSucc] at this
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (f := β)]
    linarith
theorem kostant_convexity_symplectic : ∀ x ∈ unipotentRadicalSp (wtB n) ℝ, ∀ (T H : Fin n → ℝ), ∀ k ∈ Kre n, ∀ k' ∈ Kre n, x * dgR T = k * dgR H * k' →
    T ∈ convexHull ℝ {T' | ∃ (π : Equiv.Perm (Fin n)) (e : Fin n → ℤˣ), T' = fun i => ((e i : ℤ) : ℝ) * H (π i)} := by
  intro x hx T H k hk k' hk' e
  by_contra hT
  have fin : {T' : Fin n → ℝ | ∃ (π : Equiv.Perm (Fin n)) (e : Fin n → ℤˣ), T' = fun i => ((e i : ℤ) : ℝ) * H (π i)}.Finite :=
    (Set.finite_range fun p : Equiv.Perm (Fin n) × (Fin n → ℤˣ) => fun i => ((p.2 i : ℤ) : ℝ) * H (p.1 i)).subset
      fun _ ⟨π, e, h⟩ => ⟨(π, e), h.symm⟩
  obtain ⟨f, u, h1, h2⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    (fin.isClosed_convexHull ℝ) hT
  let c : Fin n → ℝ := fun i => f (Pi.single i 1)
  have fe : ∀ y, f y = ∑ i, c i * y i := fun y => by
    conv_lhs => rw [pi_eq_sum_univ' y]
    simp [c, mul_comm]
  let σ := Tuple.sort fun i => -|c i|
  let τ := Tuple.sort fun i => -|H i|
  have a1 : Antitone fun i => |c (σ i)| := fun i j h => neg_le_neg_iff.1 (Tuple.monotone_sort (fun i => -|c i|) h)
  have a2 : Antitone fun i => |H (τ i)| := fun i j h => neg_le_neg_iff.1 (Tuple.monotone_sort (fun i => -|H i|) h)
  let sg : ℝ → ℤˣ := fun r => if 0 ≤ r then 1 else -1
  have sa : ∀ r : ℝ, ((sg r : ℤ) : ℝ) * r = |r| := fun r => by
    by_cases h : 0 ≤ r
    · simp [sg, h, abs_of_nonneg]
    · simp [sg, h, abs_of_neg (not_le.1 h)]
  have h3 := h1 _ (subset_convexHull ℝ _ ⟨σ⁻¹.trans τ, fun i => sg (c i) * sg (H (τ (σ⁻¹ i))), rfl⟩)
  let ι : Fin n → Fin n ⊕ Fin n := fun i => if 0 ≤ c (σ i) then .inl (σ i) else .inr (σ i)
  have ιi : Function.Injective ι := fun a b h => σ.injective (by
    simp only [ι] at h; split_ifs at h <;> simp_all)
  have ct : ∀ i, c (σ i) * T (σ i) = |c (σ i)| * wtL T (ι i) := fun i => by
    by_cases h : 0 ≤ c (σ i)
    · simp [ι, h, wtL, abs_of_nonneg]
    · simp [ι, h, wtL, abs_of_neg (not_le.1 h)]
  have key := abel n (fun i => |c (σ i)|) (fun i => wtL T (ι i) - |H (τ i)|) 0 le_rfl a1 (fun i => abs_nonneg _) fun j => by
    have w := weyl_ineq hx hk hk' e ((Iic j).map ⟨ι, ιi⟩) (abs_nonneg (H (τ j)))
    rw [sum_map, card_map, ← Equiv.sum_comp τ, ← sum_subset (subset_univ (Iic j)) fun i _ hi =>
      max_eq_right (sub_nonpos.2 (a2 (le_of_not_ge fun h => hi (mem_Iic.2 h)))),
      sum_congr rfl fun i hi => max_eq_left (sub_nonneg.2 (a2 (mem_Iic.1 hi)))] at w
    simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, Function.Embedding.coeFn_mk] at w ⊢
    linarith
  rw [fe, ← Equiv.sum_comp σ] at h2 h3
  simp only [ct] at h2
  simp only [mul_sub, sum_sub_distrib, zero_mul] at key
  have : ∀ i, c (σ i) * ((((sg (c (σ i)) * sg (H (τ (σ⁻¹ (σ i)))) : ℤˣ) : ℤ) : ℝ) * H ((σ⁻¹.trans τ) (σ i))) =
      |c (σ i)| * |H (τ i)| := fun i => by
    rw [← sa, ← sa]; simp; ring
  simp only [this] at h3
  linarith
end WhittakerFunctionals
end
end
section
open Matrix Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace WhittakerFunctionals
open SymplecticTransfer AdelicSymplecticBasics
theorem eig_in {ι : Type} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℝ} (hP : Pᵀ = P) (W : Submodule ℝ (ι → ℝ))
    (h0 : W ≠ ⊥) (hW : ∀ x ∈ W, P *ᵥ x ∈ W) : ∃ u ∈ W, u ⬝ᵥ u = 1 ∧ ∃ μ : ℝ, P *ᵥ u = μ • u := by
  let W' : Submodule ℝ (EuclideanSpace ℝ ι) := W.comap (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toLinearMap
  have s : (toEuclideanLin P).IsSymmetric := isSymmetric_toEuclideanLin_iff.2 (by simpa [IsHermitian] using hP)
  obtain ⟨x, hx, x0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  have : Nontrivial W' := ⟨⟨WithLp.toLp 2 x, hx⟩, 0, fun e => x0 (congrArg (fun y : W' => y.1.ofLp) e)⟩
  obtain ⟨y, hy⟩ := (s.restrict_invariant (V := W') fun y hy => hW _ hy).hasEigenvalue_iSup_of_finiteDimensional.exists_hasEigenvector
  have y0 : y.1.ofLp ≠ 0 := fun e => hy.2 (Subtype.ext (by simpa using e))
  have e := congrArg (fun y : W' => y.1.ofLp) hy.apply_eq_smul
  have p : 0 < y.1.ofLp ⬝ᵥ y.1.ofLp := lt_of_le_of_ne (dotProduct_self_star_nonneg _)
    fun z => y0 (dotProduct_self_eq_zero.1 z.symm)
  refine ⟨(√(y.1.ofLp ⬝ᵥ y.1.ofLp))⁻¹ • y.1.ofLp, W.smul_mem _ y.2, ?_, _, by
    rw [mulVec_smul, smul_comm]; exact congrArg _ e⟩
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt p.le,
    inv_mul_cancel₀ p.ne']
variable {n : ℕ}
theorem exists_symplectic_eigenframe {g : Sp n ℝ} (m : ℕ) (hm : m ≤ n) : ∃ (v : Fin m → Fin n ⊕ Fin n → ℝ) (l : Fin m → ℝ),
    (∀ i j, v i ⬝ᵥ v j = if i = j then 1 else 0) ∧ (∀ i j, v i ⬝ᵥ J (Fin n) ℝ *ᵥ v j = 0) ∧
    ∀ i, 1 ≤ l i ∧ (g.val * g.valᵀ) *ᵥ v i = l i • v i := by
  set P := g.val * g.valᵀ with hP
  have Pt : Pᵀ = P := by simp [hP]
  have PJ : P * J (Fin n) ℝ * P = J (Fin n) ℝ := by
    have a := SymplecticGroup.mem_iff.1 g.2
    have b := SymplecticGroup.mem_iff'.1 g.2
    calc _ = g.val * (g.valᵀ * J (Fin n) ℝ * g.val) * g.valᵀ := by simp only [hP, Matrix.mul_assoc]
      _ = _ := by rw [b, a]
  have sP : ∀ x y, x ⬝ᵥ P *ᵥ y = (P *ᵥ x) ⬝ᵥ y := fun x y => by rw [dotProduct_mulVec, ← mulVec_transpose, Pt]
  have sJ : ∀ x y, x ⬝ᵥ J (Fin n) ℝ *ᵥ y = -((J (Fin n) ℝ *ᵥ x) ⬝ᵥ y) := fun x y => by
    rw [dotProduct_mulVec, ← mulVec_transpose, J_transpose, neg_mulVec, neg_dotProduct]
  have JJ : ∀ x, J (Fin n) ℝ *ᵥ J (Fin n) ℝ *ᵥ x = -x := fun x => by rw [mulVec_mulVec, J_squared]; simp [neg_mulVec]
  have PJv : ∀ x (c : ℝ), c ≠ 0 → P *ᵥ x = c • x → P *ᵥ J (Fin n) ℝ *ᵥ x = c⁻¹ • J (Fin n) ℝ *ᵥ x := fun x c c0 h => by
    rw [eq_inv_smul_iff₀ c0, ← mulVec_smul, ← mulVec_smul, ← h, mulVec_mulVec, mulVec_mulVec, PJ]
  induction m with
  | zero => exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ m ih =>
    obtain ⟨v, l, h1, h2, h3⟩ := ih (by omega)
    let L : (Fin n ⊕ Fin n → ℝ) →ₗ[ℝ] (Fin m ⊕ Fin m → ℝ) :=
      (Matrix.of (Sum.elim v fun i => J (Fin n) ℝ *ᵥ v i)).mulVecLin
    have mL : ∀ x, x ∈ LinearMap.ker L ↔ (∀ i, v i ⬝ᵥ x = 0) ∧ ∀ i, (J (Fin n) ℝ *ᵥ v i) ⬝ᵥ x = 0 := fun x => by
      rw [LinearMap.mem_ker, funext_iff, Sum.forall]; rfl
    have l0 : ∀ i, l i ≠ 0 := fun i => by have := (h3 i).1; positivity
    obtain ⟨u, u1, u2, μ, u3⟩ := eig_in Pt (LinearMap.ker L) (LinearMap.ker_ne_bot_of_finrank_lt (by simp; omega))
      fun x hx => by
        rw [mL] at hx ⊢
        exact ⟨fun i => by rw [sP, (h3 i).2, smul_dotProduct, hx.1, smul_zero],
          fun i => by rw [sP, PJv _ _ (l0 i) (h3 i).2, smul_dotProduct, hx.2, smul_zero]⟩
    rw [mL] at u1
    have μ0 : 0 ≤ μ := by
      have : u ⬝ᵥ P *ᵥ u = (g.valᵀ *ᵥ u) ⬝ᵥ (g.valᵀ *ᵥ u) := by
        rw [hP, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
      rw [u3, dotProduct_smul, u2, smul_eq_mul, mul_one] at this
      exact this ▸ dotProduct_self_star_nonneg _
    have μ1 : μ ≠ 0 := fun z => by
      have : J (Fin n) ℝ *ᵥ u = 0 := by rw [← PJ, ← mulVec_mulVec, u3, z]; simp
      have t := JJ u
      rw [this, mulVec_zero, eq_comm, neg_eq_zero] at t
      simp [t] at u2
    obtain ⟨w, ν, w1, w2, w3, w4, w5⟩ : ∃ (w : Fin n ⊕ Fin n → ℝ) (ν : ℝ), (∀ i, v i ⬝ᵥ w = 0) ∧
        (∀ i, (J (Fin n) ℝ *ᵥ v i) ⬝ᵥ w = 0) ∧ w ⬝ᵥ w = 1 ∧ 1 ≤ ν ∧ P *ᵥ w = ν • w := by
      rcases le_total 1 μ with h | h
      · exact ⟨u, μ, u1.1, u1.2, u2, h, u3⟩
      · exact ⟨J (Fin n) ℝ *ᵥ u, μ⁻¹, fun i => by rw [sJ, u1.2, neg_zero],
          fun i => by rw [sJ, JJ, neg_dotProduct, u1.1]; simp, by rw [sJ, JJ, neg_dotProduct, u2, neg_neg],
          (one_le_inv₀ (lt_of_le_of_ne μ0 μ1.symm)).2 h, PJv _ _ μ1 u3⟩
    refine ⟨Fin.cons w v, Fin.cons ν l, fun i j => ?_, fun i j => ?_, fun i => Fin.cases ⟨w4, w5⟩ h3 i⟩
    · refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · simpa using w3
      · simpa [dotProduct_comm w, (Fin.succ_ne_zero j).symm] using w1 j
      · simpa using w1 i
      · simpa using h1 i j
    · refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · have := sJ w w
        rw [dotProduct_comm (J (Fin n) ℝ *ᵥ w)] at this
        change w ⬝ᵥ J (Fin n) ℝ *ᵥ w = 0
        linarith
      · exact (dotProduct_comm _ _).trans (w2 j)
      · change v i ⬝ᵥ J (Fin n) ℝ *ᵥ w = 0
        rw [sJ, w2, neg_zero]
      · exact h2 i j
theorem exists_cartan_kak_decomposition_Sp (g : Sp n ℝ) : ∃ k ∈ Kre n, ∃ k' ∈ Kre n, ∃ H, Antitone H ∧ (∀ i, 0 ≤ H i) ∧ g = k * dgR H * k' := by
  obtain ⟨v, l, h1, h2, h3⟩ := exists_symplectic_eigenframe (g := g) n le_rfl
  let σ := Tuple.sort fun i => -l i
  let V : Matrix (Fin n ⊕ Fin n) (Fin n) ℝ := Matrix.of fun a i => v (σ i) a
  have lp : ∀ i, 0 < l i := fun i => one_pos.trans_le (h3 i).1
  have v1 : Vᵀ * V = 1 := by
    ext i j; exact (h1 _ _).trans (if_congr σ.injective.eq_iff rfl rfl)
  have v2 : Vᵀ * (J (Fin n) ℝ * V) = 0 := by ext i j; exact h2 _ _
  have v3 : g.val * g.valᵀ * V = V * diagonal fun i => l (σ i) := by
    ext a i; rw [mul_diagonal, mul_comm]; exact congrFun (h3 (σ i)).2 a
  have JJ : ∀ X : Matrix (Fin n ⊕ Fin n) (Fin n) ℝ, J (Fin n) ℝ * (J (Fin n) ℝ * X) = -X := fun X => by
    rw [← Matrix.mul_assoc, J_squared]; simp
  have PJ : g.val * g.valᵀ * J (Fin n) ℝ * (g.val * g.valᵀ) = J (Fin n) ℝ := by
    have a := SymplecticGroup.mem_iff.1 g.2
    have b := SymplecticGroup.mem_iff'.1 g.2
    calc _ = g.val * (g.valᵀ * J (Fin n) ℝ * g.val) * g.valᵀ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [b, a]
  have v4 : g.val * g.valᵀ * (J (Fin n) ℝ * V) = J (Fin n) ℝ * V * diagonal fun i => (l (σ i))⁻¹ := by
    conv_rhs => rw [← PJ, Matrix.mul_assoc _ (g.val * g.valᵀ), v3]
    simp only [Matrix.mul_assoc, diagonal_mul_diagonal, mul_inv_cancel₀ (lp _).ne', diagonal_one, Matrix.mul_one]
  let k0 := fromCols V (J (Fin n) ℝ * V)
  have k1 : k0ᵀ * k0 = 1 := by
    simp [k0, transpose_fromCols, J_transpose, Matrix.mul_assoc, JJ, v1, v2]
  have k2 : k0 ∈ Sp n ℝ := SymplecticGroup.mem_iff'.2 (by
    rw [Matrix.mul_assoc, mul_fromCols, transpose_fromCols, fromRows_mul_fromCols]
    simp only [transpose_mul, J_transpose,
      Matrix.mul_assoc, JJ, Matrix.neg_mul, Matrix.mul_neg, v1, v2, neg_neg, neg_zero]
    rfl)
  let H : Fin n → ℝ := fun i => Real.log (l (σ i)) / 2
  have kK : (⟨k0, k2⟩ : Sp n ℝ) ∈ Kre n := mem_Kre.2 (mul_eq_one_comm.1 k1)
  have ki : ((⟨k0, k2⟩ : Sp n ℝ)⁻¹).val = k0ᵀ := by
    rw [SymplecticGroup.coe_inv']; exact inv_eq_left_inv k1
  have a2 : g.val * g.valᵀ * k0 = k0 * ((dgR H).val * (dgR H).val) := by
    rw [realDiagonalSp_val, diagonal_mul_diagonal, mul_fromCols, v3, v4]
    ext a (i | i)
    · simp [k0, wtL, H, ← Real.exp_add, Real.exp_log (lp _)]
    · simp [k0, wtL, H, ← Real.exp_add, ← neg_add, Real.exp_neg, Real.exp_log (lp _), -neg_add_rev]
  refine ⟨_, kK, (dgR H)⁻¹ * (⟨k0, k2⟩ : Sp n ℝ)⁻¹ * g, mem_Kre.2 ?_, H, fun i j h => ?_, fun i => ?_, by group⟩
  · have t : ((dgR H)⁻¹).valᵀ = ((dgR H)⁻¹).val := by
      rw [SymplecticGroup.coe_inv', transpose_nonsing_inv, realDiagonalSp_val, diagonal_transpose]
    have i1 : ((dgR H)⁻¹).val * (dgR H).val = 1 := by rw [← Submonoid.coe_mul]; simp
    have i2 : (dgR H).val * ((dgR H)⁻¹).val = 1 := by rw [← Submonoid.coe_mul]; simp
    rw [Submonoid.coe_mul, Submonoid.coe_mul, ki, transpose_mul, transpose_mul, transpose_transpose, t]
    calc _ = ((dgR H)⁻¹).val * (k0ᵀ * (g.val * g.valᵀ * k0)) * ((dgR H)⁻¹).val := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [a2, ← Matrix.mul_assoc k0ᵀ, k1, Matrix.one_mul, ← Matrix.mul_assoc, i1, Matrix.one_mul, i2]
  · exact div_le_div_of_nonneg_right (Real.log_le_log (lp _)
      (neg_le_neg_iff.1 (Tuple.monotone_sort (fun i => -l i) h))) two_pos.le
  · exact div_nonneg (Real.log_nonneg (h3 _).1) two_pos.le
theorem inKostant (n : ℕ) : KostantConvexity n := ⟨exists_cartan_kak_decomposition_Sp, kostant_convexity_symplectic⟩
end WhittakerFunctionals
end
end
