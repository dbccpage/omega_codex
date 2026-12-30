import Gln.ArtinConjecture.GaloisFields.Statements.Triangulation.HadamardMahler
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace ArtinGaloisProofs.z4mahler
variable {K : Type} [Field K] [NumberField K] {N : ℕ}

def emb (w : InfinitePlace K) (x : Fin N → K) : Fin N → ℂ := fun i => w.embedding (x i)

lemma exists_factor {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.PosDef) :
    ∃ B : Matrix (Fin N) (Fin N) ℂ, A⁻¹ = Bᴴ * B ∧ IsUnit B.det ∧ ((‖B.det‖ ^ 2 : ℝ) : ℂ) = A.det⁻¹ := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.inv.posSemidef.nonneg
  rw [Matrix.star_eq_conjTranspose] at hB
  have hd : A.det⁻¹ = star B.det * B.det := by
    have := congrArg Matrix.det hB
    rw [Matrix.det_nonsing_inv, Matrix.det_mul, Matrix.det_conjTranspose, Ring.inverse_eq_inv'] at this
    exact this
  refine ⟨B, hB, ?_, ?_⟩
  · refine isUnit_iff_ne_zero.mpr fun h => ?_
    rw [h, mul_zero] at hd
    exact hA.det_pos.ne' (inv_eq_zero.mp hd)
  · rw [hd]
    simp [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]

lemma exists_factors {h : InfinitePlace K → Matrix (Fin N) (Fin N) ℂ} (hh : h ∈ ArtinGalois.HadamardMahlerCover.X1 K N) :
    ∃ B : InfinitePlace K → Matrix (Fin N) (Fin N) ℂ, (∀ w, (h w)⁻¹ = (B w)ᴴ * B w) ∧
      (∀ w, IsUnit (B w).det) ∧ ∏ w, ‖(B w).det‖ = 1 := by
  choose B h1 h2 h3 using fun w => exists_factor (hh.1 w)
  refine ⟨B, h1, h2, ?_⟩
  have h4 : (((∏ w, ‖(B w).det‖) ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← Finset.prod_pow, Complex.ofReal_prod, Finset.prod_congr rfl fun w _ => h3 w,
      Finset.prod_inv_distrib, hh.2, inv_one]
  have h5 : (∏ w, ‖(B w).det‖) ^ 2 = 1 := by exact_mod_cast h4
  exact (pow_eq_one_iff_of_nonneg (Finset.prod_nonneg fun w _ => norm_nonneg _) two_ne_zero).mp h5

lemma len_eq {h B : InfinitePlace K → Matrix (Fin N) (Fin N) ℂ} (hB : ∀ w, (h w)⁻¹ = (B w)ᴴ * B w)
    (x : Fin N → K) : ArtinGalois.HadamardMahlerCover.len h x = ∑ w, ∑ i, ‖(B w *ᵥ emb w x) i‖ ^ 2 := by
  unfold ArtinGalois.HadamardMahlerCover.len
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [hB w, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
  simp [dotProduct, Complex.conj_mul']
  norm_cast

lemma blockDiagonal_mulVec {o : Type*} [Fintype o] [DecidableEq o] (M : o → Matrix (Fin N) (Fin N) ℂ)
    (v : Fin N × o → ℂ) (i : Fin N) (k : o) :
    (blockDiagonal M *ᵥ v) (i, k) = (M k *ᵥ fun j => v (j, k)) i := by
  simp [mulVec, dotProduct, blockDiagonal_apply, Fintype.sum_prod_type, ite_mul]

def Phi (x : Fin N → K) : Fin N × InfinitePlace K → ℂ := fun p => p.2.embedding (x p.1)

lemma exists_basis [IsTotallyComplex K] : ∃ (ι : Type) (_ : Fintype ι)
    (b : Module.Basis ι ℝ (Fin N × InfinitePlace K → ℂ)),
    ∀ j, ∃ x : Fin N → K, ArtinGalois.HadamardMahlerCover.Int x ∧ Phi x = b j := by
  classical
  let P : (Fin N → mixedEmbedding.mixedSpace K) ≃ₗ[ℝ] (Fin N × InfinitePlace K → ℂ) :=
    { toFun := fun v p => (v p.1).2 ⟨p.2, IsTotallyComplex.isComplex p.2⟩
      invFun := fun u i => (0, fun w => u (i, w.1))
      left_inv := fun v => by
        funext i
        refine Prod.ext (funext fun w => ?_) rfl
        exact absurd w.2 (InfinitePlace.not_isReal_iff_isComplex.mpr (IsTotallyComplex.isComplex w.1))
      right_inv := fun u => rfl
      map_add' := fun u v => rfl
      map_smul' := fun c v => rfl }
  refine ⟨_, inferInstance, (Pi.basis fun _ : Fin N => mixedEmbedding.latticeBasis K).map P, ?_⟩
  rintro ⟨i, j⟩
  refine ⟨Pi.single i (integralBasis K j), fun k => ?_, ?_⟩
  · rcases eq_or_ne k i with rfl | hk
    · rw [Pi.single_eq_same, integralBasis_apply]
      exact RingOfIntegers.isIntegral_coe _
    · rw [Pi.single_eq_of_ne hk]
      exact isIntegral_zero
  · funext p
    rw [Module.Basis.map_apply, Pi.basis_apply]
    rcases eq_or_ne p.1 i with hp | hp
    · simp [Phi, P, hp, mixedEmbedding.mixedEmbedding_apply_isComplex]
    · simp [Phi, P, hp]

def intPhi : Submodule ℤ (Fin N × InfinitePlace K → ℂ) where
  carrier := {v | ∃ x : Fin N → K, ArtinGalois.HadamardMahlerCover.Int x ∧ Phi x = v}
  zero_mem' := ⟨0, fun _ => isIntegral_zero, by funext p; simp [Phi]⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, fun i => (hx i).add (hy i), by funext p; simp [Phi]⟩
  smul_mem' := by
    rintro n _ ⟨x, hx, rfl⟩
    exact ⟨n • x, fun i => (hx i).smul n, by funext p; simp [Phi, zsmul_eq_mul]⟩

theorem short_vector [IsTotallyComplex K] (c : ℝ) (hc : 0 < c) :
    ∃ L : ℝ, ∀ B : InfinitePlace K → Matrix (Fin N) (Fin N) ℂ, (∀ w, IsUnit (B w).det) →
      ∏ w, ‖(B w).det‖ = 1 →
      (∀ x : Fin N → K, ArtinGalois.HadamardMahlerCover.Int x → x ≠ 0 → c ≤ ∑ w, ∑ i, ‖(B w *ᵥ emb w x) i‖ ^ 2) →
      ∀ a : Fin N → K, a ≠ 0 → ∃ x : Fin N → K, ArtinGalois.HadamardMahlerCover.Int x ∧ a ⬝ᵥ x ≠ 0 ∧
        ∀ w i, ‖(B w *ᵥ emb w x) i‖ ≤ L := by
  classical
  obtain ⟨ι, hι, b, hb⟩ := exists_basis (K := K) (N := N)
  let E := Fin N × InfinitePlace K → ℂ
  have hfund := ZSpan.isAddFundamentalDomain' b (volume : Measure E)
  have hV : volume (ZSpan.fundamentalDomain b) < ⊤ := (ZSpan.fundamentalDomain_isBounded b).measure_lt_top
  set V : ℝ := (volume (ZSpan.fundamentalDomain b) * 2 ^ Module.finrank ℝ E).toReal
  set m : ℕ := Fintype.card (InfinitePlace K) * N
  set δ : ℝ := Real.sqrt (c / (2 * (m + 1))) / (N + 1)
  have hδ : 0 < δ := by positivity
  set Q : ℝ := (Real.pi * δ ^ 2) ^ (Fintype.card (Fin N × InfinitePlace K) - 1) * Real.pi
  have hQ : 0 < Q := by positivity
  set R : ℝ := max 1 ((V + 1) / Q)
  refine ⟨R + (N + 1) * δ, fun B hB hdet hmin a ha => ?_⟩
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace K) := inferInstance
  set r : Fin N → ℂ := emb w₀ a ᵥ* (B w₀)⁻¹
  obtain ⟨k, hk⟩ := Function.ne_iff.mp ha
  have : Nonempty (Fin N) := ⟨k⟩
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i => ‖r i‖
  have hr0 : r i₀ ≠ 0 := by
    intro h0
    have hr : r = 0 := funext fun i => norm_le_zero_iff.mp (by simpa [h0] using hi₀ i)
    have : r ᵥ* B w₀ = emb w₀ a := by
      rw [vecMul_vecMul, nonsing_inv_mul _ (hB w₀), vecMul_one]
    rw [hr, zero_vecMul] at this
    exact hk (w₀.embedding.injective (by simpa [emb] using (congrFun this k).symm))
  set S : Matrix (Fin N) (Fin N) ℂ := (1 : Matrix _ _ ℂ).updateRow i₀ (fun j => r j / r i₀)
  have hS : S.det = 1 := by
    have := det_updateRow_sum (1 : Matrix (Fin N) (Fin N) ℂ) i₀ (fun j => r j / r i₀)
    rw [det_one, div_self hr0, one_smul] at this
    convert this using 3
    funext j
    simp [Matrix.one_apply]
  set M : InfinitePlace K → Matrix (Fin N) (Fin N) ℂ := fun w => if w = w₀ then S * B w else B w
  set T : E →ₗ[ℝ] E := (Matrix.toLin' (blockDiagonal M)).restrictScalars ℝ
  have hT : LinearMap.det T = 1 := by
    have hMd : ∀ w, ‖(M w).det‖ = ‖(B w).det‖ := fun w => by
      by_cases h : w = w₀ <;> simp [M, h, hS]
    rw [LinearMap.det_restrictScalars, LinearMap.det_toLin', det_blockDiagonal, Algebra.norm_complex_apply,
      Complex.normSq_eq_norm_sq, norm_prod, Finset.prod_congr rfl fun w _ => hMd w, hdet, one_pow]
  set ρ : Fin N × InfinitePlace K → ℝ := fun p => if p = (i₀, w₀) then R else δ
  set s : Set E := Set.univ.pi fun p => Metric.closedBall 0 (ρ p)
  have hρ : ∀ p, 0 ≤ ρ p := fun p => by by_cases h : p = (i₀, w₀) <;> simp [ρ, h, hδ.le, R]
  have hvol : volume (ZSpan.fundamentalDomain b) * 2 ^ Module.finrank ℝ E < volume (T ⁻¹' s) := by
    rw [Measure.addHaar_preimage_linearMap _ (by simp [hT]), hT, inv_one, abs_one, ENNReal.ofReal_one,
      one_mul, volume_pi_pi]
    have e1 : ∀ p, volume (Metric.closedBall (0 : ℂ) (ρ p)) = ENNReal.ofReal (Real.pi * ρ p ^ 2) := by
      intro p
      rw [Complex.volume_closedBall, ENNReal.ofReal_mul Real.pi_pos.le, ENNReal.ofReal_pow (hρ p),
        ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi, mul_comm]
    rw [Finset.prod_congr rfl fun p _ => e1 p, ← ENNReal.ofReal_prod_of_nonneg fun p _ => by positivity,
      ← ENNReal.ofReal_toReal (a := volume (ZSpan.fundamentalDomain b) * _)
        (ENNReal.mul_ne_top hV.ne (by simp))]
    have e2 : ∏ p, Real.pi * ρ p ^ 2 = R ^ 2 * Q := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (i₀, w₀))]
      rw [Finset.prod_congr rfl (g := fun _ => Real.pi * δ ^ 2) fun p hp => by
        simp [ρ, (Finset.mem_erase.mp hp).1]]
      simp [ρ, Q]
      ring
    refine ENNReal.ofReal_lt_ofReal_iff'.mpr ⟨?_, ?_⟩ <;> rw [e2]
    · have h1 : 1 ≤ R := le_max_left _ _
      have h2 : (V + 1) / Q ≤ R ^ 2 := (le_max_right _ _).trans (le_self_pow₀ h1 two_ne_zero)
      rw [div_le_iff₀ hQ] at h2
      change V < _
      linarith
    · positivity
  have hsym : ∀ v ∈ T ⁻¹' s, -v ∈ T ⁻¹' s := fun v hv p hp => by
    have := hv p hp
    rw [Metric.mem_closedBall, dist_zero_right] at this ⊢
    rwa [LinearMap.map_neg, Pi.neg_apply, norm_neg]
  have hconv : Convex ℝ (T ⁻¹' s) :=
    (convex_pi fun p _ => convex_closedBall (0 : ℂ) (ρ p)).linear_preimage T
  have : Countable (Submodule.span ℤ (Set.range b)).toAddSubgroup :=
    inferInstanceAs (Countable (Submodule.span ℤ (Set.range b)))
  obtain ⟨⟨v, hv⟩, hv0, hvs⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure hfund hsym hconv hvol
  have hle : Submodule.span ℤ (Set.range b) ≤ intPhi := Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hb j)
  obtain ⟨x, hx, hxv⟩ := hle hv
  have hx0 : x ≠ 0 := by
    intro h
    apply hv0
    apply Subtype.ext
    change v = 0
    rw [← hxv, h]
    funext p
    simp [Phi]
  have hbox : ∀ w i, ‖(M w *ᵥ emb w x) i‖ ≤ ρ (i, w) := fun w i => by
    have := hvs (i, w) trivial
    change (blockDiagonal M *ᵥ v) (i, w) ∈ Metric.closedBall (0 : ℂ) (ρ (i, w)) at this
    rw [← hxv, blockDiagonal_mulVec, Metric.mem_closedBall, dist_zero_right] at this
    exact this
  set y := B w₀ *ᵥ emb w₀ x
  have hM₀ : M w₀ *ᵥ emb w₀ x = S *ᵥ y := by
    simp only [M, y, if_pos, mulVec_mulVec]
  have hu : (M w₀ *ᵥ emb w₀ x) i₀ = ∑ j, r j / r i₀ * y j := by
    rw [hM₀]
    simp [mulVec, dotProduct, S]
  have hother : ∀ w i, (i, w) ≠ (i₀, w₀) → ‖(B w *ᵥ emb w x) i‖ ≤ δ := by
    intro w i hne
    have := hbox w i
    by_cases hw : w = w₀
    · subst hw
      have hi : i ≠ i₀ := fun h => hne (by rw [h])
      have e : (M w *ᵥ emb w x) i = (B w *ᵥ emb w x) i := by
        rw [hM₀]
        simp [mulVec, dotProduct, S, y, updateRow_ne hi, one_apply]
      rw [e] at this
      simpa [ρ, hi] using this
    · simpa [M, ρ, hw] using this
  have hy : y i₀ = (M w₀ *ᵥ emb w₀ x) i₀ - ∑ j ∈ Finset.univ.erase i₀, r j / r i₀ * y j := by
    rw [hu, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), div_self hr0]
    ring
  have hi₀b : ‖y i₀‖ ≤ ‖(M w₀ *ᵥ emb w₀ x) i₀‖ + N * δ := by
    rw [hy]
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ δ fun j hj => ?_).trans ?_)
    · rw [norm_mul, norm_div]
      calc ‖r j‖ / ‖r i₀‖ * ‖y j‖ ≤ 1 * δ := by
            gcongr
            · exact div_le_one_of_le₀ (hi₀ j) (norm_nonneg _)
            · exact hother w₀ j (by simp [(Finset.mem_erase.mp hj).1])
        _ = δ := one_mul δ
    · rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ hδ.le
      simp
  refine ⟨x, hx, fun hax => ?_, fun w i => ?_⟩
  · have hu0 : (M w₀ *ᵥ emb w₀ x) i₀ = 0 := by
      rw [hu]
      have : r ⬝ᵥ y = 0 := by
        rw [dotProduct_mulVec, vecMul_vecMul, nonsing_inv_mul _ (hB w₀), vecMul_one]
        simpa [dotProduct, emb] using congrArg w₀.embedding hax
      simp only [div_mul_eq_mul_div, ← Finset.sum_div]
      rw [show ∑ j, r j * y j = r ⬝ᵥ y from rfl, this, zero_div]
    have hall : ∀ w i, ‖(B w *ᵥ emb w x) i‖ ≤ (N + 1) * δ := fun w i => by
      by_cases h : (i, w) = (i₀, w₀)
      · cases h
        refine hi₀b.trans ?_
        rw [hu0, norm_zero]
        linarith
      · exact (hother w i h).trans (le_mul_of_one_le_left hδ.le (by simp))
    have : ∑ w, ∑ i, ‖(B w *ᵥ emb w x) i‖ ^ 2 ≤ ∑ _w : InfinitePlace K, ∑ _i : Fin N, ((N + 1) * δ) ^ 2 :=
      Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hall w i) 2
    have e : ((N + 1 : ℝ) * δ) ^ 2 = c / (2 * (m + 1)) := by
      simp only [δ]
      rw [mul_div_cancel₀ _ (by positivity), Real.sq_sqrt (by positivity)]
    rw [e] at this
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc] at this
    have hm : (Fintype.card (InfinitePlace K) : ℝ) * N = m := by simp [m]
    rw [hm] at this
    have h2 : (m : ℝ) * (c / (2 * (m + 1))) < c := by
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith
    linarith [hmin x hx hx0]
  · by_cases h : (i, w) = (i₀, w₀)
    · cases h
      refine hi₀b.trans ?_
      have := hbox w₀ i₀
      simp only [ρ, if_pos] at this
      nlinarith
    · refine (hother w i h).trans ?_
      have h1 : 1 ≤ R := le_max_left _ _
      have : (0 : ℝ) ≤ N * δ := by positivity
      linarith

end ArtinGaloisProofs.z4mahler
