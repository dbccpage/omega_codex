import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.MumfordTateGroup.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaSeries.Holomorphy
import Gln.AbelianVarieties.MumfordTate.TateForms.Motives.TateHodgeTensors.FieldExtension

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

attribute [-simp] Fin.natAdd_eq_addNat

section lmC66
variable {T : Type} [Fintype T] [DecidableEq T]

noncomputable def blockCoordEquiv (g : ℕ) (T : Type) [Fintype T] : Fin g × T ≃ Fin (g * Fintype.card T) :=
  (Equiv.prodCongr (Equiv.refl _) (Fintype.equivFin T)).trans finProdFinEquiv

noncomputable def doubledBlockCoordEquiv (g : ℕ) (T : Type) [Fintype T] :
    Fin (g + g) × T ≃ Fin (g * Fintype.card T + g * Fintype.card T) :=
  (Equiv.prodCongr finSumFinEquiv.symm (Equiv.refl T)).trans
    ((Equiv.sumProdDistrib _ _ _).trans
      ((Equiv.sumCongr (blockCoordEquiv g T) (blockCoordEquiv g T)).trans finSumFinEquiv))

@[simp] theorem doubledBlockCoordEquiv_castAdd (a : Fin g) (t : T) :
    doubledBlockCoordEquiv g T (Fin.castAdd g a, t) = Fin.castAdd (g * Fintype.card T) (blockCoordEquiv g T (a, t)) := by
  simp [doubledBlockCoordEquiv]

@[simp] theorem doubledBlockCoordEquiv_natAdd (a : Fin g) (t : T) :
    doubledBlockCoordEquiv g T (Fin.natAdd g a, t) = Fin.natAdd (g * Fintype.card T) (blockCoordEquiv g T (a, t)) := by
  simp [doubledBlockCoordEquiv]

theorem matrix_ext_doubledBlockCoordEquiv {S : Type} {A B : Mat S (g * Fintype.card T + g * Fintype.card T)}
    (h : ∀ p p', A (doubledBlockCoordEquiv g T p) (doubledBlockCoordEquiv g T p') = B (doubledBlockCoordEquiv g T p) (doubledBlockCoordEquiv g T p')) :
    A = B := by
  ext i j
  obtain ⟨p, rfl⟩ := (doubledBlockCoordEquiv g T).surjective i
  obtain ⟨p', rfl⟩ := (doubledBlockCoordEquiv g T).surjective j
  exact h p p'

theorem matrix_ext_blockCoordEquiv {S : Type} {A B : Mat S (g * Fintype.card T)}
    (h : ∀ p p', A (blockCoordEquiv g T p) (blockCoordEquiv g T p') = B (blockCoordEquiv g T p) (blockCoordEquiv g T p')) :
    A = B := by
  ext i j
  obtain ⟨p, rfl⟩ := (blockCoordEquiv g T).surjective i
  obtain ⟨p', rfl⟩ := (blockCoordEquiv g T).surjective j
  exact h p p'

theorem reindex_blockDiagonal_double_apply {S : Type} [Zero S] (M : T → Mat S (g + g)) (p p' : Fin (g + g) × T) :
    reindex (doubledBlockCoordEquiv g T) (doubledBlockCoordEquiv g T) (blockDiagonal M) (doubledBlockCoordEquiv g T p) (doubledBlockCoordEquiv g T p') =
      blockDiagonal M p p' := by
  simp [reindex_apply]

theorem reindex_blockDiagonal_single_apply {S : Type} [Zero S] (M : T → Mat S g) (p p' : Fin g × T) :
    reindex (blockCoordEquiv g T) (blockCoordEquiv g T) (blockDiagonal M) (blockCoordEquiv g T p) (blockCoordEquiv g T p') =
      blockDiagonal M p p' := by
  simp [reindex_apply]

noncomputable def reindexedBlockDiagonalHom (S : Type) [CommRing S] :
    (T → Mat S (g + g)) →+* Mat S (g * Fintype.card T + g * Fintype.card T) :=
  (reindexAlgEquiv S S (doubledBlockCoordEquiv g T)).toRingEquiv.toRingHom.comp
    (blockDiagonalRingHom (Fin (g + g)) T S)

theorem reindexedBlockDiagonalHom_eq {S : Type} [CommRing S] (M : T → Mat S (g + g)) :
    reindexedBlockDiagonalHom S M = reindex (doubledBlockCoordEquiv g T) (doubledBlockCoordEquiv g T) (blockDiagonal M) := rfl

theorem reindexedBlockDiagonalHom_transpose {S : Type} [CommRing S] (M : T → Mat S (g + g)) :
    (reindexedBlockDiagonalHom S M)ᵀ = reindexedBlockDiagonalHom S (fun t => (M t)ᵀ) := by
  rw [reindexedBlockDiagonalHom_eq, reindexedBlockDiagonalHom_eq, transpose_reindex, blockDiagonal_transpose]

theorem reindexedBlockDiagonalHom_map {S S' : Type} [CommRing S] [CommRing S'] (f : S → S') (hf : f 0 = 0)
    (M : T → Mat S (g + g)) : (reindexedBlockDiagonalHom S M).map f = reindexedBlockDiagonalHom S' (fun t => (M t).map f) := by
  apply matrix_ext_doubledBlockCoordEquiv; intro p p'
  simp only [map_apply, reindexedBlockDiagonalHom_eq, reindex_blockDiagonal_double_apply, blockDiagonal_apply]
  split_ifs <;> simp [hf]

theorem smul_reindexedBlockDiagonalHom {S : Type} [CommRing S] (c : S) (M : T → Mat S (g + g)) :
    c • reindexedBlockDiagonalHom S M = reindexedBlockDiagonalHom S (fun t => c • M t) := by
  apply matrix_ext_doubledBlockCoordEquiv; intro p p'
  simp only [Matrix.smul_apply, reindexedBlockDiagonalHom_eq, reindex_blockDiagonal_double_apply, blockDiagonal_apply]
  split_ifs <;> simp

theorem blockDiagonal_symplecticForm (S : Type) [CommRing S] :
    reindexedBlockDiagonalHom S (fun _ : T => StandardAlternatingMatrix₂ S g) = StandardAlternatingMatrix₂ S (g * Fintype.card T) := by
  apply matrix_ext_doubledBlockCoordEquiv; rintro ⟨i, t⟩ ⟨j, s⟩
  rw [reindexedBlockDiagonalHom_eq, reindex_blockDiagonal_double_apply, blockDiagonal_apply]
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp [StandardAlternatingMatrix₂, one_apply, (blockCoordEquiv g T).injective.eq_iff] <;> split_ifs <;> simp_all

theorem isSymplectic_blockDiagonal {S : Type} [CommRing S] (K : T → Mat S (g + g)) (hK : ∀ t, IsSymplecticMatrix (K t)) :
    IsSymplecticMatrix (reindexedBlockDiagonalHom S K) := by
  unfold IsSymplecticMatrix
  rw [← blockDiagonal_symplecticForm, reindexedBlockDiagonalHom_transpose, ← map_mul, ← map_mul]
  congr 1; funext t; exact hK t

theorem complexStructure_blockDiagonal₂ (K : T → Mat ℝ (g + g)) (hK : ∀ t, IsSymplecticMatrix (K t)) :
    FrameComplexStructure₅ (reindexedBlockDiagonalHom ℝ K) = reindexedBlockDiagonalHom ℝ (fun t => FrameComplexStructure₅ (K t)) := by
  rw [complexStructure_eq_mul_transpose_mul (isSymplectic_blockDiagonal K hK)]
  simp_rw [complexStructure_eq_mul_transpose_mul (hK _)]
  rw [← blockDiagonal_symplecticForm, reindexedBlockDiagonalHom_transpose, ← map_mul, ← map_mul]
  rfl

theorem mulVec_doubledBlockCoordEquiv {S : Type} [CommRing S] (U : T → Mat S (g + g))
    (m : Fin (g * Fintype.card T + g * Fintype.card T) → S) (t : T) :
    (fun j => (reindexedBlockDiagonalHom S U *ᵥ m) (doubledBlockCoordEquiv g T (j, t))) = U t *ᵥ fun j => m (doubledBlockCoordEquiv g T (j, t)) := by
  funext j
  simp only [mulVec, dotProduct]
  rw [← (doubledBlockCoordEquiv g T).sum_comp, Fintype.sum_prod_type]
  simp only [reindexedBlockDiagonalHom_eq, reindex_blockDiagonal_double_apply, blockDiagonal_apply, ite_mul, zero_mul]
  simp [Finset.sum_ite_eq]

theorem mulVec_blockCoordEquiv (Ω : T → Mat ℂ g) (v : Fin (g * Fintype.card T) → ℂ) (t : T) :
    (fun a => (reindex (blockCoordEquiv g T) (blockCoordEquiv g T) (blockDiagonal Ω) *ᵥ v) (blockCoordEquiv g T (a, t))) =
      Ω t *ᵥ fun a => v (blockCoordEquiv g T (a, t)) := by
  funext a
  simp only [mulVec, dotProduct]
  rw [← (blockCoordEquiv g T).sum_comp, Fintype.sum_prod_type]
  simp only [reindex_blockDiagonal_single_apply, blockDiagonal_apply, ite_mul, zero_mul]
  simp [Finset.sum_ite_eq]

theorem dotProduct_eq_sum_blocks (u v : Fin (g * Fintype.card T) → ℂ) :
    u ⬝ᵥ v = ∑ t, (fun a => u (blockCoordEquiv g T (a, t))) ⬝ᵥ (fun a => v (blockCoordEquiv g T (a, t))) := by
  simp only [dotProduct]
  rw [← (blockCoordEquiv g T).sum_comp, Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem tsum_pi_prod_eq_prod_tsum {ι : Type} (f : T → ι → ℂ) :
    ∑' l : T → ι, ∏ t, f t (l t) = ∏ t, ∑' a, f t a := by
  classical
  by_cases hs : ∀ t, Summable (f t)
  · have hn : ∀ t, Summable (fun a => ‖f t a‖) := fun t => summable_norm_iff.mpr (hs t)
    have hF : Summable (fun l : T → ι => ∏ t, f t (l t)) := by
      apply Summable.of_norm
      apply summable_of_sum_le (c := ∏ t, ∑' a, ‖f t a‖) (fun l => norm_nonneg _)
      intro u
      let s : Finset ι := u.biUnion (fun l => Finset.univ.image l)
      calc ∑ l ∈ u, ‖∏ t, f t (l t)‖
          ≤ ∑ l ∈ Fintype.piFinset (fun _ : T => s), ‖∏ t, f t (l t)‖ := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro l hl
              exact Fintype.mem_piFinset.2 fun t =>
                Finset.mem_biUnion.2 ⟨l, hl, Finset.mem_image_of_mem _ (Finset.mem_univ t)⟩
            · intro _ _ _; exact norm_nonneg _
        _ = ∏ t, ∑ a ∈ s, ‖f t a‖ := by
            simp_rw [norm_prod]; rw [Finset.prod_univ_sum]
        _ ≤ ∏ t, ∑' a, ‖f t a‖ := by
            apply Finset.prod_le_prod₀
            · intro _ _; exact Finset.sum_nonneg fun _ _ => norm_nonneg _
            · intro t _; exact (hn t).sum_le_tsum s (fun _ _ => norm_nonneg _)
    have h1 : Filter.Tendsto (fun u : Finset (T → ι) => ∑ l ∈ u, ∏ t, f t (l t)) Filter.atTop
        (nhds (∑' l : T → ι, ∏ t, f t (l t))) := hF.hasSum
    have h2 : Filter.Tendsto (fun s : Finset ι => Fintype.piFinset (fun _ : T => s))
        Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro u
      refine ⟨u.biUnion (fun l => Finset.univ.image l), fun s hs l hl => ?_⟩
      exact Fintype.mem_piFinset.2 fun t =>
        hs (Finset.mem_biUnion.2 ⟨l, hl, Finset.mem_image_of_mem _ (Finset.mem_univ t)⟩)
    have h4 : Filter.Tendsto (fun s : Finset ι => ∏ t, ∑ a ∈ s, f t a) Filter.atTop
        (nhds (∏ t, ∑' a, f t a)) :=
      tendsto_finset_prod _ (fun t _ => (hs t).hasSum)
    have h5 : (fun s : Finset ι => ∏ t, ∑ a ∈ s, f t a) =
        (fun u : Finset (T → ι) => ∑ l ∈ u, ∏ t, f t (l t)) ∘
          (fun s : Finset ι => Fintype.piFinset (fun _ : T => s)) := by
      funext s; simp only [Function.comp]; rw [Finset.prod_univ_sum]
    rw [h5] at h4
    exact tendsto_nhds_unique (h1.comp h2) h4
  · push_neg at hs
    obtain ⟨t₁, ht₁⟩ := hs
    rw [Finset.prod_eq_zero (Finset.mem_univ t₁) (tsum_eq_zero_of_not_summable ht₁)]
    by_cases hz : ∃ t₂, ∀ a, f t₂ a = 0
    · obtain ⟨t₂, h⟩ := hz
      have : (fun l : T → ι => ∏ t, f t (l t)) = fun _ => 0 := by
        funext l; exact Finset.prod_eq_zero (Finset.mem_univ t₂) (h _)
      rw [this, tsum_zero]
    · push_neg at hz
      choose a ha using hz
      apply tsum_eq_zero_of_not_summable
      intro hF
      apply ht₁
      have hc := hF.comp_injective (Function.update_injective a t₁)
      set C := ∏ t ∈ Finset.univ.erase t₁, f t (a t) with hCdef
      have hC : C ≠ 0 := Finset.prod_ne_zero_iff.2 fun t _ => ha t
      have hfun : ((fun l : T → ι => ∏ t, f t (l t)) ∘ Function.update a t₁) = fun b => C * f t₁ b := by
        funext b
        simp only [Function.comp]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t₁), mul_comm]
        congr 1
        · refine Finset.prod_congr rfl fun t ht => ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase ht)]
        · simp
      rw [hfun] at hc
      have := hc.mul_left C⁻¹
      simpa [← mul_assoc, inv_mul_cancel₀ hC] using this

theorem theta_blockDiagonal_eq_prod (Ω : T → Mat ℂ g) (x : Fin (g * Fintype.card T + g * Fintype.card T) → ℝ) :
    thetaConstantWithChar (reindex (blockCoordEquiv g T) (blockCoordEquiv g T) (blockDiagonal Ω)) x =
      ∏ t, thetaConstantWithChar (Ω t) (fun j => x (doubledBlockCoordEquiv g T (j, t))) := by
  let e : (T → Fin g → ℤ) ≃ (Fin (g * Fintype.card T) → ℤ) :=
    (Equiv.curry T (Fin g) ℤ).symm.trans
      (Equiv.arrowCongr ((Equiv.prodComm T (Fin g)).trans (blockCoordEquiv g T)) (Equiv.refl ℤ))
  have he : ∀ Λ a t, e Λ (blockCoordEquiv g T (a, t)) = Λ t a := by
    intro Λ a t; simp [e, Equiv.arrowCongr_apply]
  unfold thetaConstantWithChar
  refine (e.tsum_eq _).symm.trans (Eq.trans ?_ (tsum_pi_prod_eq_prod_tsum _))
  congr 1; funext Λ
  beta_reduce
  have hu : ∀ t, (fun a => (zc (e Λ) + rc (fs x)) (blockCoordEquiv g T (a, t))) =
      zc (Λ t) + rc (fs fun j => x (doubledBlockCoordEquiv g T (j, t))) := by
    intro t; funext a; simp [zc, rc, fs, he]
  have hw : ∀ t, (fun a => ((2 : ℂ) • zc (e Λ) + rc (fs x)) (blockCoordEquiv g T (a, t))) =
      (2 : ℂ) • zc (Λ t) + rc (fs fun j => x (doubledBlockCoordEquiv g T (j, t))) := by
    intro t; funext a; simp [zc, rc, fs, he]
  have hv : ∀ t, (fun a => rc (sn x) (blockCoordEquiv g T (a, t))) =
      rc (sn fun j => x (doubledBlockCoordEquiv g T (j, t))) := by
    intro t; funext a; simp [rc, sn]
  rw [← Complex.exp_sum]
  congr 1
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_add_distrib, dotProduct_eq_sum_blocks, dotProduct_eq_sum_blocks]
  congr 1
  · refine Finset.sum_congr rfl fun t _ => ?_
    rw [mulVec_blockCoordEquiv, hu t]
  · refine Finset.sum_congr rfl fun t _ => ?_
    rw [hw t, hv t]

theorem per_reindexedBlockDiagonalHom (K : T → Mat ℝ (g + g)) (hK : ∀ t, IsSymplecticMatrix (K t)) :
    per (cx (reindexedBlockDiagonalHom ℝ K)) =
      reindex (blockCoordEquiv g T) (blockCoordEquiv g T) (blockDiagonal fun t => per (cx (K t))) := by
  have hB : (NormalizedPeriodMatrix (I • (1 : Mat ℂ (g * Fintype.card T))) * cx (reindexedBlockDiagonalHom ℝ K)).submatrix id
      (Fin.natAdd (g * Fintype.card T)) = reindex (blockCoordEquiv g T) (blockCoordEquiv g T) (blockDiagonal
        fun t => (NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) * cx (K t)).submatrix id (Fin.natAdd g)) := by
    apply matrix_ext_blockCoordEquiv; rintro ⟨a, t⟩ ⟨b, s⟩
    rw [reindex_blockDiagonal_single_apply, blockDiagonal_apply]
    simp only [submatrix_apply, id, basePeriodMatrix_mul_complexify_apply]
    rw [← doubledBlockCoordEquiv_castAdd, ← doubledBlockCoordEquiv_natAdd, ← doubledBlockCoordEquiv_natAdd, reindexedBlockDiagonalHom_eq, reindex_blockDiagonal_double_apply,
      reindex_blockDiagonal_double_apply, blockDiagonal_apply, blockDiagonal_apply]
    split_ifs <;> simp
  have hA : (NormalizedPeriodMatrix (I • (1 : Mat ℂ (g * Fintype.card T))) * cx (reindexedBlockDiagonalHom ℝ K)).submatrix id
      (Fin.castAdd (g * Fintype.card T)) = reindex (blockCoordEquiv g T) (blockCoordEquiv g T) (blockDiagonal
        fun t => (NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) * cx (K t)).submatrix id (Fin.castAdd g)) := by
    apply matrix_ext_blockCoordEquiv; rintro ⟨a, t⟩ ⟨b, s⟩
    rw [reindex_blockDiagonal_single_apply, blockDiagonal_apply]
    simp only [submatrix_apply, id, basePeriodMatrix_mul_complexify_apply]
    rw [← doubledBlockCoordEquiv_castAdd, ← doubledBlockCoordEquiv_castAdd, ← doubledBlockCoordEquiv_natAdd, reindexedBlockDiagonalHom_eq, reindex_blockDiagonal_double_apply,
      reindex_blockDiagonal_double_apply, blockDiagonal_apply, blockDiagonal_apply]
    split_ifs <;> simp
  have hinv : (blockDiagonal fun t => (NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) * cx (K t)).submatrix id
      (Fin.natAdd g))⁻¹ = blockDiagonal fun t => ((NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) * cx (K t)).submatrix id
      (Fin.natAdd g))⁻¹ := by
    apply inv_eq_left_inv
    rw [← blockDiagonal_mul, ← blockDiagonal_one]
    congr 1; funext t
    exact nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (isUnit_submatrix_and_siegel_period_of_isSp (hK t)).1)
  unfold per
  rw [hB, hA, inv_reindex, hinv, reindex_apply, reindex_apply, reindex_apply,
    submatrix_mul_equiv, ← blockDiagonal_mul]

theorem small_finset_prod {J : Type} (s : Finset J) {H : J → ℝ} {x : J → ℂ}
    (h : ∀ j ∈ s, IsSmallAlgebraicInteger (H j) (x j)) : IsSmallAlgebraicInteger (∏ j ∈ s, H j) (∏ j ∈ s, x j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact ⟨isIntegral_one, fun σ => by simp⟩
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    exact IsSmallAlgebraicInteger.mul (h j (Finset.mem_insert_self _ _))
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem zmod_eq_of_rootOfUnity_pow_val_eq {N : ℕ} (hN : N ≠ 0) {a b : ZMod N}
    (h : ee (1 / N) ^ a.val = ee (1 / N) ^ b.val) : a = b := by
  haveI : NeZero N := ⟨hN⟩
  have hp : IsPrimitiveRoot (ee (1 / N)) N := by
    have := Complex.isPrimitiveRoot_exp N hN
    convert this using 1
    unfold ee; congr 1; push_cast; ring
  exact ZMod.val_injective _ (hp.pow_inj (ZMod.val_lt a) (ZMod.val_lt b) h)

theorem two_mul_sq_dvd_sub_of_expTwoPiI_eq {N : ℕ} (hN : N ≠ 0) {a b : ℤ}
    (h : ee ((a : ℝ) / (2 * (N : ℝ) ^ 2)) = ee ((b : ℝ) / (2 * (N : ℝ) ^ 2))) :
    (2 * (N : ℤ) ^ 2) ∣ a - b := by
  unfold ee at h
  rw [Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨k, hk⟩ := h
  have hπ : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have hN2 : (2 * (N : ℂ) ^ 2) ≠ 0 :=
    mul_ne_zero two_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 hN))
  push_cast at hk
  have h2 : (a : ℂ) / (2 * N ^ 2) = (b : ℂ) / (2 * N ^ 2) + k := by
    apply mul_left_cancel₀ hπ; rw [hk]; ring
  have h3 : ((a : ℂ) - b) / (2 * N ^ 2) = k := by rw [sub_div]; linear_combination h2
  rw [div_eq_iff hN2] at h3
  refine ⟨k, ?_⟩
  apply Int.cast_injective (α := ℂ)
  push_cast
  linear_combination h3

end lmC66

end MumfordTateTateForms
