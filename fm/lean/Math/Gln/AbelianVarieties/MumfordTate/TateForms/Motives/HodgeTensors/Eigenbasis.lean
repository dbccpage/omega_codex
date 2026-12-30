import Gln.AbelianVarieties.MumfordTate.TateForms.Motives.HodgeTensors.Defs

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

theorem linearIndependent_real_of_span_eq_top {b : Fin (g + g) → Fin g → ℂ} (hb : Submodule.span ℝ (Set.range b) = ⊤) :
    LinearIndependent ℝ b := by
  apply linearIndependent_of_top_le_span_of_card_eq_finrank hb.ge
  simp [Module.finrank_pi_fintype, Complex.finrank_real_complex]
  omega

theorem existsUnique_hodgeMatrix {b : Fin (g + g) → Fin g → ℂ}
    (hb : Submodule.span ℝ (Set.range b) = ⊤) (z : ℂ) : ∃! h, IsHodgeMatrix b z h := by
  have li := linearIndependent_real_of_span_eq_top hb
  have hex : ∀ j, ∃ c : Fin (g + g) → ℝ, ∑ i, c i • b i = z • b j := by
    intro j
    have : z • b j ∈ Submodule.span ℝ (Set.range b) := hb ▸ Submodule.mem_top
    exact (Submodule.mem_span_range_iff_exists_fun ℝ).1 this
  choose c hc using hex
  refine ⟨Matrix.of fun i j => c j i, fun j => by simpa using (hc j).symm, ?_⟩
  intro h' hh'
  ext i j
  have e : ∑ i, (h' i j - c j i) • b i = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [← hh' j, hc j, sub_self]
  simpa [sub_eq_zero] using Fintype.linearIndependent_iff.1 li _ e i

theorem lmC8_isRoot {m : ℕ} (c : Matrix (Fin m) (Fin m) ℂ) (μ : ℂ) (w : Fin m → ℂ) (hw : w ≠ 0)
    (h : c *ᵥ w = μ • w) : c.charpoly.IsRoot μ := by
  rw [Polynomial.IsRoot, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨w, hw, ?_⟩
  rw [Matrix.sub_mulVec, h]
  ext k
  simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]

theorem exists_eigenvector_of_charpoly_eval_eq_zero {K : Type*} [Field K] {m : ℕ} (M : Matrix (Fin m) (Fin m) K) (t : K)
    (h : M.charpoly.eval t = 0) : ∃ w, w ≠ 0 ∧ M *ᵥ w = t • w := by
  rw [Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff] at h
  obtain ⟨w, hw, hw'⟩ := h
  refine ⟨w, hw, ?_⟩
  rw [Matrix.sub_mulVec, sub_eq_zero] at hw'
  rw [← hw']
  ext k
  simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]

theorem lmC8_le {m : ℕ} (c : Matrix (Fin m) (Fin m) ℂ) (S : Finset (Fin n)) (μ : Fin n → ℂ)
    (hμ : Function.Injective μ) (h : ∀ i ∈ S, c.charpoly.IsRoot (μ i)) :
    S.val.map μ ≤ c.charpoly.roots := by
  rw [Multiset.le_iff_subset (S.nodup.map hμ)]
  intro x hx
  obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 hx
  exact (Polynomial.mem_roots (Matrix.charpoly_monic c).ne_zero).2 (h i hi)

theorem lmC8_card {m : ℕ} (c : Matrix (Fin m) (Fin m) ℂ) (S : Finset (Fin n)) (μ : Fin n → ℂ)
    (hμ : Function.Injective μ) (h : ∀ i ∈ S, c.charpoly.IsRoot (μ i)) : S.card ≤ m := by
  have h1 := Multiset.card_le_card (lmC8_le c S μ hμ h)
  rw [Multiset.card_map] at h1
  have h2 := Polynomial.card_roots' c.charpoly
  rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at h2
  exact h1.trans h2

theorem lmC8_eq {m : ℕ} (c : Matrix (Fin m) (Fin m) ℂ) (S : Finset (Fin n)) (μ : Fin n → ℂ)
    (hμ : Function.Injective μ) (h : ∀ i ∈ S, c.charpoly.IsRoot (μ i)) (hcard : S.card = m) :
    c.charpoly = ∏ i ∈ S, (Polynomial.X - Polynomial.C (μ i)) := by
  have hle := lmC8_le c S μ hμ h
  have hdeg : c.charpoly.natDegree = m := by simp
  have heq : S.val.map μ = c.charpoly.roots := Multiset.eq_of_le_of_card_le hle (by
    rw [Multiset.card_map]
    exact (Polynomial.card_roots' _).trans (hdeg.trans hcard.symm).le)
  have hp := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (Matrix.charpoly_monic c)
    (by rw [← heq, Multiset.card_map, hdeg]; exact hcard)
  conv_lhs => rw [← hp, ← heq]
  rw [Finset.prod_eq_multiset_prod, Multiset.map_map]
  rfl

theorem lmC8_inj {b : Fin (g + g) → Fin g → ℂ} (li : LinearIndependent ℝ b) (x : Fin (g + g) → ℂ)
    (h1 : Matrix.of (fun k j => b j k) *ᵥ x = 0)
    (h2 : (Matrix.of (fun k j => b j k)).map (starRingEnd ℂ) *ᵥ x = 0) : x = 0 := by
  have key : ∀ y : Fin (g + g) → ℝ,
      Matrix.of (fun k j => b j k) *ᵥ (fun j => (y j : ℂ)) = 0 → y = 0 := by
    intro y hy
    have hs : ∑ j, y j • b j = 0 := by
      ext k
      have := congrFun hy k
      simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, Complex.real_smul, mul_comm] using this
    funext j
    exact Fintype.linearIndependent_iff.1 li y hs j
  have h3 : Matrix.of (fun k j => b j k) *ᵥ (fun j => starRingEnd ℂ (x j)) = 0 := by
    ext k
    have := congrArg (starRingEnd ℂ) (congrFun h2 k)
    simpa [Matrix.mulVec, dotProduct, map_sum, map_mul] using this
  have hre := key (fun j => (x j).re) (by
    have e : (fun j => ((x j).re : ℂ)) = (2⁻¹ : ℂ) • (x + fun j => starRingEnd ℂ (x j)) := by
      ext j
      rw [Pi.smul_apply, Pi.add_apply, Complex.re_eq_add_conj, smul_eq_mul]
      ring
    rw [e, Matrix.mulVec_smul, Matrix.mulVec_add, h1, h3]
    simp)
  have him := key (fun j => (x j).im) (by
    have e : (fun j => ((x j).im : ℂ)) = (2 * I)⁻¹ • (x - fun j => starRingEnd ℂ (x j)) := by
      ext j
      rw [Pi.smul_apply, Pi.sub_apply, Complex.im_eq_sub_conj, smul_eq_mul]
      ring
    rw [e, Matrix.mulVec_smul, Matrix.mulVec_sub, h1, h3]
    simp)
  funext j
  apply Complex.ext
  · simpa using congrFun hre j
  · simpa using congrFun him j

theorem nonempty_eigen {b : Fin (g + g) → Fin g → ℂ} (hb : Submodule.span ℝ (Set.range b) = ⊤)
    {a : Matrix (Fin g) (Fin g) ℂ} {α : Matrix (Fin (g + g)) (Fin (g + g)) ℤ}
    (ha : ∀ j, a *ᵥ b j = ∑ i, α i j • b i)
    (sep : (α.map (Int.cast : ℤ → ℚ)).charpoly.Separable) : Nonempty (Eigen b a α) := by
  classical
  haveI : IsAlgClosed Qb := IsAlgClosure.isAlgClosed ℚ
  have li := linearIndependent_real_of_span_eq_top hb
  set p := (α.map (Int.cast : ℤ → ℚ)).charpoly with hp
  have hp0 : p ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  set pQ := p.map (algebraMap ℚ Qb) with hpQ
  have hnd : pQ.roots.Nodup := Polynomial.nodup_roots sep.map
  have hcr : pQ.roots.card = g + g := by
    rw [IsAlgClosed.card_roots_eq_natDegree, Polynomial.natDegree_map, hp,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hR : Fintype.card pQ.roots.toFinset = Fintype.card (Fin (g + g)) := by
    rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup hnd, hcr, Fintype.card_fin]
  let e := Fintype.equivOfCardEq hR
  let lam : Fin (g + g) → Qb := fun i => (e.symm i : Qb)
  have hlam : Function.Injective lam := Subtype.val_injective.comp e.symm.injective
  have hroot : ∀ i, Polynomial.aeval (lam i) p = 0 := by
    intro i
    have hm : lam i ∈ pQ.roots := Multiset.mem_toFinset.1 (e.symm i).2
    rw [hpQ, Polynomial.mem_roots_map hp0] at hm
    rw [Polynomial.aeval_def]
    exact hm
  set E := IntermediateField.adjoin ℚ (Set.range lam) with hE
  let ℓ : Fin (g + g) → E := fun i => ⟨lam i, IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self i)⟩
  have hev : ∀ i, (α.map (Int.cast : ℤ → E)).charpoly.eval (ℓ i) = 0 := by
    intro i
    have hmap : α.map (Int.cast : ℤ → E) = (α.map (Int.cast : ℤ → ℚ)).map (algebraMap ℚ E) := by
      ext r s
      simp
    rw [hmap, Matrix.charpoly_map, Polynomial.eval_map, ← Polynomial.aeval_def, ← hp]
    rw [← Polynomial.aeval_algebraMap_eq_zero_iff_of_injective (B := Qb) (algebraMap E Qb).injective]
    exact hroot i
  choose w hw0 hweig using fun i => exists_eigenvector_of_charpoly_eval_eq_zero (α.map (Int.cast : ℤ → E)) (ℓ i) (hev i)
  let v : Matrix (Fin (g + g)) (Fin (g + g)) Qb := Matrix.of fun r i => (w i r : Qb)
  have hcolQ : ∀ i, α.map (Int.cast : ℤ → Qb) *ᵥ (fun r => (w i r : Qb)) =
      lam i • fun r => (w i r : Qb) := by
    intro i
    funext r
    have := congrArg (algebraMap E Qb) (congrFun (hweig i) r)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, map_sum,
      map_mul, map_intCast, IntermediateField.algebraMap_apply] at this ⊢
    exact this
  have hwne : ∀ i, (fun r => (w i r : Qb)) ≠ 0 := by
    intro i hz
    apply hw0 i
    funext r
    have := congrFun hz r
    simpa using this
  have hdet : v.det ≠ 0 := by
    have hli : LinearIndependent Qb v.col := by
      refine Module.End.eigenvectors_linearIndependent' (Matrix.toLin' (α.map (Int.cast : ℤ → Qb)))
        lam hlam v.col (fun i => ?_)
      rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
      exact ⟨hcolQ i, hwne i⟩
    exact (Matrix.isUnit_iff_isUnit_det v).1 (Matrix.linearIndependent_cols_iff_isUnit.1 hli) |>.ne_zero
  let B : Matrix (Fin g) (Fin (g + g)) ℂ := Matrix.of fun k j => b j k
  let Bc := B.map (starRingEnd ℂ)
  let αC := α.map (Int.cast : ℤ → ℂ)
  have hAB : a * B = B * αC := by
    refine Matrix.ext fun k j => ?_
    have := congrFun (ha j) k
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, zsmul_eq_mul] at this
    simp only [B, αC, Matrix.mul_apply, Matrix.of_apply, Matrix.map_apply]
    rw [this]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hAB' : a.map (starRingEnd ℂ) * Bc = Bc * αC := by
    have h1 := congrArg (fun M => M.map (starRingEnd ℂ)) hAB
    simp only [Matrix.map_mul] at h1
    have hαC : αC.map (starRingEnd ℂ) = αC := Matrix.ext fun r s => by simp [αC]
    rw [hαC] at h1
    exact h1
  let cC : Fin (g + g) → Fin (g + g) → ℂ := fun i r => ((w i r : Qb) : ℂ)
  let μ : Fin (g + g) → ℂ := fun i => (lam i : ℂ)
  have hμ : Function.Injective μ := Subtype.val_injective.comp hlam
  have hcolC : ∀ i, αC *ᵥ cC i = μ i • cC i := by
    intro i
    funext r
    have := congrArg (algebraMap Qb ℂ) (congrFun (hcolQ i) r)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, map_sum,
      map_mul, map_intCast, IntermediateField.algebraMap_apply] at this
    simp only [αC, cC, μ, Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul]
    exact this
  have hcne : ∀ i, cC i ≠ 0 := by
    intro i hz
    apply hwne i
    funext r
    exact Subtype.ext (congrFun hz r)
  let Φ : Finset (Fin (g + g)) := Finset.univ.filter fun i => B *ᵥ cC i ≠ 0
  let Ψ : Finset (Fin (g + g)) := Finset.univ.filter fun i => Bc *ᵥ cC i ≠ 0
  have hΦ : ∀ i ∈ Φ, a.charpoly.IsRoot (μ i) := by
    intro i hi
    refine lmC8_isRoot a _ _ (Finset.mem_filter.1 hi).2 ?_
    rw [Matrix.mulVec_mulVec, hAB, ← Matrix.mulVec_mulVec, hcolC, Matrix.mulVec_smul]
  have hΨ : ∀ i ∈ Ψ, (a.map (starRingEnd ℂ)).charpoly.IsRoot (μ i) := by
    intro i hi
    refine lmC8_isRoot _ _ _ (Finset.mem_filter.1 hi).2 ?_
    rw [Matrix.mulVec_mulVec, hAB', ← Matrix.mulVec_mulVec, hcolC, Matrix.mulVec_smul]
  have cΦ := lmC8_card a Φ μ hμ hΦ
  have cΨ := lmC8_card _ Ψ μ hμ hΨ
  have hunion : Φ ∪ Ψ = Finset.univ := by
    refine Finset.eq_univ_of_forall fun i => ?_
    rw [Finset.mem_union]
    by_contra hc
    push_neg at hc
    have h1 : B *ᵥ cC i = 0 := by simpa [Φ] using hc.1
    have h2 : Bc *ᵥ cC i = 0 := by simpa [Ψ] using hc.2
    exact hcne i (lmC8_inj li _ h1 h2)
  have hcount := Finset.card_union_add_card_inter Φ Ψ
  rw [hunion, Finset.card_univ, Fintype.card_fin] at hcount
  have hΦg : Φ.card = g := by omega
  have hinter : (Φ ∩ Ψ).card = 0 := by omega
  have hdisj : ∀ i ∈ Φ, Bc *ᵥ cC i = 0 := by
    intro i hi
    by_contra hne
    have hm : i ∈ Φ ∩ Ψ := Finset.mem_inter.2 ⟨hi, Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩⟩
    rw [Finset.card_eq_zero.1 hinter] at hm
    simp at hm
  refine ⟨⟨v, lam, Φ, hdet, hlam, ?_, ?_, lmC8_eq a Φ μ hμ hΦ hΦg, ?_⟩⟩
  · refine Matrix.ext fun r i => ?_
    have := congrFun (hcolQ i) r
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    simp only [v, Matrix.of_apply]
    rw [this, mul_comm]
  · intro i j
    exact (w j i).2
  · intro z h hh
    have hBh : B * h.map ((↑) : ℝ → ℂ) = z • B := by
      refine Matrix.ext fun k j => ?_
      have := congrFun (hh j) k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul] at this
      simp only [B, Matrix.mul_apply, Matrix.of_apply, Matrix.map_apply, Matrix.smul_apply,
        smul_eq_mul]
      rw [this]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hBh' : Bc * h.map ((↑) : ℝ → ℂ) = starRingEnd ℂ z • Bc := by
      have h1 := congrArg (fun M => M.map (starRingEnd ℂ)) hBh
      simp only [Matrix.map_mul] at h1
      have hr : (h.map ((↑) : ℝ → ℂ)).map (starRingEnd ℂ) = h.map (↑) :=
        Matrix.ext fun r s => by simp
      rw [hr] at h1
      rw [h1]
      exact Matrix.ext fun k j => by simp [Bc]
    have hcol : ∀ i, h.map ((↑) : ℝ → ℂ) *ᵥ cC i
        = (if i ∈ Φ then z else starRingEnd ℂ z) • cC i := by
      intro i
      refine sub_eq_zero.1 (lmC8_inj li _ ?_ ?_)
      · show B *ᵥ _ = 0
        rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hBh, Matrix.smul_mulVec, Matrix.mulVec_smul]
        by_cases hi : i ∈ Φ
        · rw [if_pos hi, sub_self]
        · have h0 : B *ᵥ cC i = 0 := by simpa [Φ] using hi
          rw [h0, smul_zero, smul_zero, sub_zero]
      · show Bc *ᵥ _ = 0
        rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hBh', Matrix.smul_mulVec, Matrix.mulVec_smul]
        by_cases hi : i ∈ Φ
        · rw [hdisj i hi, smul_zero, smul_zero, sub_zero]
        · rw [if_neg hi, sub_self]
    refine Matrix.ext fun r i => ?_
    have := congrFun (hcol i) r
    simp only [cC, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Matrix.map_apply] at this
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    simp only [v, Matrix.map_apply, Matrix.of_apply]
    rw [this, mul_comm]

end MumfordTateTateForms
