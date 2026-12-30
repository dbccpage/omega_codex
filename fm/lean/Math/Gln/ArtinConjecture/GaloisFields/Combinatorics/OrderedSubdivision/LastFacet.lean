import Gln.ArtinConjecture.GaloisFields.Combinatorics.OrderedSubdivision.InnerFacet

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedVariables false

noncomputable section
namespace ArtinGaloisProofs.FanOrdering
open Classical ArtinGalois.TFan ArtinGaloisProofs.FanCommonRefinement

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem psum_eq_of_le {n : ℕ} {u w : Fin n → E} (i : Fin n) (h : ∀ j, j ≤ i → w j = u j) :
    psum w i = psum u i :=
  Finset.sum_congr rfl fun j hj => h j (Finset.mem_Iic.1 hj)

theorem partialSum_eq_update_last {n : ℕ} (u w : Fin n → E) (l pen : Fin n) (hl : l.val + 1 = n) (hp : pen.val + 1 = l.val)
    (hw : ∀ i, i ≠ l → w i = u i) : psum w = Function.update (psum u) l (psum u pen + w l) := by
  funext i
  by_cases hi : i = l
  · have hpen : psum w pen = psum u pen := psum_eq_of_le pen fun j hj =>
      hw j (fun e => by rw [e, Fin.le_iff_val_le_val] at hj; omega)
    rw [hi, Function.update_self, psum_succ w (i := l) (j := pen) hp.symm, hpen]
  · rw [Function.update_of_ne hi]
    exact psum_eq_of_le i fun j hj => hw j (fun e => hi (Fin.ext (by
      rw [e, Fin.le_iff_val_le_val] at hj
      have := i.isLt
      omega)))

theorem facet_last [FiniteDimensional ℝ E] {Ω : Set E} {𝒜 : Set (Finset E)} (hF : SetFan Ω 𝒜)
    (hΩ : OpenCone Ω) {n : ℕ} (b0 : Module.Basis (Fin n) ℝ E) {A : Finset E} (hA : A ∈ 𝒜) {u : Fin n → E}
    (h : Enum A u) {l pen : Fin n} (hl : l.val + 1 = n) (hp : pen.val + 1 = l.val) :
    ∃ A' ∈ 𝒜, ∃ u' : Fin n → E, Enum A' u' ∧ (∀ i, i ≠ l → psum u' i = psum u i) ∧
      b0.det (psum u') * b0.det (psum u) < 0 ∧
      ∀ A'' ∈ 𝒜, ∀ u'' : Fin n → E, Enum A'' u'' → (∀ i, i ≠ l → psum u'' i = psum u i) →
        psum u'' = psum u ∨ psum u'' = psum u' := by
  have hn : 0 < n := by omega
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : E →ₗ[ℝ] ℝ, ∀ w, ℓ w = b0.det (Function.update (psum u) l w) :=
    ⟨(b0.det : E [⋀^Fin n]→ₗ[ℝ] ℝ).toMultilinearMap.toLinearMap (psum u) l,
      fun w => by rw [MultilinearMap.toLinearMap_apply]; rfl⟩
  have hℓs : ∀ j, j ≠ l → ℓ (psum u j) = 0 := by
    intro j hj
    rw [hℓ]
    exact AlternatingMap.map_eq_zero_of_eq _ _ (i := j) (j := l)
      (by rw [Function.update_of_ne hj, Function.update_self]) hj
  have hjl : ∀ j : Fin n, j ≠ l → j.val < l.val := fun j hj => by
    have := j.isLt
    have : j.val ≠ l.val := fun e => hj (Fin.ext e)
    omega
  have hℓu : ∀ j, j ≠ l → ℓ (u j) = 0 := by
    intro j hj
    by_cases h0 : j.val = 0
    · rw [← psum_zero u h0]
      exact hℓs j hj
    · have hi : j.val - 1 < n := by omega
      have e1 := psum_succ u (i := j) (j := ⟨j.val - 1, hi⟩) (by show j.val = j.val - 1 + 1; omega)
      have hne : (⟨j.val - 1, hi⟩ : Fin n) ≠ l := fun e => by
        have := congrArg Fin.val e
        simp only at this
        have := hjl j hj
        omega
      have : u j = psum u j - psum u ⟨j.val - 1, hi⟩ := by rw [e1]; abel
      rw [this, map_sub, hℓs j hj, hℓs _ hne, sub_zero]
  have hpl : pen ≠ l := fun e => by rw [e] at hp; omega
  have hδ : ℓ (u l) = b0.det (psum u) := by
    have e1 := psum_succ u (i := l) (j := pen) hp.symm
    have : u l = psum u l - psum u pen := by rw [e1]; abel
    rw [this, map_sub, hℓs pen hpl, sub_zero, hℓ, Function.update_eq_self]
  have hδ0 : b0.det (psum u) ≠ 0 := by rw [det_psum]; exact det_ne b0 (h.li (hF.li A hA)) hn
  obtain ⟨B, hBdef⟩ : ∃ B, B = InitialFace u pen := ⟨_, rfl⟩
  have hmemB : ∀ v, v ∈ B ↔ ∃ j, j ≠ l ∧ u j = v := by
    intro v
    rw [hBdef, InitialFace, Finset.mem_image]
    constructor
    · rintro ⟨j, hj, rfl⟩
      refine ⟨j, fun e => ?_, rfl⟩
      rw [e, Finset.mem_Iic, Fin.le_iff_val_le_val] at hj
      omega
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j, Finset.mem_Iic.2 (Fin.le_iff_val_le_val.2 (by have := hjl j hj; omega)), rfl⟩
  have hℓB : ∀ v ∈ B, ℓ v = 0 := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := (hmemB v).1 hv
    exact hℓu j hj
  have hBA : A = insert (u l) B := by
    ext v
    rw [Finset.mem_insert, hmemB]
    constructor
    · intro hv
      obtain ⟨j, rfl⟩ := h.surj v hv
      by_cases hj : j = l
      · left; rw [hj]
      · right; exact ⟨j, hj, rfl⟩
    · rintro (rfl | ⟨j, -, rfl⟩) <;> exact h.mem _
  have hulB : u l ∉ B := by
    rw [hmemB]
    rintro ⟨j, hj, e⟩
    exact hj (h.inj e)
  have hB𝒜 : B ∈ 𝒜 := hBdef ▸ hF.down A hA _ (Fs_sub h pen) (Fs_nonempty u pen)
  have hxB : Pos B (psum u pen) := hBdef ▸ pos_Fs u h.inj pen
  have hxΩ : psum u pen ∈ Ω := hF.pos_mem hΩ hB𝒜 hxB
  have hx0 : psum u pen ≠ 0 := hF.pos_ne hΩ hB𝒜 hxB
  have hcardB : B.card = n - 1 := by rw [hBdef, card_Fs u h.inj]; omega
  have hcont : Continuous ℓ := LinearMap.continuous_of_finiteDimensional ℓ
  have hWo : IsOpen {z : E | b0.det (psum u) * ℓ z < 0} :=
    isOpen_lt (continuous_const.mul hcont) continuous_const
  have hxW : psum u pen ∈ closure {z : E | b0.det (psum u) * ℓ z < 0} := by
    have hf : Continuous (fun ε : ℝ => psum u pen - ε • u l) := by fun_prop
    have h0 : (fun ε : ℝ => psum u pen - ε • u l) 0 = psum u pen := by simp
    rw [← h0]
    refine mem_closure_of_tendsto ((hf.tendsto 0).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall (s := Set.Ioi 0) fun ε (hε : 0 < ε) => ?_)
    show b0.det (psum u) * ℓ (psum u pen - ε • u l) < 0
    rw [map_sub, map_smul, hℓs pen hpl, hδ, smul_eq_mul]
    nlinarith [mul_self_pos.2 hδ0]
  obtain ⟨A', hA', hcard', hcl', z, hzW, hzA'⟩ := generic hF hΩ b0 hxΩ hWo hxW
  obtain ⟨C, hC, hCA', hCx⟩ := hF.support hA' (subset_refl _) hcl' hx0
  have hCB : C = B := hF.uniq hΩ hC hB𝒜 hCx hxB
  have hBA' : B ⊆ A' := hCB ▸ hCA'
  obtain ⟨v', hv'A', hv'B⟩ : ∃ v' ∈ A', v' ∉ B := by
    by_contra hc
    push Not at hc
    have := Finset.card_le_card (fun v hv => hc v hv : A' ⊆ B)
    omega
  have hA'eq : A' = insert v' B := (Finset.eq_of_subset_of_card_le (Finset.insert_subset hv'A' hBA')
    (by rw [Finset.card_insert_of_notMem hv'B, hcardB, hcard']; omega)).symm
  have hsgn' : b0.det (psum u) * ℓ v' < 0 := by
    obtain ⟨w, hw, hwz⟩ := hzA'
    have hz : ℓ z = w v' * ℓ v' := by
      rw [← hwz, hA'eq, Finset.sum_insert hv'B, map_add, map_sum,
        Finset.sum_eq_zero (fun v hv => by rw [map_smul, hℓB v hv, smul_zero]), map_smul, smul_eq_mul,
        add_zero]
    have hwv := hw v' hv'A'
    have hzW' : b0.det (psum u) * ℓ z < 0 := hzW
    rw [hz] at hzW'
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg hwv.le hc]
  obtain ⟨u', hu'l, hu'o⟩ : ∃ u' : Fin n → E, u' l = v' ∧ ∀ i, i ≠ l → u' i = u i :=
    ⟨Function.update u l v', Function.update_self .., fun i hi => Function.update_of_ne hi ..⟩
  have hoB : ∀ i, i ≠ l → u i ∈ B := fun i hi => (hmemB _).2 ⟨i, hi, rfl⟩
  have hE' : Enum A' u' := by
    refine enum_of_card (fun i j e => ?_) (fun i => ?_) hcard'
    · by_cases hi : i = l <;> by_cases hj : j = l
      · rw [hi, hj]
      · rw [hi, hu'l, hu'o j hj] at e
        exact absurd (by rw [e]; exact hoB j hj) hv'B
      · rw [hj, hu'l, hu'o i hi] at e
        exact absurd (by rw [← e]; exact hoB i hi) hv'B
      · rw [hu'o i hi, hu'o j hj] at e
        exact h.inj e
    · by_cases hi : i = l
      · rw [hi, hu'l]; exact hv'A'
      · rw [hu'o i hi]; exact hBA' (hoB i hi)
  have hdetw : ∀ w : Fin n → E, (∀ i, i ≠ l → w i = u i) → b0.det (psum w) = ℓ (w l) := by
    intro w hw
    rw [partialSum_eq_update_last u w l pen hl hp hw, ← hℓ, map_add, hℓs pen hpl, zero_add]
  refine ⟨A', hA', u', hE', fun i hi => ?_, ?_, ?_⟩
  · rw [partialSum_eq_update_last u u' l pen hl hp hu'o, Function.update_of_ne hi]
  · rw [hdetw u' hu'o, hu'l]
    nlinarith
  · intro A'' hA'' u'' h'' hpre
    have hu''o : ∀ i, i ≠ l → u'' i = u i := by
      intro i hi
      refine psum_pt i (hpre i hi) fun i' hi' => hpre i' fun e => ?_
      rw [e] at hi'
      have := hjl i hi
      omega
    have hv''B : u'' l ∉ B := by
      rw [hmemB]
      rintro ⟨j, hj, e⟩
      rw [← hu''o j hj] at e
      exact hj (h''.inj e)
    have hBA'' : B ⊆ A'' := by
      intro v hv
      obtain ⟨j, hj, rfl⟩ := (hmemB v).1 hv
      rw [← hu''o j hj]
      exact h''.mem j
    have hA''eq : A'' = insert (u'' l) B := (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset (h''.mem l) hBA'')
      (by rw [Finset.card_insert_of_notMem hv''B, hcardB, h''.card]; omega)).symm
    have hd'' : ℓ (u'' l) ≠ 0 := by
      rw [← hdetw u'' hu''o, det_psum]
      exact det_ne b0 (h''.li (hF.li A'' hA'')) hn
    rcases lt_or_gt_of_ne (mul_ne_zero hδ0 hd'') with hneg | hpos
    · right
      have hprod : 0 < ℓ v' * ℓ (u'' l) := by
        have key := mul_pos_of_neg_of_neg hsgn' hneg
        have e : (b0.det (psum u) * ℓ v') * (b0.det (psum u) * ℓ (u'' l)) =
            b0.det (psum u) ^ 2 * (ℓ v' * ℓ (u'' l)) := by ring
        rw [e] at key
        exact pos_of_mul_pos_right key (sq_nonneg _)
      have hsame := same_side hF hΩ hA' hA'' hA'eq hA''eq hv'B hv''B
        (span_top b0 hE' (hE'.li (hF.li A' hA')) hn _) ℓ hℓB hprod
      have hv : u'' l = v' := by
        have hm := h''.mem l
        rw [← hsame, hA'eq, Finset.mem_insert] at hm
        exact hm.resolve_right hv''B
      congr 1
      funext i
      by_cases hi : i = l
      · rw [hi, hu'l]; exact hv
      · rw [hu''o i hi, hu'o i hi]
    · left
      have hsame := same_side hF hΩ hA hA'' hBA hA''eq hulB hv''B
        (span_top b0 h (h.li (hF.li A hA)) hn _) ℓ hℓB (by rw [hδ]; exact hpos)
      have hv : u'' l = u l := by
        have hm := h''.mem l
        rw [← hsame, hBA, Finset.mem_insert] at hm
        exact hm.resolve_right hv''B
      congr 1
      funext i
      by_cases hi : i = l
      · rw [hi]; exact hv
      · exact hu''o i hi

end ArtinGaloisProofs.FanOrdering
