import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AdaptedIntegralModel.SymmetricElimination
set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped Matrix
noncomputable section
namespace ArtinGaloisProofs.SchurConjugationElimination
section diag3
variable {K : Type} [NormedField K] [IsUltrametricDist K] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem single_conj (U : Matrix ι ι K) (i : ι) (c : K) (a b : ι) :
    (U * Matrix.single i i c * Uᵀ) a b = U a i * c * U b i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · rw [Matrix.mul_single_apply_same, Matrix.transpose_apply]
  · intro l _ hl; rw [Matrix.mul_single_apply_of_ne (hbj := hl), zero_mul]
  · simp

theorem pivot (h2 : ‖(2 : K)‖ = 1) {s : ι → Bool} {T : Finset ι} {A : Matrix ι ι K} (hA : Aᵀ = A)
    (hB : Blk s A) (hS : Supp T A) (h0 : ∃ a b, A a b ≠ 0) :
    ∃ (W W' : Matrix ι ι K) (i : ι), i ∈ T ∧ Int W ∧ Int W' ∧ W * W' = 1 ∧ IdOut T W ∧ Blk s W ∧ Blk s W' ∧
      (∀ a b, ‖(W * A * Wᵀ) a b‖ ≤ ‖(W * A * Wᵀ) i i‖) ∧ (W * A * Wᵀ) i i ≠ 0 := by
  obtain ⟨a, b, hab⟩ := h0
  have haT : a ∈ T := by by_contra h; exact hab (hS a b (Or.inl h))
  have hbT : b ∈ T := by by_contra h; exact hab (hS a b (Or.inr h))
  obtain ⟨⟨a₀, b₀⟩, hm, hmax⟩ := Finset.exists_max_image (T ×ˢ T) (fun x : ι × ι => ‖A x.1 x.2‖)
    ⟨(a, b), Finset.mem_product.2 ⟨haT, hbT⟩⟩
  have hall : ∀ x y, ‖A x y‖ ≤ ‖A a₀ b₀‖ := fun x y => by
    by_cases hx : x ∈ T ∧ y ∈ T
    · exact hmax (x, y) (Finset.mem_product.2 hx)
    · rw [hS x y (by tauto), norm_zero]; exact norm_nonneg _
  have hM : 0 < ‖A a₀ b₀‖ := lt_of_lt_of_le (norm_pos_iff.2 hab) (hall a b)
  obtain ⟨ha₀, hb₀⟩ := Finset.mem_product.1 hm
  by_cases hd : ∃ k ∈ T, ‖A k k‖ = ‖A a₀ b₀‖
  · obtain ⟨k, hk, hkk⟩ := hd
    refine ⟨1, 1, k, hk, Int.one, Int.one, by simp, IdOut.one T, Blk.one s, Blk.one s, ?_, ?_⟩
    · simp only [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, hkk]; exact hall
    · simp only [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
      exact norm_pos_iff.1 (hkk ▸ hM)
  push Not at hd
  have hne : a₀ ≠ b₀ := fun e => hd a₀ ha₀ (by rw [e])
  have hlt : ∀ k, ‖A k k‖ < ‖A a₀ b₀‖ := fun k => by
    by_cases hk : k ∈ T
    · exact lt_of_le_of_ne (hall k k) (hd k hk)
    · rw [hS k k (Or.inl hk), norm_zero]; exact hM
  have hs : s a₀ = s b₀ := by
    by_contra h; exact (norm_pos_iff.1 hM) (hB a₀ b₀ h)
  let S : Matrix ι ι K := Matrix.single a₀ b₀ 1
  have SS : S * S = 0 := Matrix.single_mul_single_of_ne (c := (1 : K)) a₀ b₀ a₀ hne.symm 1
  have hSab : ∀ x y, S x y = if x = a₀ ∧ y = b₀ then 1 else 0 := fun x y => by
    simp [S, Matrix.single_apply, eq_comm]
  have intS : ∀ (c : K), ‖c‖ = 1 → Int (1 + Matrix.single a₀ b₀ c) := fun c hc x y => by
    rw [Matrix.add_apply, Matrix.single_apply]
    by_cases h : a₀ = x ∧ b₀ = y
    · obtain ⟨rfl, rfl⟩ := h
      rw [Matrix.one_apply_ne hne, zero_add, if_pos ⟨rfl, rfl⟩, hc]
    · rw [if_neg h, add_zero]; exact Int.one x y
  refine ⟨1 + S, 1 - S, a₀, ha₀, intS 1 norm_one, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : (1 : Matrix ι ι K) - S = 1 + Matrix.single a₀ b₀ (-1) := by
      simp [S, sub_eq_add_neg, Matrix.single_neg]
    rw [this]; exact intS (-1) (by rw [norm_neg, norm_one])
  · rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, SS]; abel
  · rintro x y hxy
    rw [Matrix.add_apply, hSab, if_neg (by rintro ⟨rfl, rfl⟩; tauto), add_zero]
  · intro x y hxy
    rw [Matrix.add_apply, hSab, if_neg (by rintro ⟨rfl, rfl⟩; exact hxy hs), add_zero, Blk.one s x y hxy]
  · intro x y hxy
    rw [Matrix.sub_apply, hSab, if_neg (by rintro ⟨rfl, rfl⟩; exact hxy hs), sub_zero, Blk.one s x y hxy]
  · have key : ((1 + S) * A * (1 + S)ᵀ : Matrix ι ι K) a₀ a₀ = A a₀ a₀ + 2 * A a₀ b₀ + A b₀ b₀ := by
      have hsym : A b₀ a₀ = A a₀ b₀ := by rw [← Matrix.transpose_apply A b₀ a₀, hA]
      have e : ((1 + S) * A * (1 + S)ᵀ : Matrix ι ι K) = A + S * A + A * Sᵀ + S * A * Sᵀ := by
        rw [Matrix.transpose_add, Matrix.transpose_one]; noncomm_ring
      rw [e]
      simp only [Matrix.add_apply, S, Matrix.transpose_single, Matrix.single_mul_apply_same,
        Matrix.mul_single_apply_same, Matrix.single_mul_mul_single, Matrix.single_apply_same]
      rw [hsym]; ring
    have hnorm : ‖((1 + S) * A * (1 + S)ᵀ : Matrix ι ι K) a₀ a₀‖ = ‖A a₀ b₀‖ := by
      rw [key, add_assoc, add_comm, add_assoc]
      have h3 : ‖A b₀ b₀ + A a₀ a₀‖ < ‖2 * A a₀ b₀‖ := by
        rw [norm_mul, h2, one_mul]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hlt b₀) (hlt a₀))
      rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h3.ne', max_eq_left h3.le, norm_mul, h2, one_mul]
    refine ⟨fun x y => ?_, ?_⟩
    · rw [hnorm]; exact bd_conj (norm_nonneg _) (intS 1 norm_one) hall x y
    · rw [← norm_pos_iff, hnorm]; exact hM

theorem diag_main (h2 : ‖(2 : K)‖ = 1) (s : ι → Bool) : ∀ (n : ℕ) (T : Finset ι), T.card = n →
    ∀ A : Matrix ι ι K, Aᵀ = A → Blk s A → Supp T A → ∃ U V : Matrix ι ι K, Int U ∧ Int V ∧ U * V = 1 ∧
      IdOut T U ∧ Blk s U ∧ Blk s V ∧ ∀ a b, a ≠ b → (U * A * Uᵀ) a b = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro T hT A hA hB hS
  by_cases h0 : ∃ a b, A a b ≠ 0
  swap
  · push Not at h0
    refine ⟨1, 1, Int.one, Int.one, Matrix.one_mul 1, IdOut.one T, Blk.one s, Blk.one s, fun a b _ => ?_⟩
    simp [h0]
  obtain ⟨W, W', i, hiT, hW, hW', hWW, hWo, hWb, hW'b, hp, hi⟩ := pivot h2 hA hB hS h0
  set B := W * A * Wᵀ with hBdef
  have hBsym : Bᵀ = B := by simp [B, Matrix.transpose_mul, hA, Matrix.mul_assoc]
  have hBb : Blk s B := (hWb.mul hB).mul hWb.transpose
  have hBs : Supp T B := Supp.conj hWo hS
  obtain ⟨hL, hL'⟩ := elim_int hp
  obtain ⟨hLo, hL'o⟩ := idOut_one_add_nE_and_one_sub_nE hiT hBs
  obtain ⟨hLb, hL'b⟩ := elim_blk (i := i) hBb
  set L : Matrix ι ι K := 1 + nE i B with hLdef
  set C : Matrix ι ι K := L * B * Lᵀ with hCdef
  have hSymmetricPowerScheme : Cᵀ = C := by simp [C, Matrix.transpose_mul, hBsym, Matrix.mul_assoc]
  have hCb : Blk s C := (hLb.mul hBb).mul hLb.transpose
  have hCs : Supp T C := Supp.conj hLo hBs
  have hcol : ∀ k, k ≠ i → C k i = 0 := fun k hk => elim_col hi hk
  have hrow : ∀ k, k ≠ i → C i k = 0 := fun k hk => by
    rw [← hSymmetricPowerScheme, Matrix.transpose_apply]; exact hcol k hk
  set C'' : Matrix ι ι K := C - Matrix.single i i (C i i) with hC''
  have h1 : C''ᵀ = C'' := by rw [hC'', Matrix.transpose_sub, Matrix.transpose_single, hSymmetricPowerScheme]
  have h2' : Blk s C'' := fun a b hab => by
    rw [hC'', Matrix.sub_apply, hCb a b hab, Matrix.single_apply, if_neg (by rintro ⟨rfl, rfl⟩; exact hab rfl),
      sub_zero]
  have h3 : Supp (T.erase i) C'' := by
    have key : ∀ a b, (a = i ∨ b = i ∨ a ∉ T ∨ b ∉ T) → C'' a b = 0 := by
      intro a b h
      rw [hC'', Matrix.sub_apply, Matrix.single_apply]
      by_cases hab : i = a ∧ i = b
      · obtain ⟨rfl, rfl⟩ := hab; simp
      · rw [if_neg hab, sub_zero]
        rcases h with rfl | rfl | ha | hb
        · exact hrow b fun e => hab ⟨rfl, e.symm⟩
        · exact hcol a fun e => hab ⟨e.symm, rfl⟩
        · exact hCs a b (Or.inl ha)
        · exact hCs a b (Or.inr hb)
    rintro a b (ha | hb)
    · rw [Finset.mem_erase, not_and_or, not_not] at ha
      rcases ha with ha | ha
      · exact key a b (Or.inl ha)
      · exact key a b (Or.inr (Or.inr (Or.inl ha)))
    · rw [Finset.mem_erase, not_and_or, not_not] at hb
      rcases hb with hb | hb
      · exact key a b (Or.inr (Or.inl hb))
      · exact key a b (Or.inr (Or.inr (Or.inr hb)))
  have hcard : (T.erase i).card < n := by
    rw [Finset.card_erase_of_mem hiT, ← hT]
    exact Nat.sub_lt (Finset.card_pos.2 ⟨i, hiT⟩) one_pos
  obtain ⟨U, V, hU, hV, hUV, hUo, hUb, hVb, hUd⟩ := ih _ hcard (T.erase i) rfl C'' h1 h2' h3
  refine ⟨U * L * W, W' * (1 - nE i B) * V, (hU.mul hL).mul hW, (hW'.mul hL').mul hV, ?_,
    ((IdOut.mono (Finset.erase_subset i T) hUo).mul hLo).mul hWo, (hUb.mul hLb).mul hWb,
    (hW'b.mul hL'b).mul hVb, ?_⟩
  · have e : U * L * W * (W' * (1 - nE i B) * V) = U * (L * ((W * W') * ((1 - nE i B) * V))) := by
      simp only [Matrix.mul_assoc]
    rw [e, hWW, Matrix.one_mul, ← Matrix.mul_assoc L, hLdef, elim_mul, Matrix.one_mul, hUV]
  · intro a b hab
    have e : U * L * W * A * (U * L * W)ᵀ = U * C'' * Uᵀ + U * Matrix.single i i (C i i) * Uᵀ := by
      rw [← Matrix.add_mul, ← Matrix.mul_add, hC'', sub_add_cancel, hCdef, hBdef]
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [e, Matrix.add_apply, hUd a b hab, zero_add, single_conj]
    have hi' : i ∉ T.erase i := Finset.notMem_erase i T
    rw [hUo a i (Or.inr hi'), hUo b i (Or.inr hi')]
    by_cases ha : a = i
    · subst ha; rw [Matrix.one_apply_ne (Ne.symm hab), mul_zero]
    · rw [Matrix.one_apply_ne ha, zero_mul, zero_mul]
end diag3
end ArtinGaloisProofs.SchurConjugationElimination
