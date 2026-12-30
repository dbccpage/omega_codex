import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.TensorPowers.Defs02

open Matrix

namespace MumfordTateTateForms

variable {n : ℕ} {S S' J : Type} [CommRing S] [CommRing S'] [Fintype J] (j : J → ℕ)

theorem tensorPower_mul₂ (M M' : Matrix (Fin n) (Fin n) S) (v : Idx n j → S) :
    tensorPowerAction j (M * M') v = tensorPowerAction j M (tensorPowerAction j M' v) := by
  funext x
  simp only [tensorPowerAction, Matrix.mul_apply]
  simp_rw [Fintype.prod_sum, Finset.prod_mul_distrib, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem tensorPower_one₂ (v : Idx n j → S) : tensorPowerAction j 1 v = v := by
  funext x
  simp only [tensorPowerAction]
  rw [Finset.sum_eq_single x.2]
  · simp only [Matrix.one_apply_eq, Finset.prod_const_one, one_mul]
  · intro b _ hb
    obtain ⟨s, hs⟩ : ∃ s, b s ≠ x.2 s := by
      by_contra h
      push_neg at h
      exact hb (funext h)
    rw [Finset.prod_eq_zero (Finset.mem_univ s) (by rw [Matrix.one_apply]; exact if_neg (Ne.symm hs)), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem lmP2_ext {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] {A B : Matrix ι ι R}
    (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B := by
  ext x y
  have := congrFun (h (Pi.single y 1)) x
  simpa [Matrix.mulVec_single_one] using this

theorem lmP2_key [DecidableEq (Idx n j)] (M : Matrix (Fin n) (Fin n) S) (v : Idx n j → S) :
    Matrix.of (fun x y => tensorPowerAction j M (Pi.single y 1) x) *ᵥ v = tensorPowerAction j M v := by
  funext x
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, tensorPowerAction, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp [Pi.single_apply, mul_assoc]

open Classical in
theorem exists_tensorPower_matrix : ∃ t : ∀ (S : Type) [CommRing S], Matrix (Fin n) (Fin n) S →* Matrix (Idx n j) (Idx n j) S,
    (∀ S [CommRing S] M v, t S M *ᵥ v = tensorPowerAction j M v) ∧
    ∀ S S' [CommRing S] [CommRing S'] (f : S →+* S') M, (t S M).map f = t S' (M.map f) := by
  refine ⟨fun S _ =>
    { toFun := fun M => Matrix.of (fun x y => tensorPowerAction j M (Pi.single y 1) x)
      map_one' := lmP2_ext fun v => by rw [lmP2_key, tensorPower_one₂, Matrix.one_mulVec]
      map_mul' := fun M M' => lmP2_ext fun v => by
        rw [← Matrix.mulVec_mulVec, lmP2_key, lmP2_key, lmP2_key, tensorPower_mul₂] }, ?_, ?_⟩
  · intro S _ M v
    exact lmP2_key j M v
  · intro S S' _ _ f M
    ext x y
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, Matrix.map_apply, Matrix.of_apply, tensorPowerAction, map_sum,
      map_mul, map_prod]
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    simp only [Pi.single_apply]
    split_ifs <;> simp

theorem tpow_mul (M M' : Matrix (Fin n) (Fin n) S) (v) : tensorPowerAction j (M * M') v = tensorPowerAction j M (tensorPowerAction j M' v) :=
  tensorPower_mul₂ j M M' v
theorem tpow_one (v : Idx n j → S) : tensorPowerAction j 1 v = v := tensorPower_one₂ j v

section lmP2_sl
variable {R F : Type} [Fintype R] [DecidableEq R] [Field F]

noncomputable def lmP2_emb (R₂ : Set R) [DecidablePred (fun r => r ∈ R₂)]
    (b : Matrix {r // r ∈ R₂} {r // r ∈ R₂} F) : Matrix R R F :=
  (Matrix.fromBlocks b 0 0 (1 : Matrix {r // ¬ r ∈ R₂} {r // ¬ r ∈ R₂} F)).submatrix
    (Equiv.sumCompl (fun r => r ∈ R₂)).symm (Equiv.sumCompl (fun r => r ∈ R₂)).symm

variable (R₂ : Set R) [DecidablePred (fun r => r ∈ R₂)]

theorem lmP2_emb_mul (a b : Matrix {r // r ∈ R₂} {r // r ∈ R₂} F) :
    lmP2_emb R₂ (a * b) = lmP2_emb R₂ a * lmP2_emb R₂ b := by
  simp only [lmP2_emb]
  rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
  simp

theorem lmP2_emb_one : lmP2_emb R₂ (1 : Matrix {r // r ∈ R₂} {r // r ∈ R₂} F) = 1 := by
  simp only [lmP2_emb]
  rw [Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]

theorem lmP2_emb_det (b : Matrix {r // r ∈ R₂} {r // r ∈ R₂} F) : (lmP2_emb R₂ b).det = b.det := by
  simp only [lmP2_emb]
  rw [Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

theorem lmP2_emb_in (b : Matrix {r // r ∈ R₂} {r // r ∈ R₂} F) (r r' : R) (hr : r ∈ R₂) (hr' : r' ∈ R₂) :
    lmP2_emb R₂ b r r' = b ⟨r, hr⟩ ⟨r', hr'⟩ := by
  simp [lmP2_emb, Equiv.sumCompl_symm_apply_of_pos hr, Equiv.sumCompl_symm_apply_of_pos hr']

theorem lmP2_emb_out (b : Matrix {r // r ∈ R₂} {r // r ∈ R₂} F) (r r' : R) (h : r ∉ R₂ ∨ r' ∉ R₂) :
    lmP2_emb R₂ b r r' = (1 : Matrix R R F) r r' := by
  rcases h with h | h
  · by_cases h' : r' ∈ R₂
    · have hne : r ≠ r' := fun e => h (e ▸ h')
      simp [lmP2_emb, Equiv.sumCompl_symm_apply_of_neg h, Equiv.sumCompl_symm_apply_of_pos h',
        Matrix.one_apply_ne hne]
    · simp only [lmP2_emb, Matrix.submatrix_apply, Equiv.sumCompl_symm_apply_of_neg h,
        Equiv.sumCompl_symm_apply_of_neg h', Matrix.fromBlocks_apply₂₂, Matrix.one_apply, Subtype.mk.injEq]
  · by_cases h' : r ∈ R₂
    · have hne : r ≠ r' := fun e => h (e ▸ h')
      simp [lmP2_emb, Equiv.sumCompl_symm_apply_of_neg h, Equiv.sumCompl_symm_apply_of_pos h',
        Matrix.one_apply_ne hne]
    · simp only [lmP2_emb, Matrix.submatrix_apply, Equiv.sumCompl_symm_apply_of_neg h,
        Equiv.sumCompl_symm_apply_of_neg h', Matrix.fromBlocks_apply₂₂, Matrix.one_apply, Subtype.mk.injEq]

theorem lmP2_emb_transvection (i k : {r // r ∈ R₂}) (c : F) :
    lmP2_emb R₂ (Matrix.transvection i k c) = Matrix.transvection (i : R) (k : R) c := by
  ext r r'
  by_cases hr : r ∈ R₂
  · by_cases hr' : r' ∈ R₂
    · rw [lmP2_emb_in R₂ _ r r' hr hr']
      simp only [Matrix.transvection, Matrix.add_apply, Matrix.single_apply, Matrix.one_apply,
        Subtype.ext_iff]
    · rw [lmP2_emb_out R₂ _ r r' (Or.inr hr')]
      have hk : (k : R) ≠ r' := fun e => hr' (e ▸ k.2)
      simp [Matrix.transvection, Matrix.single_apply, hk]
  · rw [lmP2_emb_out R₂ _ r r' (Or.inl hr)]
    have hi : (i : R) ≠ r := fun e => hr (e ▸ i.2)
    simp [Matrix.transvection, Matrix.single_apply, hi]

end lmP2_sl

section lmP2_diag
variable {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]

theorem lmP2_h_eq (i k : ι) (hik : i ≠ k) (c : F) (hc : c ≠ 0) :
    diagonal (Function.update (Function.update (1 : ι → F) i c) k c⁻¹) =
      transvection i k c * (transvection k i (-c⁻¹) * (transvection i k c *
        (transvection i k (-1) * (transvection k i 1 * transvection i k (-1))))) := by
  have hki : k ≠ i := Ne.symm hik
  ext r r'
  by_cases hri : r = i
  · subst hri
    simp only [transvection_mul_apply_same, transvection_mul_apply_of_ne, hki, hik, ne_eq,
      not_false_eq_true]
    by_cases h1 : r' = r
    · subst h1
      simp [transvection, Matrix.single_apply, Matrix.one_apply, hik, hki, Function.update_apply, hc]
      try field_simp
      try ring_nf
      try simp
    · by_cases h2 : r' = k
      · subst h2
        simp [transvection, Matrix.single_apply, Matrix.one_apply, hik, hki, Function.update_apply, hc]
      · simp [transvection, Matrix.single_apply, Matrix.one_apply, hik, hki, Function.update_apply,
          h1, h2, Ne.symm h1, Ne.symm h2]
  · by_cases hrk : r = k
    · subst hrk
      simp only [transvection_mul_apply_same, transvection_mul_apply_of_ne, hri, hik, hki,
        Ne.symm hri, ne_eq, not_false_eq_true]
      by_cases h1 : r' = i
      · subst h1
        simp [transvection, Matrix.single_apply, Matrix.one_apply, hik, hki, Function.update_apply, hc]
      · by_cases h2 : r' = r
        · subst h2
          simp [transvection, Matrix.single_apply, Matrix.one_apply, hik, hki, Function.update_apply, hc]
          try field_simp
          try ring_nf
          try simp
        · simp [transvection, Matrix.single_apply, Matrix.one_apply, hik, hki, Function.update_apply,
            h1, h2, Ne.symm h1, Ne.symm h2]
    · simp only [transvection_mul_apply_of_ne, hri, hrk, ne_eq, not_false_eq_true]
      simp [transvection, Matrix.single_apply, Matrix.one_apply, diagonal_apply, Function.update_apply,
        hri, hrk, Ne.symm hri, Ne.symm hrk]

theorem lmP2_diag (Q : Matrix ι ι F → Prop) (h1 : Q 1) (hm : ∀ a b, Q a → Q b → Q (a * b))
    (ht : ∀ i k : ι, i ≠ k → ∀ c, Q (transvection i k c)) (hQ : ∀ a, Q a → a.det = 1)
    (D : ι → F) (hD : (diagonal D).det = 1) : Q (diagonal D) := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨k0⟩⟩
  · have : diagonal D = 1 := Subsingleton.elim _ _
    rw [this]; exact h1
  have hnz : ∀ D : ι → F, (diagonal D).det = 1 → ∀ x, D x ≠ 0 := by
    intro D hD x hx
    rw [det_diagonal, Finset.prod_eq_zero (Finset.mem_univ x) hx] at hD
    exact zero_ne_one hD
  suffices H : ∀ s : Finset ι, ∀ D : ι → F, (diagonal D).det = 1 →
      (∀ x, x ∉ s → x ≠ k0 → D x = 1) → Q (diagonal D) from
    H Finset.univ D hD (fun x hx => absurd (Finset.mem_univ x) hx)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro D hD hs
    have hk : D k0 = 1 := by
      rw [det_diagonal, Finset.prod_eq_single k0 (fun x _ hx => hs x (Finset.notMem_empty x) hx)
        (fun h => absurd (Finset.mem_univ k0) h)] at hD
      exact hD
    have : D = fun _ => 1 := by
      funext x
      by_cases hx : x = k0
      · rw [hx, hk]
      · exact hs x (Finset.notMem_empty x) hx
    rw [this, diagonal_one]
    exact h1
  | insert i s hi ih =>
    intro D hD hs
    by_cases hik : i = k0
    · refine ih D hD fun x hx hxk => hs x ?_ hxk
      rw [Finset.mem_insert, not_or]
      exact ⟨fun e => hxk (e.trans hik), hx⟩
    · have hDi := hnz D hD i
      have hsplit : diagonal D = diagonal (Function.update (Function.update D i 1) k0 (D k0 * D i)) *
          diagonal (Function.update (Function.update (1 : ι → F) i (D i)) k0 (D i)⁻¹) := by
        rw [diagonal_mul_diagonal]
        congr 1
        funext x
        by_cases hx0 : x = k0
        · subst hx0
          simp [Function.update_apply, hDi]
        · by_cases hxi : x = i
          · subst hxi
            simp [Function.update_apply, hx0]
          · simp [Function.update_apply, hx0, hxi]
      have hQH : Q (diagonal (Function.update (Function.update (1 : ι → F) i (D i)) k0 (D i)⁻¹)) := by
        rw [lmP2_h_eq i k0 hik (D i) hDi]
        exact hm _ _ (ht _ _ hik _) (hm _ _ (ht _ _ (Ne.symm hik) _) (hm _ _ (ht _ _ hik _)
          (hm _ _ (ht _ _ hik _) (hm _ _ (ht _ _ (Ne.symm hik) _) (ht _ _ hik _)))))
      rw [hsplit]
      refine hm _ _ (ih _ ?_ ?_) hQH
      · have hdH := hQ _ hQH
        rw [hsplit, det_mul, hdH, mul_one] at hD
        exact hD
      · intro x hx hxk
        by_cases hxi : x = i
        · subst hxi
          simp [Function.update_apply, hxk]
        · simp only [Function.update_apply, hxk, hxi, if_false]
          exact hs x (by rw [Finset.mem_insert, not_or]; exact ⟨hxi, hx⟩) hxk

end lmP2_diag

theorem sl_induction {R F : Type} [Fintype R] [DecidableEq R] [Field F] (R₂ : Set R) (p : Matrix R R F → Prop) (h1 : p 1)
    (hm : ∀ a b, a.det = 1 → b.det = 1 → p a → p b → p (a * b))
    (ht : ∀ r ∈ R₂, ∀ r' ∈ R₂, r ≠ r' → ∀ c, p (1 + Matrix.single r r' c)) (a : Matrix R R F) (ha : a.det = 1)
    (ho : ∀ r r', r ∉ R₂ ∨ r' ∉ R₂ → a r r' = (1 : Matrix R R F) r r') : p a := by
  classical
  let Q : Matrix {r // r ∈ R₂} {r // r ∈ R₂} F → Prop := fun b => b.det = 1 ∧ p (lmP2_emb R₂ b)
  have hQm : ∀ x y, Q x → Q y → Q (x * y) := fun x y hx hy =>
    ⟨by rw [det_mul, hx.1, hy.1, one_mul], by
      rw [lmP2_emb_mul]
      exact hm _ _ (by rw [lmP2_emb_det]; exact hx.1) (by rw [lmP2_emb_det]; exact hy.1) hx.2 hy.2⟩
  have hQt : ∀ i k : {r // r ∈ R₂}, i ≠ k → ∀ c, Q (transvection i k c) := fun i k hik c =>
    ⟨det_transvection_of_ne i k hik c, by
      rw [lmP2_emb_transvection]
      exact ht i.1 i.2 k.1 k.2 (fun h => hik (Subtype.ext h)) c⟩
  have hQ1 : Q 1 := ⟨det_one, by rw [lmP2_emb_one]; exact h1⟩
  have hab : a = lmP2_emb R₂ (a.submatrix Subtype.val Subtype.val) := by
    ext r r'
    by_cases hr : r ∈ R₂
    · by_cases hr' : r' ∈ R₂
      · rw [lmP2_emb_in R₂ _ r r' hr hr']
        rfl
      · rw [lmP2_emb_out R₂ _ r r' (Or.inr hr'), ho r r' (Or.inr hr')]
    · rw [lmP2_emb_out R₂ _ r r' (Or.inl hr), ho r r' (Or.inl hr)]
  have hdb : (a.submatrix Subtype.val Subtype.val : Matrix {r // r ∈ R₂} {r // r ∈ R₂} F).det = 1 := by
    rw [← lmP2_emb_det R₂, ← hab, ha]
  have hQb : Q (a.submatrix Subtype.val Subtype.val) := by
    refine Matrix.diagonal_transvection_induction Q _ ?_ ?_ hQm
    · intro D hD
      rw [hdb] at hD
      exact lmP2_diag Q hQ1 hQm hQt (fun x hx => hx.1) D hD
    · intro t
      exact hQt t.i t.j t.hij t.c
  rw [hab]
  exact hQb.2

end MumfordTateTateForms
