import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.SymplecticMatrices.MatrixNorm

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

variable {J : Type} [Fintype J] [DecidableEq J] {d : ℕ}

section lmC105
variable {C : Type} [Field C]

theorem ev_zero_tensor_eq_zero (M : Mat C n) : ev (0 : Ten C J n) M = 0 := by
  funext I
  simp [ev]

theorem ev_smul_tensor_eq_smul (c : C) (w : Ten C J n) (M : Mat C n) :
    ev (c • w) M = c • ev w M := by
  funext I
  simp only [ev, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem exists_mul_eq_one_of_vecMul_eq_zero_imp {t : Matrix (Fin g) (Fin (g + g)) C}
    (ht : ∀ b, b ᵥ* t = 0 → b = 0) : ∃ f : Matrix (Fin (g + g)) (Fin g) C, t * f = 1 := by
  have hinj : Function.Injective tᵀ.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro b hb
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_transpose] at hb
    exact ht b hb
  have hr : t.rank = g := by
    rw [← Matrix.rank_transpose, Matrix.rank, LinearMap.finrank_range_of_inj hinj,
      Module.finrank_fin_fun]
  have hrange : LinearMap.range t.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fin_fun]
    exact hr
  obtain ⟨h, hh⟩ := t.mulVecLin.exists_rightInverse_of_surjective hrange
  refine ⟨Matrix.of fun k j => h (Pi.single j 1) k, ?_⟩
  ext i j
  have h1 := congrArg (fun w => w i) (LinearMap.congr_fun hh (Pi.single j 1))
  simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, LinearMap.id_apply] at h1
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.of_apply]
  rw [show (∑ k, t i k * h (Pi.single j 1) k) = (t *ᵥ h (Pi.single j 1)) i from rfl, h1]
  simp [Pi.single_apply]

theorem periodMatrix_eigenvalue_card_filter (W : Ten C J (g + g)) (U : Mat C (g + g)) (χ : C)
    (hA : ∀ p q : Fin (g + g), (q : ℕ) < g → U p q = if p = q then χ else 0)
    (hB : ∀ p q : Fin (g + g), g ≤ (p : ℕ) → U p q = if q = p then 1 else 0)
    (I : J → Fin (g + g))
    (hmax : ∀ i, W i ≠ 0 → (Finset.univ.filter fun σ => (i σ : ℕ) < g).card ≤
      (Finset.univ.filter fun σ => (I σ : ℕ) < g).card) :
    ev W U I = χ ^ (Finset.univ.filter fun σ => (I σ : ℕ) < g).card * W I := by
  unfold ev
  rw [Finset.sum_eq_single I]
  · have hd : ∀ σ, U (I σ) (I σ) = if (I σ : ℕ) < g then χ else 1 := by
      intro σ
      split_ifs with h
      · rw [hA _ _ h, if_pos rfl]
      · rw [hB _ _ (by omega), if_pos rfl]
    simp only [hd]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one]
    ring
  · intro i _ hi
    by_cases hW : W i = 0
    · rw [hW, zero_mul]
    · by_contra hne
      have hall : ∀ σ, U (i σ) (I σ) ≠ 0 := by
        intro σ h0
        exact hne (by rw [Finset.prod_eq_zero (Finset.mem_univ σ) h0, mul_zero])
      have heq : ∀ σ, (I σ : ℕ) < g → i σ = I σ := by
        intro σ h
        have h3 := hall σ
        rw [hA _ _ h] at h3
        by_contra h'
        exact h3 (if_neg h')
      obtain ⟨σ0, hσ0⟩ := Function.ne_iff.1 hi
      have h1 : ¬ (I σ0 : ℕ) < g := fun h => hσ0 (heq σ0 h)
      have h2 : (i σ0 : ℕ) < g := by
        by_contra h
        have h3 := hall σ0
        rw [hB _ _ (by omega)] at h3
        exact hσ0 (by
          by_contra h'
          exact h3 (if_neg (fun e => h' e.symm)))
      have hsub : (Finset.univ.filter fun σ => (I σ : ℕ) < g) ⊆
          (Finset.univ.filter fun σ => (i σ : ℕ) < g) := by
        intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        rw [heq σ hσ]
        exact hσ
      have hss := (Finset.ssubset_iff_of_subset hsub).2 ⟨σ0, by simp [h2], by simp [h1]⟩
      have h4 := Finset.card_lt_card hss
      have h5 := hmax i hW
      omega
  · intro h
    exact absurd (Finset.mem_univ I) h

end lmC105

theorem exists_eigenvalue {C : Type} [Field C] {t : Matrix (Fin g) (Fin (g + g)) C}
    (ht : ∀ b, b ᵥ* t = 0 → b = 0) (iso : t * StandardAlternatingMatrix₂ C g * tᵀ = 0) {e : Ten C J (g + g)} (he : e ≠ 0) :
    ∃ (j : ℕ) (x : C), x ≠ 0 ∧ ∀ (s : C →+* C) (R : Mat C (g + g)) (χ c : C), t.map s = t * R →
      R * StandardAlternatingMatrix₂ C g * Rᵀ = χ • StandardAlternatingMatrix₂ C g → (∀ i, s (e i) = e i) → ev e R = c • e →
      c * s x = χ ^ j * x := by
  classical
  obtain ⟨f, hf⟩ := exists_mul_eq_one_of_vecMul_eq_zero_imp ht
  obtain ⟨A, hA⟩ : ∃ A : Matrix (Fin (g + g)) (Fin g) C, A = StandardAlternatingMatrix₂ C g * tᵀ := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : Mat C (g + g),
      v = Matrix.of fun p => Fin.append (fun a => A p a) (fun b => f p b) := ⟨_, rfl⟩
  have hvL : ∀ p a, v p (Fin.castAdd g a) = A p a := fun p a => by
    rw [hv, Matrix.of_apply, Fin.append_left]
  have hvR : ∀ p b, v p (Fin.natAdd g b) = f p b := fun p b => by
    rw [hv, Matrix.of_apply, Fin.append_right]
  have htA : t * A = 0 := by rw [hA, ← Matrix.mul_assoc, iso]
  have htv : ∀ i q, (t * v) i q = if q = Fin.natAdd g i then 1 else 0 := by
    intro i q
    refine Fin.addCases (fun a => ?_) (fun b => ?_) q
    · have h1 : (t * v) i (Fin.castAdd g a) = (t * A) i a := by
        simp only [Matrix.mul_apply, hvL]
      rw [h1, htA, Matrix.zero_apply, if_neg]
      intro h
      have h' : (a : ℕ) = g + (i : ℕ) := congrArg Fin.val h
      have := a.isLt
      omega
    · have h1 : (t * v) i (Fin.natAdd g b) = (t * f) i b := by
        simp only [Matrix.mul_apply, hvR]
      rw [h1, hf, Matrix.one_apply]
      by_cases hib : i = b
      · subst hib
        simp
      · have hne : Fin.natAdd g b ≠ Fin.natAdd g i := fun h => hib (Fin.ext (by
          have h' : g + (b : ℕ) = g + (i : ℕ) := congrArg Fin.val h
          omega))
        rw [if_neg hib, if_neg hne]
  have hdet : v.det ≠ 0 := by
    intro h0
    obtain ⟨y, hy0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    apply hy0
    have hR : ∀ b, y (Fin.natAdd g b) = 0 := by
      intro b
      have h3 := congrFun (congrArg (fun z => t *ᵥ z) hy) b
      simp only [Matrix.mulVec_mulVec, Matrix.mulVec_zero, Pi.zero_apply] at h3
      rw [Matrix.mulVec, dotProduct] at h3
      simp only [htv, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
        Finset.mem_univ, if_true] at h3
      exact h3
    have hL : A *ᵥ (fun a => y (Fin.castAdd g a)) = 0 := by
      funext p
      have h3 := congrFun hy p
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_add, hvL, hvR, hR, mul_zero,
        Finset.sum_const_zero, add_zero, Pi.zero_apply] at h3 ⊢
      exact h3
    have hT : (fun a => y (Fin.castAdd g a)) ᵥ* t = 0 := by
      rw [← Matrix.mulVec_transpose]
      have h3 := congrArg (fun z => StandardAlternatingMatrix₂ C g *ᵥ z) hL
      simp only [hA, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, symplecticForm_mul_self, Matrix.mulVec_zero,
        Matrix.neg_mul, Matrix.one_mul, Matrix.neg_mulVec, neg_eq_zero] at h3
      exact h3
    have hy1 := ht _ hT
    funext q
    refine Fin.addCases (fun a => ?_) (fun b => ?_) q
    · simpa using congrFun hy1 a
    · simpa using hR b
  have hu : IsUnit v.det := isUnit_iff_ne_zero.2 hdet
  have hW : ev e v ≠ 0 := by
    intro h0
    apply he
    rw [← ev_one e, ← Matrix.mul_nonsing_inv v hu, ← ev_mul, h0, ev_zero_tensor_eq_zero]
  obtain ⟨I, hI, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun i => ev e v i ≠ 0)
    (fun i : J → Fin (g + g) => (Finset.univ.filter fun σ => (i σ : ℕ) < g).card)
    (by
      obtain ⟨I, hI⟩ := Function.ne_iff.1 hW
      exact ⟨I, by simpa using hI⟩)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI hmax
  refine ⟨(Finset.univ.filter fun σ => (I σ : ℕ) < g).card, ev e v I, hI, ?_⟩
  intro s R χ c hR hRE hse hc
  obtain ⟨U, hU⟩ : ∃ U : Mat C (g + g), U = v⁻¹ * R * v.map s := ⟨_, rfl⟩
  have hvU : v * U = R * v.map s := by
    rw [hU, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv v hu, Matrix.one_mul]
  have hAs : R * A.map s = χ • A := by
    rw [hA, Matrix.map_mul, symplecticForm_map, Matrix.transpose_map, hR, Matrix.transpose_mul,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, hRE, Matrix.smul_mul]
  have hcolL : ∀ p a, (R * v.map s) p (Fin.castAdd g a) = χ * v p (Fin.castAdd g a) := by
    intro p a
    have h3 := congrFun (congrFun hAs p) a
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at h3 ⊢
    simp only [hvL]
    exact h3
  have hUL : ∀ p a, U p (Fin.castAdd g a) = if p = Fin.castAdd g a then χ else 0 := by
    intro p a
    have h1 : U p (Fin.castAdd g a) = χ * (v⁻¹ * v) p (Fin.castAdd g a) := by
      rw [hU, Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hcolL]
      ring
    rw [h1, Matrix.nonsing_inv_mul v hu, Matrix.one_apply]
    split_ifs <;> simp
  have hPs : (t * v).map s = t * v := by
    ext i q
    rw [Matrix.map_apply, htv]
    split_ifs <;> simp
  have htvU : t * v * U = t * v := by
    rw [Matrix.mul_assoc, hvU, ← Matrix.mul_assoc, ← hR, ← Matrix.map_mul, hPs]
  have hUR : ∀ i q, U (Fin.natAdd g i) q = if q = Fin.natAdd g i then 1 else 0 := by
    intro i q
    have h3 := congrFun (congrFun htvU i) q
    rw [Matrix.mul_apply] at h3
    simp only [htv, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] at h3
    exact h3
  have hA' : ∀ p q : Fin (g + g), (q : ℕ) < g → U p q = if p = q then χ else 0 := by
    intro p q hq
    have e1 : Fin.castAdd g (⟨q.val, hq⟩ : Fin g) = q := Fin.ext rfl
    rw [← e1, hUL]
  have hB' : ∀ p q : Fin (g + g), g ≤ (p : ℕ) → U p q = if q = p then 1 else 0 := by
    intro p q hp
    have hp2 := p.isLt
    have e1 : Fin.natAdd g (⟨p.val - g, by omega⟩ : Fin g) = p :=
      Fin.ext (show g + ((p : ℕ) - g) = (p : ℕ) by omega)
    rw [← e1, hUR]
  have hkey : ev (ev e v) U = fun i => c * s (ev e v i) := by
    have h2 : ev e (v.map s) = fun i => s (ev e v i) := by
      rw [ev_map]
      have h4 : (fun i => s (e i)) = e := funext hse
      rw [h4]
    rw [ev_mul, hvU, ← ev_mul, hc, ev_smul_tensor_eq_smul, h2]
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
  have hval := periodMatrix_eigenvalue_card_filter (ev e v) U χ hA' hB' I hmax
  rw [hkey] at hval
  exact hval

end MumfordTateTateForms
