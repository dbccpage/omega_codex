import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.ClassFunctionDegree.SignedPermutations
set_option autoImplicit false
open Finset
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.ClassFunctionDegree
open ArtinGalois.AW ArtinGalois.BalanceStatements

theorem mem_traceSpan_of_isClass_symplectic (n : ℕ) (htor : ∀ g : grp n False, ∃ a : grp n False, (a * g * a⁻¹).val.val.IsDiag) :
    ∀ j, ∀ f ∈ Deg n False j, IsClass f → f ∈ TrSpan n False j := by
  have hSm : ∀ a ∈ ({1, -1} : Finset ℤˣ), ∀ b ∈ ({1, -1} : Finset ℤˣ), a * b ∈ ({1, -1} : Finset ℤˣ) := by
    intro a ha b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb ⊢
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp
  refine classDeg_gen n False {g | g.val.val.IsDiag} (xs n) {1, -1} (by simp) hSm 1 ?_ ?_ ?_ ?_ ?_ htor
  · intro g hg i; exact diag_ne g.val hg _
  · intro a b
    by_cases hab : a = b
    · subst hab
      obtain ⟨u, rfl⟩ := (signedIndexEquiv n).surjective a
      exact ⟨1, DiagonalExponents₃ u, deg_Ex u, fun g hg => by rw [one_mul]; exact diag_enc_eq_laurentMonomial n g hg u⟩
    · exact ⟨0, 0, by simp [deg], fun g hg => by rw [(hg : g.val.val.IsDiag) hab, zero_mul]⟩
  · intro a b
    by_cases hab : a = b
    · subst hab
      obtain ⟨u, rfl⟩ := (signedIndexEquiv n).surjective a
      refine ⟨1, -DiagonalExponents₃ u, by rw [deg_neg]; exact deg_Ex u, fun g hg => ?_⟩
      rw [one_mul, laurentMonomial_neg, ← diag_enc_eq_laurentMonomial n g hg u, starRingEnd_apply]
      exact diag_star g.val hg _
    · exact ⟨0, 0, by simp [deg], fun g hg => by rw [(hg : g.val.val.IsDiag) hab, map_zero, zero_mul]⟩
  · intro π ε
    let f : Fin n → Bool := fun i => decide ((ε i : ℤˣ) = -1)
    have hε : ∀ i, ((ε i : ℤˣ) : ℤ) = if f i then -1 else 1 := by
      intro i
      have h := (ε i).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h <;> simp [f, h]
    let σ : Equiv.Perm (Fin (2 * n + 1)) := ((signedIndexEquiv n).symm.trans (Equiv.optionCongr (tau π f))).trans (signedIndexEquiv n)
    have hσ : ∀ u, σ (enc n u) = enc n (u.map (tau π f)) := by
      intro u
      show signedIndexEquiv n ((Equiv.optionCongr (tau π f)) ((signedIndexEquiv n).symm (signedIndexEquiv n u))) = _
      rw [Equiv.symm_apply_apply]; rfl
    let s : Fin (2 * n + 1) → ℂ := fun a => sx f ((signedIndexEquiv n).symm a)
    have hse : ∀ u, s (enc n u) = sx f u := fun u => congrArg (sx f) ((signedIndexEquiv n).symm_apply_apply u)
    have hsv : ∀ u, sx f u * star (sx f u) = 1 := by
      intro u
      rcases u with _ | ⟨_ | _, i⟩ <;> simp [sx] <;> split_ifs <;> norm_num
    have hs : ∀ a, s a * star (s a) = 1 := fun a => hsv _
    have hsurj : ∀ a, ∃ u, a = σ (enc n u) := fun a =>
      ⟨(signedIndexEquiv n).symm (σ.symm a), by rw [← signedIndexEquiv_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]⟩
    have hmem : (⟨MonomialMatrix σ s, monomialMatrix_mem_unitaryGroup σ s hs⟩ : OddUnitaryGroup n) ∈ grp n False := by
      rw [mem_grp_false]
      refine ⟨?_, ?_⟩
      · ext a b
        obtain ⟨u, rfl⟩ := hsurj a
        obtain ⟨v, rfl⟩ := hsurj b
        show ((MonomialMatrix σ s).transpose * DegenerateAlternatingMatrix n * MonomialMatrix σ s) (σ (enc n u)) (σ (enc n v)) = _
        rw [transpose_monomialMatrix_mul_mul_apply, hse, hse, formMatrix_signedIndex_apply, hσ, hσ, formMatrix_signedIndex_apply, sign_J]
      · funext a
        obtain ⟨u, rfl⟩ := (signedIndexEquiv n).surjective a
        show Matrix.mulVec (MonomialMatrix σ s) (Pi.single (0 : Fin (2 * n + 1)) (1 : ℂ) : Fin (2 * n + 1) → ℂ) (enc n u) = (Pi.single (0 : Fin (2 * n + 1)) (1 : ℂ) : Fin (2 * n + 1) → ℂ) (enc n u)
        rw [monomialMatrix_mulVec, hσ, hse]
        rcases u with _ | p
        · simp [sx, enc]
        · rw [Option.map_some, Pi.single_eq_of_ne (some_ne n _), Pi.single_eq_of_ne (some_ne n _),
            mul_zero]
    let w : grp n False := ⟨⟨MonomialMatrix σ s, monomialMatrix_mem_unitaryGroup σ s hs⟩, hmem⟩
    refine ⟨w, fun g hg => ?_⟩
    have hd : g.val.val = Matrix.diagonal (fun a => g.val.val a a) := (hg : g.val.val.IsDiag).diagonal_diag.symm
    have hconj : (w * g * w⁻¹).val.val = Matrix.diagonal (fun a => g.val.val (σ a) (σ a)) := by
      rw [conj_val, hd]
      show MonomialMatrix σ s * _ * star (MonomialMatrix σ s) = _
      rw [monomialMatrix_conj_diagonal]
      congr 1; funext a
      simp only [Matrix.diagonal_apply_eq]
      calc s a * g.val.val (σ a) (σ a) * star (s a) = (s a * star (s a)) * g.val.val (σ a) (σ a) := by ring
        _ = _ := by rw [hs a, one_mul]
    refine ⟨?_, fun i => ?_⟩
    · show (w * g * w⁻¹).val.val.IsDiag
      rw [hconj]; exact Matrix.isDiag_diagonal _
    · show (w * g * w⁻¹).val.val (enc n (some (false, i))) (enc n (some (false, i))) = _
      rw [hconj, Matrix.diagonal_apply_eq, hσ, Option.map_some, hε i, diag_enc_eq_laurentMonomial n g hg]
      simp only [tau, Equiv.coe_fn_mk, Bool.false_xor]
      cases hfi : f i
      · simp only [DiagonalExponents₃, laurentMonomial_single, Bool.false_eq_true, if_false, zpow_one]
      · simp only [DiagonalExponents₃, laurentMonomial_single, if_true]
  · intro g hg m
    rw [trace_zpow_diag n False g hg, psum_one_neg_one, ← Equiv.sum_comp (signedIndexEquiv n), Fintype.sum_option,
      Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [signedIndexEquiv_apply, diag_enc_eq_laurentMonomial n g hg, DiagonalExponents₃, laurentMonomial_single]
    simp only [monR, Pi.zero_apply, zpow_zero, Finset.prod_const_one, one_zpow, zpow_one, ← zpow_mul,
      neg_one_mul, Finset.sum_add_distrib]
    ring

end ArtinGaloisProofs.ClassFunctionDegree
