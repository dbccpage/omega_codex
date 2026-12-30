import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.EilenbergZilber.ShuffleRecursion
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.EilenbergZilberCocycle
variable {V : Type}
open ArtinSoluble.Z.K (cob)

theorem cob_erase {I A : Type} [AddCommGroup A] : ∀ (s : List I) (f : List I → A),
    cob f s = ∑ j ∈ Finset.range s.length, ((-1 : ℤ) ^ j) • f (s.eraseIdx j) := by
  intro s
  induction s with
  | nil => intro f; simp [ArtinGaloisProofs.EilenbergZilberSlant.cob_nil]
  | cons x xs ih =>
    intro f
    rw [ArtinGaloisProofs.EilenbergZilberSlant.cob_cons, ih, List.length_cons, Finset.sum_range_succ']
    simp only [List.eraseIdx_cons_succ, List.eraseIdx_cons_zero, pow_succ, mul_neg, mul_one, neg_smul,
      Finset.sum_neg_distrib, pow_zero, one_smul]
    abel

theorem sh_zero {W A : Type} [AddCommGroup A] (X : List V) : ∀ (Y : List W) (c : List (V × W) → A),
    (∀ l, l.length + 1 = X.length + Y.length → (∀ z ∈ l, z.1 ∈ X ∧ z.2 ∈ Y) → c l = 0) →
      ArtinGaloisProofs.EilenbergZilberSlant.sh X Y c = 0 := by
  induction X with
  | nil => intro Y c _; exact ArtinGaloisProofs.EilenbergZilberSlant.sh_nil_left Y c
  | cons x xs ihx =>
    intro Y
    induction Y with
    | nil => intro c _; exact ArtinGaloisProofs.EilenbergZilberSlant.sh_nil_right _ c
    | cons y ys ihy =>
      intro c h
      rw [ArtinGaloisProofs.EilenbergZilberSlant.sh_cons, ihx (y :: ys), ihy]
      · split_ifs with hh
        · rw [h [(x, y)] (by simp [hh.1, hh.2]) (by simp)]
          simp
        · simp
      · intro l hl hm
        refine h _ (by simp only [List.length_cons] at hl ⊢; omega) ?_
        intro z hz
        rcases List.mem_cons.1 hz with rfl | hz
        · simp
        · exact ⟨(hm z hz).1, List.mem_cons_of_mem _ (hm z hz).2⟩
      · intro l hl hm
        refine h _ (by simp only [List.length_cons] at hl ⊢; omega) ?_
        intro z hz
        rcases List.mem_cons.1 hz with rfl | hz
        · simp
        · exact ⟨List.mem_cons_of_mem _ (hm z hz).1, (hm z hz).2⟩

def onList (d : V × V) (C : (ℕ → V × V) → ℂ) : List (V × V) → ℂ := fun l => C (fun n => l.getD n d)

theorem shuffleSum_eq_list_shuffle {S : Set V} {M : ℕ} {C : (ℕ → V × V) → ℂ} (hC : ArtinGalois.GaussianPrismHomotopy.Coc S M C) (d : V × V)
    (p p' : ℕ) (hM : M = p + p' + 1) (x' x : ℕ → V) :
    ArtinGalois.GaussianPrismHomotopy.shN p p' C x' x = ArtinGaloisProofs.EilenbergZilberSlant.sh (L (p + 1) x') (L (p' + 1) x) (onList d C) := by
  rw [shuffleSum_eq_recursion, ← G_eq_sh (p + p') p p' rfl]
  congr 1
  funext w
  apply hC.1
  intro n hn
  have h1 : n < (L (p + p' + 1) w).length := by simp only [L, List.length_ofFn]; omega
  rw [List.getD_eq_getElem _ d h1]
  simp only [L, List.getElem_ofFn]

theorem sh_cob_eq {S : Set V} {M : ℕ} {C : (ℕ → V × V) → ℂ} (hC : ArtinGalois.GaussianPrismHomotopy.Coc S M C) (d : V × V)
    (a b : ℕ) (hM : a + b = M + 2) (hab : ¬ (a = 1 ∧ b = 1)) (x' x : ℕ → V)
    (hx' : ∀ n < a, x' n ∈ S) (hx : ∀ n < b, x n ∈ S) :
    (∑ j ∈ Finset.range a, (-1 : ℂ) ^ j * ArtinGaloisProofs.EilenbergZilberSlant.sh ((L a x').eraseIdx j) (L b x) (onList d C))
      + (-1) ^ (a + 1) *
        ∑ k ∈ Finset.range b, (-1 : ℂ) ^ k * ArtinGaloisProofs.EilenbergZilberSlant.sh (L a x') ((L b x).eraseIdx k) (onList d C) = 0 := by
  have key := ArtinGaloisProofs.EilenbergZilberSlant.sh_cob (L a x') (L b x) (onList d C)
  have h0 : ArtinGaloisProofs.EilenbergZilberSlant.sh (L a x') (L b x) (cob (onList d C)) = 0 := by
    apply sh_zero
    intro l hl hm
    simp only [L, List.length_ofFn] at hl
    have hM' : l.length = M + 1 := by omega
    have h := hC.2 (fun n => l.getD n d) (fun n hn => by
      have hn' : n < l.length := by omega
      have h2 := hm l[n] (List.getElem_mem hn')
      simp only [L, List.mem_ofFn] at h2
      obtain ⟨⟨i, hi⟩, ⟨k, hk⟩⟩ := h2
      simp only [List.getD_eq_getElem _ d hn']
      exact ⟨hi ▸ hx' i i.isLt, hk ▸ hx k k.isLt⟩)
    rw [cob_erase, hM', ← h]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [zsmul_eq_mul]
    push_cast
    congr 1
    apply hC.1
    intro n hn
    have h1 : n < (l.eraseIdx m).length := by
      have := Finset.mem_range.1 hm
      rw [List.length_eraseIdx]
      split_ifs <;> omega
    have h2 : ArtinGalois.GaussianPrismHomotopy.sk m n < l.length := by
      simp only [ArtinGalois.GaussianPrismHomotopy.sk]
      split_ifs <;> omega
    simp only [Function.comp_apply]
    rw [List.getD_eq_getElem _ d h1, List.getD_eq_getElem _ d h2, List.getElem_eraseIdx]
    simp only [ArtinGalois.GaussianPrismHomotopy.sk]
    split_ifs <;> rfl
  have ha : (L a x').length = a := by simp [L]
  have hb : (L b x).length = b := by simp [L]
  rw [h0, cob_erase, cob_erase, ha, hb, if_neg hab, add_zero] at key
  simp only [zsmul_eq_mul] at key
  push_cast at key
  exact key.symm

end ArtinGaloisProofs.EilenbergZilberCocycle

namespace ArtinGalois.GaussianPrismHomotopy
open ArtinGaloisProofs.EilenbergZilberCocycle

theorem eilenbergZilber_holds : ArtinGalois.GaussianPrismHomotopy.EilenbergZilberShuffle := by
  unfold ArtinGalois.GaussianPrismHomotopy.EilenbergZilberShuffle
  intro V S p p' C x'' x
  refine ⟨fun hC hx'' hx => ?_, fun hC hx'' hx => ⟨?_, ?_⟩⟩
  · have key := sh_cob_eq hC (x'' 0, x 0) (p + 2) (p' + 2) (by omega) (by omega) x'' x
      (fun n hn => hx'' n (by omega)) (fun n hn => hx n (by omega))
    have e1 : ∀ j ∈ Finset.range (p + 2), (-1 : ℂ) ^ j * shN p (p' + 1) C (x'' ∘ sk j) x = (-1) ^ j *
        ArtinGaloisProofs.EilenbergZilberSlant.sh ((L (p + 2) x'').eraseIdx j) (L (p' + 2) x) (onList (x'' 0, x 0) C) := fun j hj => by
      rw [shuffleSum_eq_list_shuffle hC (x'' 0, x 0) p (p' + 1) (by omega),
        L_erase (p + 1) j (by have := Finset.mem_range.1 hj; omega)]
    have e2 : ∀ k ∈ Finset.range (p' + 2), (-1 : ℂ) ^ k * shN (p + 1) p' C x'' (x ∘ sk k) = (-1) ^ k *
        ArtinGaloisProofs.EilenbergZilberSlant.sh (L (p + 2) x'') ((L (p' + 2) x).eraseIdx k) (onList (x'' 0, x 0) C) := fun k hk => by
      rw [shuffleSum_eq_list_shuffle hC (x'' 0, x 0) (p + 1) p' (by omega),
        L_erase (p' + 1) k (by have := Finset.mem_range.1 hk; omega)]
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2]
    rw [show (-1 : ℂ) ^ (p + 2 + 1) = -(-1) ^ p by ring] at key
    linear_combination key
  · have key := sh_cob_eq hC (x'' 0, x 0) (p + 2) 1 (by omega) (by omega) x'' x
      (fun n hn => hx'' n (by omega)) (fun n hn => hx n (by omega))
    simp only [Finset.range_one, Finset.sum_singleton] at key
    rw [show (L 1 x).eraseIdx 0 = [] by simp [L], ArtinGaloisProofs.EilenbergZilberSlant.sh_nil_right, mul_zero, mul_zero, add_zero] at key
    refine (Finset.sum_congr rfl fun j hj => ?_).trans key
    rw [shuffleSum_eq_list_shuffle hC (x'' 0, x 0) p 0 rfl, L_erase (p + 1) j (by have := Finset.mem_range.1 hj; omega)]
  · have key := sh_cob_eq hC (x 0, x'' 0) 1 (p + 2) (by omega) (by omega) x x''
      (fun n hn => hx n (by omega)) (fun n hn => hx'' n (by omega))
    simp only [Finset.range_one, Finset.sum_singleton] at key
    rw [show (L 1 x).eraseIdx 0 = [] by simp [L], ArtinGaloisProofs.EilenbergZilberSlant.sh_nil_left, mul_zero, zero_add] at key
    simp only [show (-1 : ℂ) ^ (1 + 1) = 1 by norm_num, one_mul] at key
    refine (Finset.sum_congr rfl fun k hk => ?_).trans key
    rw [shuffleSum_eq_list_shuffle hC (x 0, x'' 0) 0 p (by omega), L_erase (p + 1) k (by have := Finset.mem_range.1 hk; omega)]

end ArtinGalois.GaussianPrismHomotopy
