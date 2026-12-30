import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.SortingHomotopy.SortingChainMap
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SortingHomotopyCoboundary
variable {Z : Type} {m : ℕ}

def SortingConeHomotopy (ty : Z → Fin m) (φ : Z → Z) : (k : ℕ) → (Fin k → Z) → (Fin (k + 1) → Z) →₀ ℤ
  | 0, _ => 0
  | k + 1, x => lift (fun t => Finsupp.single (Fin.cons (x 0) t) 1)
      (Finsupp.single x 1 - psi ty (k + 1) (φ ∘ x) - ∑ i : Fin (k + 1), ((-1 : ℤ) ^ i.val) • SortingConeHomotopy ty φ k (x ∘ i.succAbove))

theorem Kc_succ_eq_cone (ty : Z → Fin m) (φ : Z → Z) {k : ℕ} (x : Fin (k + 1) → Z) :
    SortingConeHomotopy ty φ (k + 1) x = lift (fun t => Finsupp.single (Fin.cons (x 0) t) 1)
      (Finsupp.single x 1 - psi ty (k + 1) (φ ∘ x) - ∑ i : Fin (k + 1), ((-1 : ℤ) ^ i.val) • SortingConeHomotopy ty φ k (x ∘ i.succAbove)) := rfl

def bK (ty : Z → Fin m) (φ : Z → Z) : (k : ℕ) → (Fin k → Z) → ((Fin k → Z) → ℂ) → ℂ
  | 0, _, _ => 0
  | k + 1, x, h => ∑ i : Fin (k + 1), (-1 : ℂ) ^ i.val * ev (SortingConeHomotopy ty φ k (x ∘ i.succAbove)) h

theorem alternating_sum_bK_eq_zero (ty : Z → Fin m) (φ : Z → Z) (k : ℕ) (x : Fin (k + 1) → Z) (h : (Fin k → Z) → ℂ) :
    ∑ i : Fin (k + 1), (-1 : ℂ) ^ i.val * bK ty φ k (x ∘ i.succAbove) h = 0 := by
  cases k with
  | zero => simp [bK]
  | succ k =>
    have := coboundary_coboundary₂ (fun z => ev (SortingConeHomotopy ty φ k z) h) x
    unfold dl at this
    simpa [bK] using this

theorem eq_ev_psi_add_ev_Kc_add_bK (ty : Z → Fin m) (φ : Z → Z) (k : ℕ) (x : Fin k → Z)
    (hx : ∀ i j, ty (φ (x i)) = ty (φ (x j)) → φ (x i) = φ (x j)) (h : (Fin k → Z) → ℂ) :
    h x = ev (psi ty k (φ ∘ x)) h + ev (SortingConeHomotopy ty φ k x) (dl h) + bK ty φ k x h := by
  induction k with
  | zero =>
    simp only [SortingConeHomotopy, bK, psi, ev_single, ev_zero, add_zero]
    congr 1
    funext j; exact Fin.elim0 j
  | succ k ih =>
    set h' : (Fin k → Z) → ℂ := fun s => h (Fin.cons (x 0) s) with hh'
    set w := Finsupp.single x 1 - psi ty (k + 1) (φ ∘ x) - ∑ i : Fin (k + 1), ((-1 : ℤ) ^ i.val) • SortingConeHomotopy ty φ k (x ∘ i.succAbove) with hw
    have e1 : ev (SortingConeHomotopy ty φ (k + 1) x) (dl h) = ev w h - ev w (dl h') := by
      rw [Kc_succ_eq_cone, ev_lift, ← hw, ← chainEval_sub_fun]
      refine ev_congr _ _ _ fun t _ => ?_
      rw [ev_single, dl_cons_cone_identity]
    have e2 : ev w h = h x - ev (psi ty (k + 1) (φ ∘ x)) h - bK ty φ (k + 1) x h := by
      rw [hw, ev_sub, ev_sub, ev_single, ev_alternating_sum]; rfl
    have e3 : ev w (dl h') = dl h' x - ev (psi ty (k + 1) (φ ∘ x)) (dl h') -
        ∑ i : Fin (k + 1), (-1 : ℂ) ^ i.val * ev (SortingConeHomotopy ty φ k (x ∘ i.succAbove)) (dl h') := by
      rw [hw, ev_sub, ev_sub, ev_single, ev_alternating_sum]
    have e4 := psi_chain ty k (φ ∘ x) hx h'
    have e5 : ∑ i : Fin (k + 1), (-1 : ℂ) ^ i.val * ev (SortingConeHomotopy ty φ k (x ∘ i.succAbove)) (dl h') =
        dl h' x - ∑ i : Fin (k + 1), (-1 : ℂ) ^ i.val * ev (psi ty k ((φ ∘ x) ∘ i.succAbove)) h' -
        ∑ i : Fin (k + 1), (-1 : ℂ) ^ i.val * bK ty φ k (x ∘ i.succAbove) h' := by
      have hd : dl h' x = ∑ i : Fin (k + 1), (-1 : ℂ) ^ i.val * h' (x ∘ i.succAbove) := rfl
      rw [hd, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : h' (x ∘ i.succAbove) = ev (psi ty k ((φ ∘ x) ∘ i.succAbove)) h' +
          ev (SortingConeHomotopy ty φ k (x ∘ i.succAbove)) (dl h') + bK ty φ k (x ∘ i.succAbove) h' :=
        ih (x ∘ i.succAbove) (fun a b hab => hx _ _ hab) h'
      rw [hi]; ring
    have e6 := alternating_sum_bK_eq_zero ty φ k x h'
    linear_combination -e1 - e2 + e3 - e4 - e5 + e6

theorem carr_Kc_range_union (ty : Z → Fin m) (φ : Z → Z) (k : ℕ) (x : Fin k → Z) :
    SupportSatisfies (fun t => ∀ j, t j ∈ Set.range x ∪ Set.range (φ ∘ x)) (SortingConeHomotopy ty φ k x) := by
  induction k with
  | zero => exact carr_zero₂ _
  | succ k ih =>
    rw [Kc_succ_eq_cone]
    have hw : SupportSatisfies (fun t => ∀ j, t j ∈ Set.range x ∪ Set.range (φ ∘ x))
        (Finsupp.single x 1 - psi ty (k + 1) (φ ∘ x) - ∑ i : Fin (k + 1), ((-1 : ℤ) ^ i.val) • SortingConeHomotopy ty φ k (x ∘ i.succAbove)) := by
      refine carr_sub₂ (carr_sub₂ (carr_single₂ _ fun j => Or.inl ⟨j, rfl⟩) ?_) ?_
      · refine carr_mono₂ ?_ (carr_psi_incr_sub ty (k + 1) (φ ∘ x))
        rintro t ⟨_, h2⟩ j
        obtain ⟨a, ha⟩ := h2 j
        exact Or.inr ⟨a, ha.symm⟩
      · refine carr_sum₂ _ _ fun i _ => carr_zsmul₂ _ (carr_mono₂ ?_ (ih (x ∘ i.succAbove)))
        intro t ht j
        rcases ht j with ⟨a, ha⟩ | ⟨a, ha⟩
        · exact Or.inl ⟨i.succAbove a, ha⟩
        · exact Or.inr ⟨i.succAbove a, ha⟩
    refine carr_lift₂ _ _ fun t ht => carr_single₂ _ fun j => ?_
    have := hw t ht
    induction j using Fin.cases with
    | zero => exact Or.inl ⟨0, rfl⟩
    | succ j => simpa using this j

theorem ev_Kc_comp (ty : Z → Fin m) (φ : Z → Z) (s : Z → Z) (hφ : ∀ z, φ (s z) = s (φ z)) (k : ℕ) (x : Fin k → Z)
    (hs : ∀ i, ty (s (φ (x i))) = ty (φ (x i))) (f : (Fin (k + 1) → Z) → ℂ) :
    ev (SortingConeHomotopy ty φ k (s ∘ x)) f = ev (SortingConeHomotopy ty φ k x) (fun t => f (s ∘ t)) := by
  induction k with
  | zero => simp only [SortingConeHomotopy, ev_zero]
  | succ k ih =>
    rw [Kc_succ_eq_cone, Kc_succ_eq_cone, ev_lift, ev_lift]
    simp only [ev_single]
    rw [ev_sub, ev_sub, ev_sub, ev_sub, ev_single, ev_single, ev_alternating_sum, ev_alternating_sum]
    have hG : ∀ t : Fin (k + 1) → Z, f (Fin.cons ((s ∘ x) 0) (s ∘ t)) = f (s ∘ Fin.cons (x 0) t) := by
      intro t; rw [Fin.comp_cons]; rfl
    have hpsi : ev (psi ty (k + 1) (φ ∘ (s ∘ x))) (fun t => f (Fin.cons ((s ∘ x) 0) t)) =
        ev (psi ty (k + 1) (φ ∘ x)) (fun t => f (s ∘ Fin.cons (x 0) t)) := by
      rw [show φ ∘ (s ∘ x) = s ∘ (φ ∘ x) from funext fun i => hφ _, psi_equiv ty s (k + 1) (φ ∘ x) hs]
      exact ev_congr _ _ _ fun t _ => hG t
    rw [hpsi, hG x]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    refine (ih (x ∘ i.succAbove) (fun a => hs _) (fun t => f (Fin.cons ((s ∘ x) 0) t))).trans ?_
    exact ev_congr _ _ _ fun t _ => hG t

end ArtinGaloisProofs.SortingHomotopyCoboundary
