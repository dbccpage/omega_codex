import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.SortingHomotopy.Coboundary
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SortingHomotopyCoboundary
variable {Z : Type} {m : ℕ}

def argminIndex {k : ℕ} (u : Fin (k + 1) → Fin m) : Fin (k + 1) :=
  Classical.choose (Finset.exists_min_image Finset.univ u Finset.univ_nonempty)

theorem apply_amin_le {k : ℕ} (u : Fin (k + 1) → Fin m) (j : Fin (k + 1)) : u (argminIndex u) ≤ u j :=
  (Classical.choose_spec (Finset.exists_min_image Finset.univ u Finset.univ_nonempty)).2 j (Finset.mem_univ j)

def mv (ty : Z → Fin m) {k : ℕ} (x : Fin (k + 1) → Z) : Z := x (argminIndex fun i => ty (x i))

def cnd (ty : Z → Fin m) (c : Z) {k : ℕ} (t : Fin k → Z) : Prop := ∀ j, ty c < ty (t j)

def truncatedCone (ty : Z → Fin m) (c : Z) {k : ℕ} (t : Fin k → Z) : (Fin (k + 1) → Z) →₀ ℤ :=
  if cnd ty c t then Finsupp.single (Fin.cons c t) 1 else 0

def psi (ty : Z → Fin m) : (k : ℕ) → (Fin k → Z) → (Fin k → Z) →₀ ℤ
  | 0, x => Finsupp.single x 1
  | k + 1, x => lift (truncatedCone ty (mv ty x)) (∑ i : Fin (k + 1), ((-1 : ℤ) ^ i.val) • psi ty k (x ∘ i.succAbove))

def Incr (ty : Z → Fin m) {k : ℕ} (t : Fin k → Z) : Prop := ∀ i j, i < j → ty (t i) < ty (t j)
def Sub {k k' : ℕ} (t : Fin k → Z) (x : Fin k' → Z) : Prop := ∀ j, ∃ i, t j = x i

theorem psi_succ (ty : Z → Fin m) {k : ℕ} (x : Fin (k + 1) → Z) :
    psi ty (k + 1) x = lift (truncatedCone ty (mv ty x)) (∑ i : Fin (k + 1), ((-1 : ℤ) ^ i.val) • psi ty k (x ∘ i.succAbove)) := rfl

theorem ev_alternating_sum {k k' : ℕ} (F : (Fin k → Z) → (Fin k' → Z) →₀ ℤ) (x : Fin (k + 1) → Z) (f : (Fin k' → Z) → ℂ) :
    ev (∑ i : Fin (k + 1), ((-1 : ℤ) ^ i.val) • F (x ∘ i.succAbove)) f = ∑ i : Fin (k + 1), (-1 : ℂ) ^ i.val * ev (F (x ∘ i.succAbove)) f := by
  rw [ev_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ev_zsmul]; push_cast; rfl

theorem ev_truncatedCone (ty : Z → Fin m) (c : Z) {k : ℕ} (t : Fin k → Z) (f : (Fin (k + 1) → Z) → ℂ) :
    ev (truncatedCone ty c t) f = if cnd ty c t then f (Fin.cons c t) else 0 := by
  unfold truncatedCone
  split_ifs
  · exact ev_single _ _
  · exact ev_zero _

theorem incr_cons (ty : Z → Fin m) {c : Z} {k : ℕ} {t : Fin k → Z} (hc : cnd ty c t) (ht : Incr ty t) :
    Incr ty (Fin.cons c t : Fin (k + 1) → Z) := by
  intro i j hij
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => exact absurd hij (lt_irrefl _)
    | succ j => simpa using hc j
  | succ i =>
    induction j using Fin.cases with
    | zero => exact absurd hij (Fin.not_lt_zero _)
    | succ j => simpa using ht i j (Fin.succ_lt_succ_iff.1 hij)

theorem carr_psi_incr_sub (ty : Z → Fin m) (k : ℕ) (x : Fin k → Z) :
    SupportSatisfies (fun t => Incr ty t ∧ Sub t x) (psi ty k x) := by
  induction k with
  | zero =>
    refine carr_single₂ _ ⟨fun i => Fin.elim0 i, fun j => Fin.elim0 j⟩
  | succ k ih =>
    rw [psi_succ]
    have hy : SupportSatisfies (fun t => Incr ty t ∧ Sub t x) (∑ i : Fin (k + 1), ((-1 : ℤ) ^ i.val) • psi ty k (x ∘ i.succAbove)) := by
      refine carr_sum₂ _ _ fun i _ => carr_zsmul₂ _ (carr_mono₂ ?_ (ih (x ∘ i.succAbove)))
      rintro t ⟨h1, h2⟩
      exact ⟨h1, fun j => by obtain ⟨a, ha⟩ := h2 j; exact ⟨i.succAbove a, ha⟩⟩
    refine carr_lift₂ _ _ fun t ht => ?_
    obtain ⟨h1, h2⟩ := hy t ht
    unfold truncatedCone
    split_ifs with hc
    · refine carr_single₂ _ ⟨incr_cons ty hc h1, fun j => ?_⟩
      induction j using Fin.cases with
      | zero => exact ⟨_, rfl⟩
      | succ j => simpa using h2 j
    · exact carr_zero₂ _

theorem psi_equiv (ty : Z → Fin m) (s : Z → Z) (k : ℕ) (x : Fin k → Z) (hs : ∀ i, ty (s (x i)) = ty (x i))
    (f : (Fin k → Z) → ℂ) : ev (psi ty k (s ∘ x)) f = ev (psi ty k x) (fun t => f (s ∘ t)) := by
  induction k with
  | zero => simp only [psi, ev_single]
  | succ k ih =>
    have hmv : mv ty (s ∘ x) = s (mv ty x) := by
      unfold mv
      have : (fun i => ty ((s ∘ x) i)) = fun i => ty (x i) := funext hs
      rw [this]; rfl
    rw [psi_succ, psi_succ, ev_lift, ev_lift, hmv, ev_alternating_sum, ev_alternating_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [show (s ∘ x) ∘ i.succAbove = s ∘ (x ∘ i.succAbove) from rfl, ih (x ∘ i.succAbove) (fun a => hs _)]
    refine ev_congr _ _ _ fun t ht => ?_
    obtain ⟨_, h2⟩ := carr_psi_incr_sub ty k _ t ht
    rw [ev_truncatedCone, ev_truncatedCone]
    have hc : cnd ty (s (mv ty x)) (s ∘ t) ↔ cnd ty (mv ty x) t := by
      unfold cnd mv
      rw [hs]
      refine forall_congr' fun j => ?_
      obtain ⟨a, ha⟩ := h2 j
      simp only [Function.comp_apply, ha, hs]
    by_cases h : cnd ty (mv ty x) t
    · rw [if_pos (hc.2 h), if_pos h, Fin.comp_cons]
    · rw [if_neg (fun h' => h (hc.1 h')), if_neg h]

theorem kl (ty : Z → Fin m) {k : ℕ} (f : (Fin (k + 1) → Z) → ℂ) (c : Z) (t : Fin (k + 1) → Z)
    (hmin : ∀ j, ty c ≤ ty (t j)) (heq : ∀ j, ty (t j) = ty c → t j = c) (ht : Incr ty t) :
    ev (truncatedCone ty c t) (dl f) = f t - dl (fun s => ev (truncatedCone ty c s) f) t := by
  rw [ev_truncatedCone]
  by_cases h : cnd ty c t
  · rw [if_pos h, dl_cons_cone_identity]
    congr 1
    unfold dl
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    show f (Fin.cons c (t ∘ i.succAbove)) = ev (truncatedCone ty c (t ∘ i.succAbove)) f
    rw [ev_truncatedCone, if_pos (show cnd ty c (t ∘ i.succAbove) from fun j => h _)]
  · rw [if_neg h]
    obtain ⟨j0, hj0⟩ : ∃ j0, ¬ ty c < ty (t j0) := by
      by_contra hh; push Not at hh; exact h hh
    have e0 : ty (t j0) = ty c := le_antisymm (not_lt.1 hj0) (hmin j0)
    have hj : j0 = 0 := by
      by_contra hne
      have := ht 0 j0 (Fin.pos_iff_ne_zero.2 hne)
      rw [e0] at this
      exact absurd (hmin 0) (not_le.2 this)
    subst hj
    have ht0 : t 0 = c := heq 0 e0
    unfold dl
    rw [Fin.sum_univ_succ]
    have h1 : ev (truncatedCone ty c (t ∘ (0 : Fin (k + 1)).succAbove)) f = f t := by
      rw [ev_truncatedCone, if_pos]
      · congr 1
        funext j
        induction j using Fin.cases with
        | zero => simpa using ht0.symm
        | succ j => simp [Fin.succAbove_zero]
      · intro j
        rw [← ht0]
        simpa [Fin.succAbove_zero] using ht 0 j.succ (Fin.succ_pos j)
    have h2 : ∀ i : Fin k, ev (truncatedCone ty c (t ∘ i.succ.succAbove)) f = 0 := by
      intro i
      rw [ev_truncatedCone, if_neg]
      intro hc
      have := hc ⟨0, i.pos⟩
      have e : (i.succ).succAbove ⟨0, i.pos⟩ = 0 := Fin.ext (by simp [Fin.succAbove, Fin.lt_def])
      simp only [Function.comp_apply, e, ht0] at this
      exact lt_irrefl _ this
    simp only [h1, h2, mul_zero, Finset.sum_const_zero, Fin.val_zero, pow_zero, one_mul, add_zero, sub_self]

theorem psi_chain (ty : Z → Fin m) (k : ℕ) (x : Fin (k + 1) → Z) (hx : ∀ i j, ty (x i) = ty (x j) → x i = x j)
    (f : (Fin k → Z) → ℂ) :
    ev (psi ty (k + 1) x) (dl f) = ∑ i : Fin (k + 1), (-1 : ℂ) ^ i.val * ev (psi ty k (x ∘ i.succAbove)) f := by
  induction k with
  | zero =>
    rw [psi_succ, ev_lift, ← ev_alternating_sum]
    refine ev_congr _ _ _ fun t _ => ?_
    rw [ev_truncatedCone, if_pos (show cnd ty (mv ty x) t from fun j => Fin.elim0 j)]
    unfold dl
    rw [Fin.sum_univ_succ]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    rw [show ((0 : Fin (0 + 1)) : ℕ) = 0 from rfl, pow_zero, one_mul]
    congr 1
  | succ k ih =>
    rw [psi_succ, ev_lift, ← ev_alternating_sum]
    set y := ∑ i : Fin (k + 2), ((-1 : ℤ) ^ i.val) • psi ty (k + 1) (x ∘ i.succAbove) with hy
    have hcy : SupportSatisfies (fun t => Incr ty t ∧ Sub t x) y := by
      refine carr_sum₂ _ _ fun i _ => carr_zsmul₂ _ (carr_mono₂ ?_ (carr_psi_incr_sub ty (k + 1) (x ∘ i.succAbove)))
      rintro t ⟨h1, h2⟩
      exact ⟨h1, fun j => by obtain ⟨a, ha⟩ := h2 j; exact ⟨i.succAbove a, ha⟩⟩
    have step : ev y (fun t => ev (truncatedCone ty (mv ty x) t) (dl f)) =
        ev y (fun t => f t - dl (fun s => ev (truncatedCone ty (mv ty x) s) f) t) := by
      refine ev_congr _ _ _ fun t ht => ?_
      obtain ⟨h1, h2⟩ := hcy t ht
      refine kl ty f _ t (fun j => ?_) (fun j hj => ?_) h1
      · obtain ⟨a, ha⟩ := h2 j; rw [ha]; exact apply_amin_le (fun i => ty (x i)) a
      · obtain ⟨a, ha⟩ := h2 j; rw [ha] at hj ⊢; exact hx _ _ hj
    rw [step, chainEval_sub_fun]
    have hz : ev y (dl fun s => ev (truncatedCone ty (mv ty x) s) f) = 0 := by
      rw [hy, ev_alternating_sum]
      rw [← coboundary_coboundary₂ (fun z => ev (psi ty k z) (fun s => ev (truncatedCone ty (mv ty x) s) f)) x]
      unfold dl
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      have := ih (x ∘ i.succAbove) (fun a b h => hx _ _ h) (fun s => ev (truncatedCone ty (mv ty x) s) f)
      unfold dl at this
      rw [this]
    rw [hz, sub_zero]

theorem psi_top (ty : Z → Fin m) (σ : Fin m → Z) (hσ : ∀ i, ty (σ i) = i) (x : Fin m → Z) (hx : ∀ j, ∃ i, x j = σ i) :
    SupportSatisfies (fun t => t = σ) (psi ty m x) := by
  refine carr_mono₂ ?_ (carr_psi_incr_sub ty m x)
  rintro t ⟨h1, h2⟩
  have hid : (fun j => ty (t j)) = id := StrictMono.eq_id (fun i j hij => h1 i j hij)
  funext j
  obtain ⟨a, ha⟩ := h2 j
  obtain ⟨b, hb⟩ := hx a
  have e1 : ty (t j) = j := congrFun hid j
  rw [ha, hb] at e1 ⊢
  rw [hσ] at e1
  rw [e1]

end ArtinGaloisProofs.SortingHomotopyCoboundary
