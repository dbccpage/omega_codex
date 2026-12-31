import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.InductionDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.NyssenRouquierDualNumbers
open ArtinAllFields.EF.RankInduction₂

section
variable {M R : Type} [Monoid M] [CommRing R] (T : M → R)

theorem fs_zero (g : Fin 0 → M) : frobSum T 0 g = 1 := by
  simp [frobSum]

theorem fs_cons (m : ℕ) (a : M) (w : Fin m → M) : frobSum T (m + 1) (Fin.cons a w) =
    T a * frobSum T m w - ∑ i, frobSum T m (Function.update w i (a * w i)) := by
  simp only [frobSum, Fin.cons_zero, Fin.tail_cons, Fin.cons_succ]

theorem fs_succ (m : ℕ) (g : Fin (m + 1) → M) : frobSum T (m + 1) g =
    T (g 0) * frobSum T m (Fin.tail g) - ∑ i, frobSum T m (Function.update (Fin.tail g) i (g 0 * Fin.tail g i)) := by
  conv_lhs => rw [← Fin.cons_self_tail g]
  rw [fs_cons]

theorem sum_split' {J : Type} [Fintype J] [DecidableEq J] (f : J → R) (j : J) :
    ∑ l, f l = f j + ∑ l, (if l = j then 0 else f l) := by
  have h : ∀ l, f l = (if l = j then f j else 0) + (if l = j then 0 else f l) := by
    intro l
    by_cases h : l = j
    · subst h; simp
    · simp [h]
  calc ∑ l, f l = ∑ l, ((if l = j then f j else 0) + (if l = j then 0 else f l)) :=
        Finset.sum_congr rfl fun l _ => h l
    _ = _ := by rw [Finset.sum_add_distrib]; simp

theorem fs_swap01_cons (hT : ∀ a b, T (a * b) = T (b * a)) (m : ℕ) (a b : M) (w : Fin m → M) :
    frobSum T (m + 2) (Fin.cons a (Fin.cons b w)) = frobSum T (m + 2) (Fin.cons b (Fin.cons a w)) := by
  classical
  have key : ∀ a b : M, frobSum T (m + 2) (Fin.cons a (Fin.cons b w)) =
      T a * T b * frobSum T m w - T a * ∑ j, frobSum T m (Function.update w j (b * w j))
      - T b * ∑ j, frobSum T m (Function.update w j (a * w j))
      - T (a * b) * frobSum T m w
      + (∑ j, frobSum T m (Function.update w j (a * b * w j)) + ∑ j, frobSum T m (Function.update w j (b * a * w j)))
      + ∑ j, ∑ l, (if l = j then 0 else
          frobSum T m (Function.update (Function.update w j (a * w j)) l (b * w l))) := by
    intro a b
    have h3 : ∀ j, frobSum T (m + 1) (Fin.cons b (Function.update w j (a * w j))) =
        T b * frobSum T m (Function.update w j (a * w j)) -
          (frobSum T m (Function.update w j (b * a * w j)) + ∑ l, (if l = j then 0 else
            frobSum T m (Function.update (Function.update w j (a * w j)) l (b * w l)))) := by
      intro j
      rw [fs_cons, sum_split' _ j]
      congr 2
      · simp [mul_assoc]
      · refine Finset.sum_congr rfl fun l _ => ?_
        by_cases h : l = j
        · simp [h]
        · simp [h]
    rw [fs_cons, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.update_cons_zero, ← Fin.cons_update]
    rw [fs_cons T m b w, fs_cons T m (a * b) w]
    simp only [h3, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp only [← Finset.mul_sum]
    ring
  have hd : (∑ j, ∑ l, (if l = j then (0 : R) else
        frobSum T m (Function.update (Function.update w j (a * w j)) l (b * w l)))) =
      ∑ j, ∑ l, (if l = j then 0 else
        frobSum T m (Function.update (Function.update w j (b * w j)) l (a * w l))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    by_cases h : l = j
    · subst h; simp
    · rw [if_neg (Ne.symm h), if_neg h, Function.update_comm (Ne.symm h)]
  rw [key a b, key b a, hT a b, hd]
  ring

theorem fs_swap01 (hT : ∀ a b, T (a * b) = T (b * a)) (m : ℕ) (g : Fin (m + 2) → M) :
    frobSum T (m + 2) (g ∘ Equiv.swap 0 (Fin.succ 0)) = frobSum T (m + 2) g := by
  have e1 : g = Fin.cons (g 0) (Fin.cons (g (Fin.succ 0)) (Fin.tail (Fin.tail g))) := by
    ext x
    refine Fin.cases ?_ (fun y => Fin.cases ?_ (fun z => ?_) y) x <;> simp [Fin.tail]
  have e2 : g ∘ Equiv.swap 0 (Fin.succ 0) = Fin.cons (g (Fin.succ 0)) (Fin.cons (g 0) (Fin.tail (Fin.tail g))) := by
    ext x
    refine Fin.cases ?_ (fun y => Fin.cases ?_ (fun z => ?_) y) x
    · simp
    · simp
    · simp only [Function.comp_apply, Fin.cons_succ, Fin.tail]
      rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (by
        intro h; exact Fin.succ_ne_zero z (Fin.succ_injective _ h))]
  rw [e2]
  conv_rhs => rw [e1]
  exact fs_swap01_cons T hT m (g (Fin.succ 0)) (g 0) _

theorem fs_cons_comp (m : ℕ)
    (hS : ∀ (g : Fin m → M) (σ : Equiv.Perm (Fin m)), frobSum T m (g ∘ σ) = frobSum T m g)
    (a : M) (t : Fin m → M) (σ : Equiv.Perm (Fin m)) :
    frobSum T (m + 1) (Fin.cons a (t ∘ σ)) = frobSum T (m + 1) (Fin.cons a t) := by
  classical
  rw [fs_cons, fs_cons, hS]
  congr 1
  rw [← Equiv.sum_comp σ (fun i => frobSum T m (Function.update t i (a * t i)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hS (Function.update t (σ i) (a * t (σ i))) σ, Function.update_comp_equiv, Equiv.symm_apply_apply]
  rfl

theorem fs_perm (hT : ∀ a b, T (a * b) = T (b * a)) : ∀ (m : ℕ) (g : Fin m → M) (σ : Equiv.Perm (Fin m)),
    frobSum T m (g ∘ σ) = frobSum T m g := by
  intro m
  induction m with
  | zero => intro g σ; congr 1; funext i; exact i.elim0
  | succ m ih =>
    have tailP : ∀ (g : Fin (m + 1) → M) (σ : Equiv.Perm (Fin m)),
        frobSum T (m + 1) (Fin.cons (g 0) (Fin.tail g ∘ σ)) = frobSum T (m + 1) g := by
      intro g σ; rw [fs_cons_comp T m ih, Fin.cons_self_tail]
    have swS : ∀ (g : Fin (m + 1) → M) (i j : Fin m),
        frobSum T (m + 1) (g ∘ Equiv.swap i.succ j.succ) = frobSum T (m + 1) g := by
      intro g i j
      rw [← tailP g (Equiv.swap i j)]
      congr 1
      funext x
      refine Fin.cases ?_ (fun x => ?_) x
      · simp only [Function.comp_apply, Fin.cons_zero]
        rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i).symm (Fin.succ_ne_zero j).symm]
      · simp only [Function.comp_apply, Fin.cons_succ, Fin.tail]
        rw [(Fin.succ_injective m).swap_apply]
    have zS : ∀ (g : Fin (m + 1) → M) (j : Fin m),
        frobSum T (m + 1) (g ∘ Equiv.swap 0 j.succ) = frobSum T (m + 1) g := by
      intro g j
      cases m with
      | zero => exact j.elim0
      | succ m =>
        refine Fin.cases ?_ (fun j' => ?_) j
        · exact fs_swap01 T hT m g
        · have hs : Equiv.swap (0 : Fin (m + 2)) j'.succ.succ =
              Equiv.swap (Fin.succ 0 : Fin (m + 2)) j'.succ.succ * Equiv.swap 0 (Fin.succ 0) *
                Equiv.swap (Fin.succ 0) j'.succ.succ := by
            rw [Equiv.swap_mul_swap_mul_swap (Fin.succ_ne_zero 0).symm (Fin.succ_ne_zero _).symm, Equiv.swap_comm]
          rw [hs, Equiv.Perm.coe_mul, Equiv.Perm.coe_mul, ← Function.comp_assoc, ← Function.comp_assoc]
          rw [swS, fs_swap01 T hT m, swS]
    have allS : ∀ (g : Fin (m + 1) → M) (x y : Fin (m + 1)),
        frobSum T (m + 1) (g ∘ Equiv.swap x y) = frobSum T (m + 1) g := by
      intro g x y
      refine Fin.cases (Fin.cases ?_ (fun j => ?_) y) (fun i => Fin.cases ?_ (fun j => ?_) y) x
      · rw [Equiv.swap_self, Equiv.coe_refl, Function.comp_id]
      · exact zS g j
      · rw [Equiv.swap_comm]; exact zS g i
      · exact swS g i j
    intro g σ
    induction σ using Equiv.Perm.swap_induction_on generalizing g with
    | one => rfl
    | swap_mul f x y _ hf =>
      rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, hf, allS]

theorem fs_update (hT : ∀ a b, T (a * b) = T (b * a)) (m : ℕ) (v : Fin (m + 1) → M) (i : Fin (m + 1)) (z : M) :
    frobSum T (m + 1) (Function.update v i z) = frobSum T (m + 1) (Fin.cons z (Fin.removeNth i v)) := by
  have h := Fin.cons_removeNth_eq_comp_cycleRange_symm (Function.update v i z) i
  rw [Function.update_self, Fin.removeNth_update] at h
  rw [h, fs_perm T hT]

end

end ArtinAllFieldsProofs.NyssenRouquierDualNumbers
