import Mathlib
open Function Matrix
namespace ArtinSoluble.C.Rec.Sczech
variable {F : Type} [CommRing F] {n : ℕ}

def dt (c : Fin (n + 1) → F) (s : Fin n → Fin (n + 1) → F) : F := (Matrix.of (Fin.cons c s)).det

variable {P a b c : Fin (n + 1) → F} {s t u : Fin n → Fin (n + 1) → F}

theorem borderedDet_eq_curryLeft (c) (s : Fin n → Fin (n + 1) → F) : dt c s = detRowAlternating.curryLeft c s := rfl

theorem sczechDet_smul (r : F) : dt (r • c) s = r * dt c s := by rw [borderedDet_eq_curryLeft, map_smul]; rfl

theorem sczechDet_eq_sum_single (c : Fin (n + 1) → F) : dt c s = ∑ k, c k * dt (Pi.single k 1) s := by
  simp [dt, det_succ_row_zero, Pi.single_apply, submatrix]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem sczechDet_perm (σ : Equiv.Perm (Fin n)) : dt c (s ∘ σ) = Equiv.Perm.sign σ • dt c s :=
  (detRowAlternating.curryLeft c).map_perm s σ

theorem sczechDet_smul_rows (r : Fin n → F) : dt c (fun i => r i • s i) = (∏ i, r i) * dt c s :=
  (detRowAlternating.curryLeft c).map_smul_univ r s

theorem map_borderedDet {F' : Type} [CommRing F'] (f : F →+* F') : f (dt c s) = dt (f ∘ c) (fun i => f ∘ s i) := by
  rw [dt, f.map_det]; congr 1; ext i k; induction i using Fin.cases <;> rfl

theorem sczechDet_vecMul (A : Matrix _ _ F) : dt (c ᵥ* A) (fun i => s i ᵥ* A) = dt c s * A.det := by
  rw [dt, dt, ← det_mul]; congr 1; ext i k; induction i using Fin.cases <;> rfl

theorem sczechDet_self (i) : dt (s i) s = 0 := det_zero_of_row_eq (Fin.succ_ne_zero i) rfl

theorem sczechDet_update_swap (i) : dt a (update s i b) = -dt b (update s i a) := by
  refine Eq.trans ?_ (detRowAlternating.map_swap (Fin.cons b (update s i a)) (Fin.succ_ne_zero i))
  refine congrArg detRowAlternating (funext fun k => ?_)
  change Fin.cons (α := fun _ => Fin (n + 1) → F) a (update s i b) k = _
  induction k using Fin.cases with
  | zero => simp [-Fin.cons_update]
  | succ k => by_cases h : k = i <;> simp [-Fin.cons_update, h, Equiv.swap_apply_def]

theorem cramer (P b c) (s : Fin n → Fin (n + 1) → F) :
    b ⬝ᵥ P * dt c s = c ⬝ᵥ P * dt b s + ∑ i, s i ⬝ᵥ P * dt c (update s i b) := by
  have h := congrArg (· ⬝ᵥ P) (mulVec_cramer (Matrix.of (Fin.cons c s : Fin (n + 1) → _))ᵀ b)
  simp only [mulVec_transpose, ← dotProduct_mulVec, det_transpose, smul_dotProduct, smul_eq_mul] at h
  rw [mul_comm, dt, ← h, dotProduct_comm, dotProduct, Fin.sum_univ_succ]
  simp only [cramer_transpose_apply, dt, Fin.cons_update]
  congr 3
  exact Fin.update_cons_zero (α := fun _ => Fin (n + 1) → F) c s b

theorem borderedDet_mem_subring (R : Subring F) (hc : ∀ k, c k ∈ R) (hs : ∀ i k, s i k ∈ R) : dt c s ∈ R := by
  have := map_borderedDet (c := fun k => (⟨c k, hc k⟩ : R)) (s := fun i k => ⟨s i k, hs i k⟩) R.subtype
  exact (congrArg (· ∈ R) this).mp (Subtype.prop _)

inductive Path (S : Fin n → (Fin (n + 1) → F) → Prop) (s : Fin n → Fin (n + 1) → F) : (Fin n → Fin (n + 1) → F) → F → Prop
  | refl : (∀ i, S i (s i)) → Path S s s 0
  | step {t x} (i b) : Path S s t x → S i b → Path S s (update t i b) (x + dt b t)

variable {S S' : Fin n → (Fin (n + 1) → F) → Prop} {x y : F}

theorem all_update (h : ∀ i, S i (t i)) {i} (hb : S i b) (l) : S l (update t i b l) := by
  by_cases e : l = i <;> simp [e, h, hb]

def mix (s t : Fin n → Fin (n + 1) → F) (m : ℕ) (i : Fin n) : Fin (n + 1) → F := if (i : ℕ) < m then t i else s i

theorem mix_zero : mix s t 0 = s := by funext i; simp [mix]
theorem mix_top : mix s t n = t := by funext i; simp [mix]
theorem mix_succ (i : Fin n) : mix s t (i + 1) = update (mix s t i) i (t i) := by
  funext l; simp only [mix, update_apply]; grind
theorem all_mix (hs : ∀ i, S i (s i)) (ht : ∀ i, S i (t i)) (m i) : S i (mix s t m i) := by
  unfold mix; split_ifs; exacts [ht i, hs i]

namespace Path
theorem left (h : Path S s t x) : ∀ i, S i (s i) := by induction h <;> assumption

theorem right (h : Path S s t x) : ∀ i, S i (t i) := by
  induction h with
  | refl h => exact h
  | step i b _ hb ih => exact all_update ih hb

theorem trans (h : Path S s t x) (h' : Path S t u y) : Path S s u (x + y) := by
  induction h' with
  | refl _ => simpa
  | step i b _ hb ih => rw [← add_assoc]; exact ih.step i b hb

theorem mem (h : Path S s t x) (R : Subring F) (hR : ∀ i b, S i b → ∀ k, b k ∈ R) : x ∈ R := by
  induction h with
  | refl _ => exact R.zero_mem
  | step i b h hb ih => exact add_mem ih (borderedDet_mem_subring R (hR _ _ hb) fun i => hR _ _ (h.right i))

theorem map (h : Path S s t x) (f : (Fin (n + 1) → F) → Fin (n + 1) → F) (σ : Equiv.Perm (Fin n)) (g : F →+ F)
    (hS : ∀ i b, S (σ i) b → S' i (f b)) (hd : ∀ b t, g (dt b t) = dt (f b) fun i => f (t (σ i))) :
    Path S' (fun i => f (s (σ i))) (fun i => f (t (σ i))) (g x) := by
  induction h with
  | refl h => rw [map_zero]; exact .refl fun i => hS _ _ (h _)
  | step i b _ hb ih =>
    obtain ⟨i, rfl⟩ := σ.surjective i
    rw [map_add, hd]
    convert ih.step i (f b) (hS _ _ hb) using 1
    funext l; by_cases e : l = i <;> simp [e]

theorem mono (h : Path S s t x) (hS : ∀ i b, S i b → S' i b) : Path S' s t x := h.map id 1 (.id _) hS fun _ _ => rfl
end Path

theorem exists_path (hs : ∀ i, S i (s i)) (ht : ∀ i, S i (t i)) : ∃ x, Path S s t x := by
  suffices ∀ m ≤ n, ∃ x, Path S s (mix s t m) x by simpa [mix_top] using this n le_rfl
  intro m hm
  induction m with
  | zero => rw [mix_zero]; exact ⟨_, .refl hs⟩
  | succ m ih =>
    obtain ⟨x, h⟩ := ih (by omega)
    rw [mix_succ ⟨m, hm⟩]; exact ⟨_, h.step _ _ (ht _)⟩

def Sec (R : Fin n → Subring F) (P : Fin (n + 1) → F) (i : Fin n) (b : Fin (n + 1) → F) : Prop :=
  b ⬝ᵥ P = 1 ∧ ∀ l ≠ i, ∀ k, b k ∈ R l

variable {N : Type} [AddCommGroup N] {R : Fin n → Subring F} {φ : F →+ N} (hφ : ∀ l, ∀ x ∈ R l, φ x = 0)

theorem sczechDet_update_mem (hs : ∀ i, ∀ l ≠ i, ∀ k, s i k ∈ R l) {l} (hc : ∀ k, c k ∈ R l) (hb : ∀ k, b k ∈ R l) :
    dt c (update s l b) ∈ R l :=
  borderedDet_mem_subring _ hc fun i k => by
    by_cases e : i = l
    · simp [e, hb]
    · simpa [e] using hs i l (Ne.symm e) k

include hφ

theorem one_step (hs : ∀ i, Sec R P i (s i)) {i} (hb : Sec R P i b) (hc : ∀ l ≠ i, ∀ k, c k ∈ R l) :
    φ (dt c s) = φ (c ⬝ᵥ P * dt b s) + φ (dt c (update s i b)) := by
  have := congrArg φ (cramer P b c s)
  simp only [hb.1, (hs _).1, one_mul, map_add, map_sum] at this
  rw [this, Fintype.sum_eq_single i fun l h => hφ l _ (sczechDet_update_mem (fun i => (hs i).2) (hc l h) (hb.2 l h))]

theorem square (hs : ∀ i, Sec R P i (s i)) {i l} (e : i ≠ l) (hb : Sec R P i b) (hc : Sec R P l c) :
    φ (dt c s) + φ (dt b (update s l c)) = φ (dt b s) + φ (dt c (update s i b)) := by
  have := congrArg φ (cramer P b c s)
  simp only [hb.1, (hs _).1, one_mul, map_add, map_sum] at this
  rw [this, Fintype.sum_eq_add i l e fun m h => hφ m _ (sczechDet_update_mem (fun i => (hs i).2) (hc.2 m h.2) (hb.2 m h.1)),
    sczechDet_update_swap l, map_neg, hc.1, one_mul]
  abel

theorem Path.sub (h : Path (Sec R P) s t x) (hc : ∀ l k, c k ∈ R l) : φ (dt c s) - φ (dt c t) = φ (c ⬝ᵥ P * x) := by
  induction h with
  | refl _ => simp
  | step i b h hb ih => rw [mul_add, map_add, ← ih, one_step hφ h.right hb fun l _ => hc l]; abel

theorem Path.sub_weight {κ : F} (h : Path (fun i b => b ⬝ᵥ P = κ ∧ ∀ l ≠ i, ∀ k, b k ∈ R l) s t x) (hκ : ∀ l, κ ∈ R l)
    (hc : ∀ l k, c k ∈ R l) : φ (κ * dt c s) - φ (κ * dt c t) = φ (c ⬝ᵥ P * x) := by
  induction h with
  | refl _ => simp
  | @step t x i b h hb ih =>
    have := congrArg φ (cramer P b c t)
    simp only [hb.1, (h.right _).1, map_add, map_sum] at this
    rw [mul_add, map_add, ← ih, this, Fintype.sum_eq_single i fun l e =>
      hφ l _ (mul_mem (hκ l) (sczechDet_update_mem (fun i => (h.right i).2) (hc l) (hb.2 l e)))]
    abel

theorem first_row (hs : ∀ i, ∀ l ≠ i, ∀ k, s i k ∈ R l) (hκ : ∀ l, s l ⬝ᵥ P ∈ R l) (hb : ∀ l k, b k ∈ R l)
    (hc : ∀ l k, c k ∈ R l) : φ (b ⬝ᵥ P * dt c s) = φ (c ⬝ᵥ P * dt b s) := by
  rw [cramer, map_add, map_sum, Fintype.sum_eq_zero _ fun l => hφ l _ (mul_mem (hκ l) (sczechDet_update_mem hs (hc l) (hb l))), add_zero]

theorem Path.eq_sum (h : Path (Sec R P) s t x) : φ x = ∑ l : Fin n, φ (dt (t l) (mix s t l)) := by
  induction h with
  | refl _ =>
    have (m : ℕ) : mix s s m = s := by funext i; simp [mix]
    simp [this, sczechDet_self]
  | @step t x i b h hb ih =>
    let E (m : ℕ) : N := if (i : ℕ) < m then φ (dt b (mix s t m)) else 0
    have hm := all_mix h.left h.right
    have key (l : Fin n) : φ (dt (update t i b l) (mix s (update t i b) l)) = φ (dt (t l) (mix s t l)) + (E (l + 1) - E l) := by
      have e1 (h : l ≤ i) : mix s (update t i b) l = mix s t l := by funext k; simp only [mix, update_apply]; grind
      rcases lt_trichotomy l i with H | rfl | H
      · simp only [E]; rw [e1 H.le, update_of_ne H.ne, if_neg (by omega), if_neg (by omega)]; simp
      · rw [e1 le_rfl, update_self, one_step hφ (hm l) (h.right l) hb.2, hb.1]
        simp [E, mix_succ]
      · have e2 : mix s (update t i b) l = update (mix s t l) i b := by funext k; simp only [mix, update_apply]; grind
        simp only [E]
        rw [e2, update_of_ne H.ne', if_pos (by omega), if_pos (by omega), mix_succ, ← add_sub_assoc,
          square hφ (hm l) H.ne hb (h.right l)]
        abel
    simp only [key, Finset.sum_add_distrib, map_add, ih]
    rw [Fin.sum_univ_eq_sum_range fun l => E (l + 1) - E l, Finset.sum_range_sub]
    simp [E, mix_top]

theorem Path.unique (h : Path (Sec R P) s t x) (h' : Path (Sec R P) s t y) : φ x = φ y := by
  rw [h.eq_sum hφ, h'.eq_sum hφ]

end ArtinSoluble.C.Rec.Sczech
