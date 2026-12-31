import Mathlib

namespace Grand.Sign
open Pointwise Finset
variable {A ι : Type*} [CommRing A] {S T T' : Set A} {c c' δ : ℝ} {w w' z d pt : A} {i j : ℕ}

theorem dvd_prod_sub {s : Finset ι} {a b : ι → A} (h : ∀ i, d ∣ a i - b i) : d ∣ ∏ i ∈ s, a i - ∏ i ∈ s, b i := by
  simp only [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, map_prod] at h ⊢
  simp only [h]

theorem prod_mem_pow {a : Fin j → A} (h : ∀ i, a i ∈ S) : ∏ i, a i ∈ S ^ j := Set.mem_pow_iff_prod.2 ⟨a, h, rfl⟩

theorem mul_mem_pow (a : w ∈ S ^ i) (b : w' ∈ S ^ j) : w * w' ∈ S ^ (i + j) := pow_add S i j ▸ Set.mul_mem_mul a b

theorem mul_mem_succ (a : w ∈ S ^ i) (b : w' ∈ S) : w * w' ∈ S ^ (i + 1) := pow_succ S i ▸ Set.mul_mem_mul a b

theorem kills_of_le (h : ∀ m ∈ S ^ i, z * m = 0) (l : i ≤ j) : ∀ m ∈ S ^ j, z * m = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le l
  rw [pow_add]
  rintro _ ⟨a, m, b, -, rfl⟩
  rw [← mul_assoc, h a m, zero_mul]

variable [Algebra ℝ A]

inductive Within (T : Set A) : ℝ → A → Prop
  | zero : Within T 0 0
  | of_mem {w : A} : w ∈ T → Within T 1 w
  | add {c c' : ℝ} {w w' : A} : Within T c w → Within T c' w' → Within T (c + c') (w + w')
  | smul {c : ℝ} {w : A} (r : ℝ) : Within T c w → Within T (|r| * c) (r • w)
  | mono {c c' : ℝ} {w : A} : Within T c w → c ≤ c' → Within T c' w

namespace Within

theorem nonneg (h : Within T c w) : 0 ≤ c := by
  induction h <;> first | positivity | linarith

theorem congr (h : Within T c w) (l : c ≤ c') (e : w = w') : Within T c' w' := e ▸ h.mono l

theorem neg (h : Within T c w) : Within T c (-w) := by simpa using h.smul (-1)

theorem sub (h : Within T c w) (h' : Within T c' w') : Within T (c + c') (w - w') := sub_eq_add_neg w w' ▸ h.add h'.neg

theorem sum {s : Finset ι} {c : ι → ℝ} {w : ι → A} (h : ∀ i, Within T (c i) (w i)) : Within T (∑ i ∈ s, c i) (∑ i ∈ s, w i) := by
  induction s using cons_induction with
  | empty => exact zero
  | cons i s _ ih => simpa only [sum_cons] using (h i).add ih

theorem bind (h : Within T c w) (p : 0 ≤ δ) (b : ∀ m ∈ T, Within T' δ (z * m)) : Within T' (c * δ) (z * w) := by
  induction h with
  | zero => simpa using zero
  | of_mem m => simpa using b _ m
  | add _ _ x y => simpa only [add_mul, mul_add] using x.add y
  | smul r _ x => simpa only [mul_assoc, mul_smul_comm] using x.smul r
  | mono _ l x => exact x.mono (by gcongr)

theorem subset (h : Within T c w) (s : T ⊆ T') : Within T' c w := by
  simpa using h.bind (z := 1) zero_le_one fun m x => of_mem (T := T') (by simpa using s x)

theorem mul (h : Within T c w) (h' : Within T' c' w') : Within (T * T') (c * c') (w * w') := by
  rw [mul_comm w]
  refine h.bind h'.nonneg fun m x => ?_
  simpa only [mul_one, mul_comm m] using h'.bind zero_le_one fun m' y => of_mem (Set.mul_mem_mul x y)

theorem prod {a : Fin j → A} (h : ∀ i, Within T c (a i)) : Within (T ^ j) (c ^ j) (∏ i, a i) := by
  induction j with
  | zero => simpa using of_mem (T := (1 : Set A)) rfl
  | succ j ih => simpa only [pow_succ, Fin.prod_univ_castSucc] using (ih fun _ => h _).mul (h _)

theorem mem_span (h : Within T c w) : w ∈ Submodule.span ℝ T := by
  induction h with
  | zero => exact zero_mem _
  | of_mem m => exact Submodule.subset_span m
  | add _ _ x y => exact add_mem x y
  | smul r _ x => exact Submodule.smul_mem _ r x
  | mono _ _ x => exact x

theorem exists_smul (h : Within {pt} c w) : ∃ r : ℝ, |r| ≤ c ∧ w = r • pt := by
  induction h with
  | zero => exact ⟨0, by simp⟩
  | of_mem m => exact ⟨1, by simpa using m⟩
  | add _ _ x y =>
    obtain ⟨⟨r, a, rfl⟩, s, b, rfl⟩ := And.intro x y
    exact ⟨r + s, (abs_add_le ..).trans (add_le_add a b), (add_smul ..).symm⟩
  | smul s _ x =>
    obtain ⟨r, a, rfl⟩ := x
    exact ⟨s * r, by rw [abs_mul]; gcongr, smul_smul ..⟩
  | mono _ l x => exact x.imp fun _ a => ⟨a.1.trans l, a.2⟩

theorem of_smul {r : ℝ} (h : |r| ≤ c) : Within {pt} c (r • pt) := ((of_mem (Set.mem_singleton pt)).smul r).mono (by simpa)

theorem telescope {a b : Fin (j + 1) → A} (x : ∀ i, Within T c (a i)) (y : ∀ i, Within T c (b i)) (e : ∀ i, a i - b i = d) :
    ∃ w, Within (T ^ j) ((j + 1) * c ^ j) w ∧ ∏ i, a i - ∏ i, b i = d * w := by
  induction j with
  | zero => exact ⟨1, by simpa using of_mem (T := (1 : Set A)) rfl, by simpa using e 0⟩
  | succ j ih =>
    obtain ⟨w, h, q⟩ := ih (fun i => x i.succ) (fun i => y i.succ) fun i => e i.succ
    refine ⟨w * a 0 + ∏ i : Fin (j + 1), b i.succ, ((pow_succ T j ▸ h.mul (x 0)).add (prod fun i => y i.succ)).mono (le_of_eq ?_), ?_⟩
    swap; · push_cast; ring
    · rw [Fin.prod_univ_succ a, Fin.prod_univ_succ b]
      linear_combination a 0 * q + (∏ i : Fin (j + 1), b i.succ) * e 0

end Within

theorem kills_span (h : ∀ m ∈ T, z * m = 0) (m : w ∈ Submodule.span ℝ T) : z * w = 0 :=
  Submodule.span_le (p := LinearMap.ker (LinearMap.mulLeft ℝ z)).2 h m

end Grand.Sign
