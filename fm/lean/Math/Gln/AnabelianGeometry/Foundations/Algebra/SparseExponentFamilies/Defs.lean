import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.SparseExponentFamilies.PowersModulo

namespace PadicSections
namespace G
namespace SparseExponentFamily

open LevelCasts

def Cpt (mu : (n : ℕ) → ZMod n) : Prop :=
  ∀ a b, 1 ≤ b → a ∣ b → (ZMod.cast (mu b) : ZMod a) = mu a

def SparseExponentFamilies (q : ℕ) (ι : Type) : AddSubgroup (ι → (n : ℕ) → ZMod (q ^ n - 1)) where
  carrier := {f | ∃ (M : ℕ) (cc : Fin M → ι → ℤ) (mu : Fin M → (n : ℕ) → ZMod n),
    (∀ m, Cpt (mu m)) ∧ ∀ n, 1 ≤ n → ∀ w, f w n =
      ∑ m, (cc m w : ZMod (q ^ n - 1)) * (q : ZMod (q ^ n - 1)) ^ (mu m n).val}
  zero_mem' := ⟨0, fun _ => 0, fun _ => 0, fun m => m.elim0, fun n _ w => by simp⟩
  add_mem' := by
    rintro f g ⟨M1, c1, m1, h1, e1⟩ ⟨M2, c2, m2, h2, e2⟩
    refine ⟨M1 + M2, Fin.append c1 c2, Fin.append m1 m2, ?_, ?_⟩
    · intro m
      refine Fin.addCases (fun i => ?_) (fun i => ?_) m
      · simpa using h1 i
      · simpa using h2 i
    · intro n hn w
      simp only [Pi.add_apply, e1 n hn w, e2 n hn w, Fin.sum_univ_add, Fin.append_left,
        Fin.append_right]
  neg_mem' := by
    rintro f ⟨M, c, mu, h, e⟩
    refine ⟨M, fun m w => -c m w, mu, h, fun n hn w => ?_⟩
    simp only [Pi.neg_apply, e n hn w, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]

variable {q : ℕ} {ι : Type}

theorem mem_iff (f : ι → (n : ℕ) → ZMod (q ^ n - 1)) : f ∈ SparseExponentFamilies q ι ↔
    ∃ (M : ℕ) (cc : Fin M → ι → ℤ) (mu : Fin M → (n : ℕ) → ZMod n),
    (∀ m, Cpt (mu m)) ∧ ∀ n, 1 ≤ n → ∀ w, f w n =
      ∑ m, (cc m w : ZMod (q ^ n - 1)) * (q : ZMod (q ^ n - 1)) ^ (mu m n).val := Iff.rfl

theorem congr_mem {f g : ι → (n : ℕ) → ZMod (q ^ n - 1)} (h : ∀ n, 1 ≤ n → ∀ w, f w n = g w n)
    (hf : f ∈ SparseExponentFamilies q ι) : g ∈ SparseExponentFamilies q ι := by
  obtain ⟨M, c, mu, hm, e⟩ := hf
  exact ⟨M, c, mu, hm, fun n hn w => by rw [← h n hn w, e n hn w]⟩

theorem cpt_add {x y : (n : ℕ) → ZMod n} (hx : Cpt x) (hy : Cpt y) : Cpt (fun n => x n + y n) := by
  intro a b hb hab
  rw [ZMod.cast_add hab, hx a b hb hab, hy a b hb hab]

theorem cpt_natCast (d : ℕ) : Cpt (fun n => (d : ZMod n)) := by
  intro a b _ hab
  exact ZMod.cast_natCast hab d

theorem cpt_neg_natCast (d : ℕ) : Cpt (fun n => -(d : ZMod n)) := by
  intro a b _ hab
  exact cast_neg_natCast hab d

theorem shift_mem (hq : 1 ≤ q) {x : (n : ℕ) → ZMod n} (hx : Cpt x)
    {f : ι → (n : ℕ) → ZMod (q ^ n - 1)} (hf : f ∈ SparseExponentFamilies q ι) :
    (fun w n => PowModPowSubOne q n (x n) * f w n) ∈ SparseExponentFamilies q ι := by
  obtain ⟨M, c, mu, hm, e⟩ := hf
  refine ⟨M, c, fun m n => mu m n + x n, fun m => cpt_add (hm m) hx, fun n hn w => ?_⟩
  simp only [e n hn w, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  have := QP_add_eq_mul hq hn (mu m n) (x n)
  unfold PowModPowSubOne at this
  rw [this]; unfold PowModPowSubOne; ring

theorem pow_mul_mem_Sp (hq : 1 ≤ q) (d : ℕ)
    {f : ι → (n : ℕ) → ZMod (q ^ n - 1)} (hf : f ∈ SparseExponentFamilies q ι) :
    (fun w n => (q : ZMod (q ^ n - 1)) ^ d * f w n) ∈ SparseExponentFamilies q ι := by
  have := shift_mem hq (cpt_natCast d) hf
  refine congr_mem (fun n _ w => ?_) this
  simp only [QP_natCast_eq_pow hq]

theorem mul_int_mem (k : ℤ) {f : ι → (n : ℕ) → ZMod (q ^ n - 1)} (hf : f ∈ SparseExponentFamilies q ι) :
    (fun w n => (k : ZMod (q ^ n - 1)) * f w n) ∈ SparseExponentFamilies q ι := by
  have := AddSubgroup.zsmul_mem _ hf k
  refine congr_mem (fun n _ w => ?_) this
  simp [zsmul_eq_mul]

theorem single_mem {r : ℕ} (i0 : Fin r) {g : Fin 3 → (n : ℕ) → ZMod (q ^ n - 1)}
    (hg : g ∈ SparseExponentFamilies q (Fin 3)) :
    (fun (x : Fin r × Fin 3) n => if x.1 = i0 then g x.2 n else 0) ∈ SparseExponentFamilies q (Fin r × Fin 3) := by
  obtain ⟨M, c, mu, hm, e⟩ := hg
  refine ⟨M, fun m x => if x.1 = i0 then c m x.2 else 0, mu, hm, fun n hn x => ?_⟩
  by_cases h : x.1 = i0
  · simp only [h, if_true, e n hn x.2]
  · simp [h]

end SparseExponentFamily
end G
end PadicSections
