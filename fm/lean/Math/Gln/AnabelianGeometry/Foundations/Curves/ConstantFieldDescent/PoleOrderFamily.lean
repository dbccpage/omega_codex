import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldDescent.LoweringPoleOrder

noncomputable section

open Classical

namespace PadicSections.G.PoleOrderFamily

open PadicSections.B PadicSections.G.DefinableFunctionsPart1 PadicSections.G.OnePlaceRiemannRochSpace PadicSections.G.ExactPoleOrder₂ PadicSections.G.LargePoleOrderExistence

variable {k Fk : Type} [Field k] [Field Fk] [Algebra k Fk] {v : HPlace k Fk} {π : Fk}

def PoleOrderFamily₂ (n : ℕ) (t : Fk) (b : ℕ → Fk) (j : ℕ) : Fk := t ^ (j / n) * b (j % n)

def odf (n : ℕ) (mi : ℕ → ℕ) (j : ℕ) : ℕ := n * (j / n) + mi (j % n)

variable {n : ℕ} {t : Fk} {mi : ℕ → ℕ} {b : ℕ → Fk}

theorem W_ex (hπ : IsUnif v π) (ht : HasExactPoleOrder v π t n) (hb : ∀ i, HasExactPoleOrder v π (b i) (mi i)) (j : ℕ) :
    HasExactPoleOrder v π (PoleOrderFamily₂ n t b j) (odf n mi j) := by
  have := ex_mul hπ (ex_pow hπ ht (j / n)) (hb (j % n))
  simpa [PoleOrderFamily₂, odf] using this

theorem odf_mod (hmod : ∀ i, mi i % n = i % n) (j : ℕ) : odf n mi j % n = j % n := by
  unfold odf
  rw [Nat.mul_add_mod, hmod, Nat.mod_mod]

theorem odf_injective (hn : 0 < n) (hmod : ∀ i, mi i % n = i % n) : Function.Injective (odf n mi) := by
  intro j j' h
  have h1 : j % n = j' % n := by rw [← odf_mod hmod j, ← odf_mod hmod j', h]
  have h2 : n * (j / n) = n * (j' / n) := by
    unfold odf at h
    rw [h1] at h
    omega
  have h3 : j / n = j' / n := Nat.eq_of_mul_eq_mul_left hn h2
  rw [← Nat.div_add_mod j n, ← Nat.div_add_mod j' n, h1, h3]

theorem hit (hn : 0 < n) (hmod : ∀ i, mi i % n = i % n)
    (hmin : ∀ i m, (∃ f, HasExactPoleOrder v π f m) → m % n = i % n → mi i ≤ m) {N : ℕ} {f : Fk}
    (hf : HasExactPoleOrder v π f N) : ∃ j, odf n mi j = N := by
  set i := N % n with hi
  have hle : mi i ≤ N := hmin i N ⟨f, hf⟩ (by rw [hi, Nat.mod_mod])
  have hm : mi i % n = N % n := by rw [hmod, hi, Nat.mod_mod]
  have hdvd : n ∣ N - mi i := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hm.symm)
  obtain ⟨q, hq⟩ := hdvd
  have hin : i < n := Nat.mod_lt _ hn
  refine ⟨i + n * q, ?_⟩
  unfold odf
  rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hin, zero_add, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hin]
  omega

theorem W_shift (hn : 0 < n) (s l : ℕ) : t ^ s * PoleOrderFamily₂ n t b l = PoleOrderFamily₂ n t b (l + n * s) := by
  unfold PoleOrderFamily₂
  rw [Nat.add_mul_div_left _ _ hn, Nat.add_mul_mod_self_left, pow_add, mul_assoc, mul_comm (t ^ s)]
  ring

theorem mi_zero_eq_zero (hmin : ∀ i m, (∃ f, HasExactPoleOrder v π f m) → m % n = i % n → mi i ≤ m) : mi 0 = 0 :=
  Nat.le_zero.1 (hmin 0 0 ⟨1, ex_one⟩ rfl)

theorem W_zero (hb0 : b 0 = 1) : PoleOrderFamily₂ n t b 0 = 1 := by simp [PoleOrderFamily₂, hb0]

end PadicSections.G.PoleOrderFamily
