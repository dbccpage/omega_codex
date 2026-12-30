import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.TruncatedSeries.MagnusTruncation

namespace AbsoluteGrothendieck.UniformWeights.TruncatedSeries
open AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra
noncomputable section

def truncatedWordSeries (p : ℕ) [Fact p.Prime] (R n : ℕ) : Type := W0 R n → ℂ_[p]

variable {p : ℕ} [Fact p.Prime] {R n : ℕ}

instance instAddCommGroupTruncatedSeries : AddCommGroup (truncatedWordSeries p R n) := inferInstanceAs (AddCommGroup (W0 R n → ℂ_[p]))
instance instModuleTruncatedWordSeries : Module ℂ_[p] (truncatedWordSeries p R n) := inferInstanceAs (Module ℂ_[p] (W0 R n → ℂ_[p]))

instance instRingTruncatedWordSeries : Ring (truncatedWordSeries p R n) :=
  { instAddCommGroupTruncatedSeries with
    mul := fun x y => (truncMul (K := ℂ_[p]) x y : W0 R n → ℂ_[p])
    one := (truncOne : W0 R n → ℂ_[p])
    mul_assoc := fun x y z => truncMul_assoc (K := ℂ_[p]) x y z
    one_mul := fun x => truncOne_truncMul (K := ℂ_[p]) x
    mul_one := fun x => truncMul_truncOne (K := ℂ_[p]) x
    left_distrib := fun x y z => truncMul_add (K := ℂ_[p]) x y z
    right_distrib := fun x y z => add_truncMul (K := ℂ_[p]) x y z
    zero_mul := fun x => zero_truncMul (K := ℂ_[p]) x
    mul_zero := fun x => truncMul_zero (K := ℂ_[p]) x }

instance instAlgebraTruncatedWordSeries : Algebra ℂ_[p] (truncatedWordSeries p R n) :=
  Algebra.ofModule (fun a x y => smul_truncMul (K := ℂ_[p]) a x y) (fun a x y => truncMul_smul (K := ℂ_[p]) a x y)

def wordCoeff₂ (x : truncatedWordSeries p R n) (w : W0 R n) : ℂ_[p] := (x : W0 R n → ℂ_[p]) w

theorem wordCoeff_mul₂ (x y : truncatedWordSeries p R n) (w : W0 R n) : wordCoeff₂ (x * y) w =
    ∑ i ∈ Finset.range (w.1.length + 1),
      wordCoeff₂ x ⟨w.1.take i, (List.length_take_le' i w.1).trans w.2⟩ *
        wordCoeff₂ y ⟨w.1.drop i, by have := w.2; simp; omega⟩ := truncMul_apply (K := ℂ_[p]) x y w
theorem wordCoeff_add₂ (x y : truncatedWordSeries p R n) (w : W0 R n) : wordCoeff₂ (x + y) w = wordCoeff₂ x w + wordCoeff₂ y w := rfl
theorem wordCoeff_sub₂ (x y : truncatedWordSeries p R n) (w : W0 R n) : wordCoeff₂ (x - y) w = wordCoeff₂ x w - wordCoeff₂ y w := rfl
theorem wordCoeff_neg₂ (x : truncatedWordSeries p R n) (w : W0 R n) : wordCoeff₂ (-x) w = -wordCoeff₂ x w := rfl
theorem wordCoeff_smul₂ (a : ℂ_[p]) (x : truncatedWordSeries p R n) (w : W0 R n) : wordCoeff₂ (a • x) w = a * wordCoeff₂ x w := rfl
theorem wordCoeff_zero₂ (w : W0 R n) : wordCoeff₂ (0 : truncatedWordSeries p R n) w = 0 := rfl
theorem wordCoeff_one (w : W0 R n) : wordCoeff₂ (1 : truncatedWordSeries p R n) w = if w.1 = [] then 1 else 0 := rfl
theorem wordCoeff_sum {ι : Type} (s : Finset ι) (f : ι → truncatedWordSeries p R n) (w : W0 R n) :
    wordCoeff₂ (∑ i ∈ s, f i) w = ∑ i ∈ s, wordCoeff₂ (f i) w := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, wordCoeff_add₂, ih]
theorem truncatedWordSeries_ext {x y : truncatedWordSeries p R n} (h : ∀ w, wordCoeff₂ x w = wordCoeff₂ y w) : x = y := funext h
theorem c_mul_nil (x y : truncatedWordSeries p R n) : wordCoeff₂ (x * y) emptyWord = wordCoeff₂ x emptyWord * wordCoeff₂ y emptyWord :=
  truncMul_emptyWord (K := ℂ_[p]) x y

def wordLengthFiltration (p : ℕ) [Fact p.Prime] (R n k : ℕ) : Submodule ℂ_[p] (truncatedWordSeries p R n) where
  carrier := {x | ∀ w : W0 R n, w.1.length < k → wordCoeff₂ x w = 0}
  add_mem' := by intro a b ha hb w hw; rw [wordCoeff_add₂, ha w hw, hb w hw, add_zero]
  zero_mem' := by intro w _; rfl
  smul_mem' := by intro c x hx w hw; rw [wordCoeff_smul₂, hx w hw, mul_zero]

theorem mem_wordLengthFiltration {k : ℕ} {x : truncatedWordSeries p R n} : x ∈ wordLengthFiltration p R n k ↔ ∀ w : W0 R n, w.1.length < k → wordCoeff₂ x w = 0 :=
  Iff.rfl
theorem mem_wordLengthFiltration_zero (x : truncatedWordSeries p R n) : x ∈ wordLengthFiltration p R n 0 := fun _ h => absurd h (Nat.not_lt_zero _)
theorem wordLengthFiltration_antitone {j k : ℕ} (h : j ≤ k) : wordLengthFiltration p R n k ≤ wordLengthFiltration p R n j := fun _ hx w hw => hx w (by omega)
theorem eq_zero_of_mem_wordLengthFiltration_succ {x : truncatedWordSeries p R n} (h : x ∈ wordLengthFiltration p R n (n + 1)) : x = 0 :=
  truncatedWordSeries_ext fun w => h w (by have := w.2; omega)
theorem mem_wordLengthFiltration_one {x : truncatedWordSeries p R n} : x ∈ wordLengthFiltration p R n 1 ↔ wordCoeff₂ x emptyWord = 0 := by
  constructor
  · intro h; exact h emptyWord (by simp)
  · intro h w hw
    have : w = emptyWord := Subtype.ext (List.eq_nil_of_length_eq_zero (by omega))
    rw [this, h]

theorem mul_mem_wordLengthFiltration {a b : ℕ} {x y : truncatedWordSeries p R n} (hx : x ∈ wordLengthFiltration p R n a) (hy : y ∈ wordLengthFiltration p R n b) :
    x * y ∈ wordLengthFiltration p R n (a + b) := by
  intro w hw
  rw [wordCoeff_mul₂]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : min i w.1.length < a
  · rw [hx _ (by simp only [List.length_take]; omega), zero_mul]
  · rw [hy _ (by simp only [List.length_drop]; omega), mul_zero]
theorem J_lmul {k : ℕ} (z : truncatedWordSeries p R n) {x : truncatedWordSeries p R n} (hx : x ∈ wordLengthFiltration p R n k) : z * x ∈ wordLengthFiltration p R n k := by
  simpa using mul_mem_wordLengthFiltration (mem_wordLengthFiltration_zero z) hx
theorem J_rmul {k : ℕ} (z : truncatedWordSeries p R n) {x : truncatedWordSeries p R n} (hx : x ∈ wordLengthFiltration p R n k) : x * z ∈ wordLengthFiltration p R n k := by
  simpa using mul_mem_wordLengthFiltration hx (mem_wordLengthFiltration_zero z)

def wordHomogeneousPart (k : ℕ) (x : truncatedWordSeries p R n) : truncatedWordSeries p R n := fun w => if w.1.length = k then wordCoeff₂ x w else 0
def isWordHomogeneous (k : ℕ) (x : truncatedWordSeries p R n) : Prop := ∀ w : W0 R n, w.1.length ≠ k → wordCoeff₂ x w = 0

theorem c_hc (k : ℕ) (x : truncatedWordSeries p R n) (w : W0 R n) :
    wordCoeff₂ (wordHomogeneousPart k x) w = if w.1.length = k then wordCoeff₂ x w else 0 := rfl
theorem H_hc (k : ℕ) (x : truncatedWordSeries p R n) : isWordHomogeneous k (wordHomogeneousPart k x) := fun w hw => by rw [c_hc, if_neg hw]
theorem H_J {k : ℕ} {x : truncatedWordSeries p R n} (h : isWordHomogeneous k x) : x ∈ wordLengthFiltration p R n k := fun w hw => h w (by omega)
theorem hc_H {k : ℕ} {x : truncatedWordSeries p R n} (h : isWordHomogeneous k x) : wordHomogeneousPart k x = x :=
  truncatedWordSeries_ext fun w => by rw [c_hc]; split_ifs with h1; rfl; exact (h w h1).symm
theorem sub_hc {k : ℕ} {x : truncatedWordSeries p R n} (h : x ∈ wordLengthFiltration p R n k) : x - wordHomogeneousPart k x ∈ wordLengthFiltration p R n (k + 1) := by
  intro w hw
  rw [wordCoeff_sub₂, c_hc]
  split_ifs with h1
  · exact sub_self _
  · rw [h w (by omega), sub_zero]
theorem mem_wordLengthFiltration_succ {k : ℕ} {x : truncatedWordSeries p R n} (h : x ∈ wordLengthFiltration p R n k) (h0 : wordHomogeneousPart k x = 0) :
    x ∈ wordLengthFiltration p R n (k + 1) := by
  have := sub_hc h; rwa [h0, sub_zero] at this
theorem wordHomogeneousPart_eq_zero_of_mem_succ {k : ℕ} {x : truncatedWordSeries p R n} (h : x ∈ wordLengthFiltration p R n (k + 1)) : wordHomogeneousPart k x = 0 :=
  truncatedWordSeries_ext fun w => by rw [c_hc]; split_ifs with h1; exact h w (by omega); rfl
theorem wordHomogeneousPart_sub (k : ℕ) (x y : truncatedWordSeries p R n) : wordHomogeneousPart k (x - y) = wordHomogeneousPart k x - wordHomogeneousPart k y :=
  truncatedWordSeries_ext fun w => by simp only [c_hc, wordCoeff_sub₂]; split_ifs <;> simp
theorem wordHomogeneousPart_smul (k : ℕ) (a : ℂ_[p]) (x : truncatedWordSeries p R n) : wordHomogeneousPart k (a • x) = a • wordHomogeneousPart k x :=
  truncatedWordSeries_ext fun w => by simp only [c_hc, wordCoeff_smul₂]; split_ifs <;> simp

end
end AbsoluteGrothendieck.UniformWeights.TruncatedSeries
