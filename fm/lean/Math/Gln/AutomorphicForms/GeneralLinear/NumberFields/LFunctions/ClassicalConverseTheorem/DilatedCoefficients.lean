import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ClassicalConverseTheorem.CharacterCombinations
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewforms.Basic

open NumberField Filter Complex CongruenceSubgroup
open UpperHalfPlane hiding I
open Maass.Automorphic.Series (ex)
open scoped MatrixGroups ComplexConjugate Real Classical ModularForm

noncomputable section
namespace GeneralLinearForms.ClassicalNewforms.Cusps
open Classes
variable {κ : ArchimedeanType} {f g : ℍ → ℂ} {c d : ℤ → ℂ}

lemma ex_zero : Expands κ 0 0 := ⟨rfl, ⟨0, by simp⟩, fun z => by simp⟩
lemma ex_add (h : Expands κ f c) (h' : Expands κ g d) : Expands κ (f + g) (c + d) := by
  obtain ⟨a, ⟨C, b⟩, e⟩ := h
  obtain ⟨a', ⟨C', b'⟩, e'⟩ := h'
  refine ⟨by simp [a, a'], ⟨C + C', fun n => (norm_add_le _ _).trans (add_le_add (b n) (b' n))⟩, fun z => ?_⟩
  simpa [add_mul, mul_add] using (e z).add (e' z)
lemma ex_smul (x : ℂ) (h : Expands κ f c) : Expands κ (x • f) (x • c) := by
  obtain ⟨a, ⟨C, b⟩, e⟩ := h
  refine ⟨by simp [a], ⟨‖x‖ * C, fun n => by simpa using mul_le_mul_of_nonneg_left (b n) (norm_nonneg x)⟩, fun z => ?_⟩
  convert (e z).mul_left x using 1
  · ext n; simp only [Pi.smul_apply, smul_eq_mul]; ring
  · simp only [Pi.smul_apply, smul_eq_mul]; ring
lemma ex_sum {ι : Type} (s : Finset ι) {F : ι → ℍ → ℂ} {C : ι → ℤ → ℂ} (h : ∀ i ∈ s, Expands κ (F i) (C i)) :
    Expands κ (∑ i ∈ s, F i) (∑ i ∈ s, C i) := by
  induction s using Finset.induction_on with
  | empty => exact ex_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ex_add (h a (by simp)) (ih fun i hi => h i (by simp [hi]))
lemma ex_uniq (h : Expands κ f c) (h' : Expands κ g c) : f = g := by
  ext z
  have : ((√z.im : ℝ) : ℂ) ^ κ.k ≠ 0 := zpow_ne_zero _ (by exact_mod_cast (Real.sqrt_pos.2 z.im_pos).ne')
  exact mul_left_cancel₀ this ((h.2.2 z).unique (h'.2.2 z))
lemma ex_congr (h : Expands κ f c) (e : ∀ n, d n = c n) : Expands κ f d := by rwa [funext e]
lemma ex_add' (x y : ℝ) : ex (x + y) = ex x * ex y := by simp [ex, mul_add, Complex.exp_add]
lemma ex_int (n : ℤ) : ex n = 1 := by
  rw [ex, ← exp_int_mul_two_pi_mul_I n]; congr 1; push_cast; ring

inductive Gen (S : Set (Datum κ)) : (ℤ → ℂ) → Prop
  | base {A : Datum κ} : A ∈ S → Gen S A.c
  | dil {c : ℤ → ℂ} {d : ℕ} : 0 < d → Gen S c → Gen S (dl d c)
  | add {c d : ℤ → ℂ} : Gen S c → Gen S d → Gen S (c + d)
  | smul {c : ℤ → ℂ} (x : ℂ) : Gen S c → Gen S (x • c)
variable {S : Set (Datum κ)}
lemma Gen.congr (h : Gen S c) (e : ∀ n, d n = c n) : Gen S d := by rwa [funext e]
lemma Gen.sum {ι : Type} (h0 : Gen S c) (s : Finset ι) {C : ι → ℤ → ℂ} (h : ∀ i, Gen S (C i)) : Gen S (∑ i ∈ s, C i) :=
  Finset.sum_induction _ _ (fun _ _ => .add) (by simpa using h0.smul 0) fun i _ => h i
def Mod (M : ℕ) (φ : ℤ → ℂ) : Prop := ∀ a b, (M : ℤ) ∣ a - b → φ a = φ b
lemma mul_dilate (φ : ℤ → ℂ) (d : ℕ) (c : ℤ → ℂ) (n : ℤ) : φ n * dl d c n = dl d (fun m => φ (d * m) * c m) n := by
  unfold dl; split_ifs with h
  · simp only [Int.mul_ediv_cancel' h]
  · simp
lemma Gen.mul {M : ℕ} (hb : ∀ A ∈ S, ∀ φ, Mod M φ → Gen S fun n => φ n * A.c n) (h : Gen S c) : ∀ φ, Mod M φ → Gen S fun n => φ n * c n := by
  induction h with
  | base h => exact hb _ h
  | @dil c d hd _ ih =>
    exact fun φ hφ => (Gen.dil hd (ih (fun m => φ (d * m)) fun a b h => hφ _ _ (by rw [← mul_sub]; exact h.mul_left _))).congr (mul_dilate φ d c)
  | add _ _ i j => exact fun φ hφ => ((i φ hφ).add (j φ hφ)).congr fun n => by simp [mul_add]
  | smul x _ i => exact fun φ hφ => ((i φ hφ).smul x).congr fun n => by simp only [Pi.smul_apply, smul_eq_mul]; ring
lemma gen_up {A : Datum κ} (hA : A ∈ S) {p : ℕ} (hp : p.Prime) : Gen S fun n => A.c (p * n) :=
  (((Gen.base hA).smul ((A.β p).sum / √(p : ℝ))).add ((Gen.dil hp.pos (.base hA)).smul (-(e2 (A.β p) / p)))).congr fun n => by
    simp only [c_rec A hp, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
lemma dilate_comp_mul (p : ℕ) (c : ℤ → ℂ) (n : ℤ) : dl p (fun n => c (p * n)) n = if (p : ℤ) ∣ n then c n else 0 := by
  unfold dl; split_ifs with h
  · simp only [Int.mul_ediv_cancel' h]
  · rfl
variable (hS : ∀ A ∈ S, ∀ (p j : ℕ) (ψ : DirichletCharacter ℂ (p ^ j)), p.Prime → ∃ A' ∈ S, A.Twist A' p ψ)
include hS
lemma Gen.pow {p : ℕ} (hp : p.Prime) (j : ℕ) : ∀ c, Gen S c → ∀ φ, Mod (p ^ j) φ → Gen S fun n => φ n * c n := by
  induction j with
  | zero => exact fun c h φ hφ => (h.smul (φ 0)).congr fun n => by rw [hφ n 0 (by simp)]; rfl
  | succ j ih =>
    refine fun c h => h.mul fun A hA φ hφ => ?_
    have : NeZero (p ^ (j + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    obtain ⟨t, ht⟩ := exists_chars fun y : ZMod (p ^ (j + 1)) => φ y.val
    choose A' h1 h2 using fun ψ => hS A hA p (j + 1) ψ hp
    have a := Gen.dil hp.pos (ih _ (gen_up hA hp) (fun m => φ (p * m)) fun a b h => hφ _ _ (by
      rw [← mul_sub, pow_succ']; push_cast at h ⊢; exact mul_dvd_mul_left _ h))
    have b := h.sum Finset.univ fun ψ => ((Gen.base (h1 ψ)).add ((Gen.dil hp.pos (gen_up (h1 ψ) hp)).smul (-1))).smul (t ψ)
    refine (a.add b).congr fun n => ?_
    simp only [Pi.add_apply, ← mul_dilate, dilate_comp_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hn : (p : ℤ) ∣ n
    · simp [hn]
    · have u : IsUnit (n : ZMod (p ^ (j + 1))) := by
        rw [ZMod.coe_int_isUnit_iff_isCoprime]; push_cast
        exact ((Nat.prime_iff_prime_int.1 hp).irreducible.coprime_iff_not_dvd.2 hn).pow_left
      rw [hφ n (n : ZMod (p ^ (j + 1))).val (by rw [ZMod.val_intCast]; exact Int.dvd_self_sub_emod), ht _ u]
      simp [hn, c_twist A (h2 _) hn, Finset.sum_mul, mul_assoc]
lemma gen_ex (M : ℕ) : M ≠ 0 → ∀ (a : ℤ) c, Gen S c → Gen S fun n => ex (n * (a / M)) * c n := by
  have pw : ∀ p j : ℕ, p.Prime → ∀ (a : ℤ) c, Gen S c → Gen S fun n => ex (n * (a / (p ^ j : ℕ))) * c n := fun p j hp a c h =>
    Gen.pow hS hp j c h _ fun x y ⟨u, hu⟩ => by
      have : ((p ^ j : ℕ) : ℝ) ≠ 0 := by exact_mod_cast pow_ne_zero _ hp.ne_zero
      rw [eq_add_of_sub_eq hu, ← one_mul (Maass.Automorphic.Series.ex (y * _)), ← ex_int (u * a), ← ex_add']
      congr 1
      generalize p ^ j = M at *
      push_cast; field_simp
  induction M using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => exact fun _ => pw 2 0 Nat.prime_two
  | prime_pow p n hp _ => exact fun _ => pw p n hp
  | coprime x y hx hy h i j =>
    intro _ a c hc
    obtain ⟨u, v, e⟩ := Nat.isCoprime_iff_coprime.2 h
    refine (i (by omega) (a * v) _ (j (by omega) (a * u) c hc)).congr fun n => ?_
    have e' : (u : ℝ) * x + v * y = 1 := by exact_mod_cast e
    have : (x : ℝ) ≠ 0 := by positivity
    have : (y : ℝ) ≠ 0 := by positivity
    rw [← mul_assoc, ← ex_add']
    congr 2
    push_cast; field_simp; linear_combination (-n * a) * e'

end GeneralLinearForms.ClassicalNewforms.Cusps
