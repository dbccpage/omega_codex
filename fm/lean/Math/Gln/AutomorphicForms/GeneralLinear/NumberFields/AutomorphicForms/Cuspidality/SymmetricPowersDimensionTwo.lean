import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Cuspidality.CharacterLemmas
open Filter Matrix Polynomial
open LanglandsGroupTheory.Statement (symmetric exterior)
open LanglandsGroupTheory.Forms (tensorPower IsFunctor)
open SteinbergRankThree.Full.Input (Mean mean_const mean_mul)
open Automorphic (IsChar)
open GeneralLinearForms.Link.ST (Scalar)
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.Cuspidal
open GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Twisted
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] {n : ℕ} {φ ψ χ ξ : Γ → ℂ}
open UnitaryCharacterTheory
namespace Two

theorem sum_sym (k : ℕ) (x : Fin 2 → ℂ) : (symmetric k (Finset.univ.val.map x)).sum = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, x 0 ^ p.1 * x 1 ^ p.2 := by
  rw [LanglandsGroupTheory.Forms.symmetric_map]
  symm
  refine Finset.sum_bij (fun p h => ⟨Multiset.replicate p.1 0 + Multiset.replicate p.2 1, by simpa using h⟩) (fun _ _ => Finset.mem_univ _) (fun p _ q _ e => ?_) (fun s _ => ?_) fun p _ => by simp
  · have e := congrArg Subtype.val e
    have a := congrArg (Multiset.count 0) e
    have b := congrArg (Multiset.count 1) e
    simp [Multiset.count_replicate] at a b
    exact Prod.ext a b
  · have e : Multiset.replicate (s.1.count 0) 0 + Multiset.replicate (s.1.count 1) 1 = s.1 := Multiset.ext.2 fun i => by fin_cases i <;> simp [Multiset.count_replicate]
    exact ⟨(s.1.count 0, s.1.count 1), by simpa [s.2] using congrArg Multiset.card e, Subtype.ext e⟩

def hs (k : ℕ) (a b : ℂ) : ℂ := ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, a ^ p.1 * b ^ p.2
theorem hs_succ (k : ℕ) (a b : ℂ) : hs (k + 1) a b = b ^ (k + 1) + a * hs k a b := by
  simp [hs, Finset.Nat.sum_antidiagonal_succ, Finset.mul_sum, pow_succ', mul_assoc]
theorem hs_rec (k : ℕ) (a b : ℂ) : (a + b) * hs (k + 1) a b = hs (k + 2) a b + a * b * hs k a b := by
  rw [hs_succ (k + 1), hs_succ k]; ring

structure Tower (φ ω : Γ → ℂ) (S : ℕ → Γ → ℂ) : Prop where
  line : IsChar 1 ω
  dim : ∀ j, IsChar (j + 1) (S j)
  zero : S 0 = 1
  one : S 1 = φ
  dual : star φ = φ * star ω
  step : ∀ j, φ * S (j + 1) = S (j + 2) + ω * S j

theorem tower (ρ : Param Γ 2) : Tower (trc ρ) (fun g => (ρ g).val.det) fun k => pw true k ρ := by
  have E : ∀ g, ∃ a b : ℂ, conj a = a⁻¹ ∧ conj b = b⁻¹ ∧ a ≠ 0 ∧ b ≠ 0 ∧ (ρ g).val.det = a * b ∧ trc ρ g = a + b ∧ ∀ k, pw true k ρ g = hs k a b := fun g => by
    obtain ⟨l, c, z, d, r⟩ := exists_eig ρ g
    have r := r 1
    simp only [pow_one] at r
    exact ⟨l 0, l 1, c 0, c 1, z 0, z 1, by simp [d], by simp [traceCharacter_eq_sum_roots, r], fun k => by simp only [pw, via, r, ite_true]; exact sum_sym k l⟩
  have z : pw true 0 ρ = 1 := funext fun g => by obtain ⟨a, b, -, -, -, -, -, -, p⟩ := E g; simp [p, hs]
  have o : pw true 1 ρ = trc ρ := funext fun g => by obtain ⟨a, b, -, -, -, -, -, t, p⟩ := E g; rw [p, t, hs_succ]; simp [hs, add_comm]
  have s : ∀ j, trc ρ * pw true (j + 1) ρ = pw true (j + 2) ρ + (fun g => (ρ g).val.det) * pw true j ρ := fun j => funext fun g => by
    obtain ⟨a, b, -, -, -, -, d, t, p⟩ := E g
    simp only [Pi.mul_apply, Pi.add_apply, d, t, p, hs_rec]
  refine ⟨isChar_det ρ, fun j => (effective_powerCharacter _ _ ρ).isChar ?_, z, o, funext fun g => ?_, s⟩
  · induction j using Nat.twoStepInduction with
    | zero => simp [z]
    | one => rw [o]; exact (isChar_traceCharacter ρ).map_one
    | more j a b =>
      have := congrFun (s j) 1
      simp only [Pi.mul_apply, Pi.add_apply, a, b, (isChar_traceCharacter ρ).map_one, map_one, OneMemClass.coe_one, det_one] at this
      push_cast at this ⊢
      linear_combination -this
  · obtain ⟨a, b, ca, cb, za, zb, d, t, -⟩ := E g
    simp only [Pi.star_apply, Pi.mul_apply, d, t, RCLike.star_def, map_add, map_mul, ca, cb]
    field_simp
    ring

variable {ω B : Γ → ℂ} {S : ℕ → Γ → ℂ} {j b : ℕ} (T : Tower φ ω S)
include T
theorem Tower.ch : IsChar 2 φ := T.one ▸ T.dim 1
theorem Tower.low (j : ℕ) : IsChar (j + 1) (ω * S j) := mul_comm ω _ ▸ isChar_twist (T.dim j) T.line

theorem Tower.up (t : Twists (S (j + 1))) (i : Irred (S (j + 2))) : False := by
  obtain ⟨ξ, x, ne, e⟩ := t
  have k : Eff (S (j + 2) + ω * S j - S (j + 2) * ξ) :=
    (Eff.mul ⟨_, T.low j⟩ ⟨_, x⟩).congr (by linear_combination φ * e - (ξ - 1) * T.step j)
  rcases (i.twist x).le_add i.1 ⟨_, T.low j⟩ k with h | h
  · have e' := (i.twist x).eq_of_le i h
    obtain ⟨g, hg⟩ := Function.ne_iff.1 ne
    have v : ∀ {f : Γ → ℂ}, f * ξ = f → f g = 0 := fun {f} h => by
      by_contra z; exact hg (mul_left_cancel₀ z ((congrFun h g).trans (mul_one _).symm))
    have d : ∀ j, S (j + 1) g = 0 → S j g ≠ 0 := fun j => by
      induction j with
      | zero => simp [T.zero]
      | succ j ih =>
        intro a b
        have := congrFun (T.step j) g
        simp only [Pi.mul_apply, Pi.add_apply, a, b, mul_zero, zero_add] at this
        exact ih b ((mul_eq_zero.1 this.symm).resolve_left (line_ne_zero T.line g))
    exact d _ (v e') (v e)
  · have := dim_le (isChar_twist (T.dim _) x) (T.low j) h
    omega

theorem Tower.near (i : Irred (S (j + 1))) (hB : Irred B) (d : IsChar b B) (h : Eff (S (j + 2) - B)) : ∃ c C, IsChar c C ∧ star φ * B = S (j + 1) + C ∧ c + (j + 2) = 2 * b ∧
    (c = 0 ∨ ∃ c₀ C₀, IsChar c₀ C₀ ∧ Irred C₀ ∧ Eff (C - C₀) ∧ Eff (φ * C₀ - B) ∧ c₀ ≤ c ∧ b ≤ 2 * c₀) := by
  have f : Eff φ := ⟨_, T.ch⟩
  have k := hB.flip i f ((h.add ⟨_, T.low j⟩).congr (by rw [T.step]; ring))
  obtain ⟨c, hc, e⟩ := dim_sub (T.dim _) (T.ch.star.mul d) k
  refine ⟨c, _, hc, by ring, e, or_iff_not_imp_left.2 fun z => ?_⟩
  obtain ⟨C₀, i₀, l⟩ := k.exists_le fun y => z (by have := hc.map_one; rw [y, Pi.zero_apply] at this; exact_mod_cast this.symm)
  obtain ⟨c₀, d₀⟩ := i₀.1
  have m := i₀.flip hB f.star ((l.add i.1).congr (by ring))
  rw [star_star] at m
  exact ⟨c₀, C₀, d₀, i₀, l, m, dim_le d₀ hc l, dim_le d (T.ch.mul d₀) m⟩

theorem Tower.not_low (i : Irred (S (j + 1))) (hB : Irred (ω * S j)) (h : Eff (S (j + 2) - ω * S j)) : False := by
  have f : Eff φ := ⟨_, T.ch⟩
  have k : 2 ≤ ip (ω * S j) (φ * S (j + 1)) := (le_innerProduct_iff_effective_sub hB (f.mul i.1) 2).2 (h.congr (by rw [T.step, two_nsmul]; ring))
  rw [innerProduct_comm₃ hB.1 (f.mul i.1), mul_comm φ, innerProduct_mul_left, le_innerProduct_iff_effective_sub i (f.star.mul hB.1), two_nsmul] at k
  have := dim_le ((T.dim _).add (T.dim _)) (T.ch.star.mul (T.low j)) k
  omega

theorem Tower.member (i : Irred (S (j + 1))) (r : ¬ Irred (S (j + 2))) : j = 4 ∨ j ≤ 2 ∧ ∃ B, Irred B ∧ IsChar (j + 1) B ∧ Eff (S (j + 2) - B) := by
  have P : ∀ {B b}, Irred B → IsChar b B → Eff (S (j + 2) - B) → j + 2 = 2 * b ∨ 2 * (j + 2) ≤ 3 * b := fun hB d h => by
    obtain ⟨c, C, -, -, e, z | ⟨c₀, -, -, -, -, -, p, q⟩⟩ := T.near i hB d h <;> omega
  have s := T.dim (j + 2)
  obtain ⟨B, iB, l⟩ := Eff.exists_le ⟨_, s⟩ fun z => by have := s.map_one; rw [z, Pi.zero_apply] at this; exact Nat.succ_ne_zero _ (Nat.cast_eq_zero.1 this.symm)
  obtain ⟨B', iB', l'⟩ := l.exists_le fun z => r (sub_eq_zero.1 z ▸ iB)
  obtain ⟨b, d⟩ := iB.1
  obtain ⟨b', d'⟩ := iB'.1
  have m' : Eff (S (j + 2) - B') := (l'.add iB.1).congr (by ring)
  obtain ⟨c, hc, e⟩ := dim_sub (d.add d') s (l'.congr (by ring))
  have p := P iB d l
  have p' := P iB' d' m'
  have q : c = 0 ∨ j + 2 ≤ 2 * c := or_iff_not_imp_left.2 fun z => by
    obtain ⟨A, iA, u⟩ := Eff.exists_le ⟨_, hc⟩ fun y => z (by have := hc.map_one; rw [y, Pi.zero_apply] at this; exact_mod_cast this.symm)
    obtain ⟨a, da⟩ := iA.1
    have := dim_le da hc u
    have := P iA da ((u.add (iB.1.add iB'.1)).congr (by ring))
    omega
  rcases (by omega : j = 4 ∨ j ≤ 2 ∧ (b = j + 1 ∨ b' = j + 1)) with h | ⟨h, rfl | rfl⟩
  exacts [.inl h, .inr ⟨h, B, iB, d, l⟩, .inr ⟨h, B', iB', d', m'⟩]

theorem Tower.twists (i : Irred (S (j + 1))) (hj : j ≤ 2) (hB : Irred B) (d : IsChar (j + 1) B) (h : Eff (S (j + 2) - B)) : Twists (S (j + 1)) := by
  have f : Eff φ := ⟨_, T.ch⟩
  have ne : B ≠ ω * S j := by rintro rfl; exact T.not_low i hB h
  have w := line_mul_star T.line
  have s0 := T.step 0
  have s1 := T.step 1
  have du := T.dual
  simp only [zero_add, Nat.reduceAdd, T.zero, T.one] at s0 s1
  obtain ⟨c, C, hc, e, k, o⟩ := T.near i hB d h
  obtain rfl : c = j := by omega
  rw [du] at e
  interval_cases c
  · obtain rfl := eq_zero_of_isChar hc
    simp only [zero_add, T.zero, T.one] at *
    exact ⟨B * star ω, line_mul d T.line.star, fun z => ne (by linear_combination ω * z - B * w), by linear_combination e⟩
  · obtain z | ⟨c₀, C₀, d₀, i₀, l, m, p, q⟩ := o
    · omega
    obtain rfl : c₀ = 1 := by omega
    obtain rfl := eq_of_le d₀ hc l
    obtain rfl := eq_of_le d (T.ch.mul d₀) m
    simp only [Nat.reduceAdd, T.one] at *
    exact ⟨C₀ * star ω, line_mul d₀ T.line.star, fun z => ne (by linear_combination φ * ω * z - φ * C₀ * w),
      by linear_combination e - C₀ * star ω * s0 - C₀ * w⟩
  · obtain z | ⟨c₀, C₀, d₀, i₀, l, m, p, q⟩ := o
    · omega
    obtain rfl : c₀ = 2 := by omega
    obtain rfl := eq_of_le d₀ hc l
    obtain ⟨x, hx, u⟩ := dim_sub d (T.ch.mul d₀) m
    obtain rfl : x = 1 := by omega
    obtain ⟨χ, rfl⟩ : ∃ χ, B = φ * C₀ - χ := ⟨φ * C₀ - B, by ring⟩
    rw [sub_sub_cancel] at hx
    obtain rfl := eq_of_le d₀ (T.ch.star.mul hx) ((irred_line hx).flip i₀ f hB.1)
    rw [du] at e ne
    simp only [Nat.reduceAdd] at *
    have v : φ * (φ * star ω * χ) - χ = χ * star ω * S 2 := by linear_combination χ * star ω * s0 + χ * w
    rw [v] at e ne
    exact ⟨χ * star ω * star ω, line_mul (line_mul hx T.line.star) T.line.star, fun z => ne (by linear_combination S 2 * ω * z - S 2 * χ * star ω * w),
      by linear_combination e - χ * star ω * star ω * s1 - φ * χ * star ω * w⟩
end Two

theorem s_two (_c : St_char) (_d : St_down) : St_two := fun Γ _ _ n ρ _ h k hk i => by
  subst h
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have T := Two.tower ρ
  refine ⟨T.up, fun r => ?_⟩
  obtain h | ⟨h, B, a, b, c⟩ := T.member i r
  · omega
  · exact .inr ⟨by omega, T.twists i h a b c⟩
end GeneralLinearForms.Cuspidal
