import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.FrobeniusPowers.FiniteFieldAutomorphism

noncomputable section

namespace PadicSections
namespace G
namespace FiniteSubfieldExponents

variable {C : Type} [Field C] {p : ℕ}

def IsFrobeniusPowerOnFiniteSubfield (p d : ℕ) (σ : C →+* C) (M a : ℕ) : Prop :=
  ∀ c : C, c ^ (p ^ (d * M)) = c → σ c = c ^ (p ^ (d * a))

open Classical in
def ChosenEndomorphismExponent (p d : ℕ) (σ : C →+* C) (N : ℕ) : ℕ :=
  if h : ∃ a, IsFrobeniusPowerOnFiniteSubfield p d σ N a then Classical.choose h else 0

theorem pw_Jf_of_exists {d : ℕ} {σ : C →+* C} {N : ℕ} (h : ∃ a, IsFrobeniusPowerOnFiniteSubfield p d σ N a) : IsFrobeniusPowerOnFiniteSubfield p d σ N (ChosenEndomorphismExponent p d σ N) := by
  unfold ChosenEndomorphismExponent
  rw [dif_pos h]
  exact Classical.choose_spec h

theorem uniq [Fact p.Prime] [CharP C p] [IsAlgClosed C] {d M a b : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M)
    (h : ∀ c : C, c ^ (p ^ (d * M)) = c → c ^ (p ^ (d * a)) = c ^ (p ^ (d * b))) : a % M = b % M := by
  have h1 := mod_eq_of_frobenius_pow_eq_on_fixed (C := C) (p := p) (s := d * M) (a := d * a) (b := d * b)
    (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))) h
  rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at h1
  exact Nat.eq_of_mul_eq_mul_left (by omega) h1

theorem endomorphism_exponent_mod_unique [Fact p.Prime] [CharP C p] [IsAlgClosed C] {σ : C →+* C} {d M a b : ℕ} (hd : 1 ≤ d)
    (hM : 1 ≤ M) (ha : IsFrobeniusPowerOnFiniteSubfield p d σ M a) (hb : IsFrobeniusPowerOnFiniteSubfield p d σ M b) : a % M = b % M :=
  uniq hd hM (fun c hc => (ha c hc).symm.trans (hb c hc))

theorem ex [Fact p.Prime] [CharP C p] [IsAlgClosed C] (σ : C →+* C) {d M : ℕ} (hd : 1 ≤ d)
    (hM : 1 ≤ M) (hfix : ∀ c : C, c ^ (p ^ d) = c → σ c = c) : ∃ a, IsFrobeniusPowerOnFiniteSubfield p d σ M a := by
  obtain ⟨j, hj⟩ := exists_eq_frobenius_pow_on_fixed σ hd hM hfix
  refine ⟨j, fun c hc => ?_⟩
  rw [pow_mul]
  exact hj c (by rwa [← pow_mul])

theorem pow_pow_mul_eq_self_of_dvd {d N M : ℕ} {c : C} (hc : c ^ (p ^ (d * N)) = c) (hNM : N ∣ M) :
    c ^ (p ^ (d * M)) = c := by
  obtain ⟨q, rfl⟩ := hNM
  rw [← mul_assoc]
  exact pow_frobenius_mul_eq_self hc q

theorem compat [Fact p.Prime] [CharP C p] [IsAlgClosed C] {σ : C →+* C} {d N M a b : ℕ}
    (hd : 1 ≤ d) (hN : 1 ≤ N) (hNM : N ∣ M) (ha : IsFrobeniusPowerOnFiniteSubfield p d σ M a) (hb : IsFrobeniusPowerOnFiniteSubfield p d σ N b) :
    a % N = b % N :=
  uniq hd hN (fun c hc => (ha c (pow_pow_mul_eq_self_of_dvd hc hNM)).symm.trans (hb c hc))

theorem comp {σ τ : C →+* C} {d M a b : ℕ} (ha : IsFrobeniusPowerOnFiniteSubfield p d σ M a) (hb : IsFrobeniusPowerOnFiniteSubfield p d τ M b) :
    IsFrobeniusPowerOnFiniteSubfield p d (σ.comp τ) M (a + b) := by
  intro c hc
  have h1 : (τ c) ^ (p ^ (d * M)) = τ c := by rw [← map_pow, hc]
  rw [RingHom.comp_apply, ha _ h1, hb c hc, ← pow_mul, ← pow_add]
  congr 2
  ring

theorem zero {σ : C →+* C} {d M : ℕ} (h : ∀ c : C, c ^ (p ^ (d * M)) = c → σ c = c) :
    IsFrobeniusPowerOnFiniteSubfield p d σ M 0 := by
  intro c hc
  rw [mul_zero, pow_zero, pow_one]
  exact h c hc

theorem one {σ : C →+* C} {d M : ℕ} (h : ∀ c : C, c ^ (p ^ (d * M)) = c → σ c = c ^ (p ^ d)) :
    IsFrobeniusPowerOnFiniteSubfield p d σ M 1 := by
  intro c hc
  rw [mul_one]
  exact h c hc

end FiniteSubfieldExponents
end G
end PadicSections
