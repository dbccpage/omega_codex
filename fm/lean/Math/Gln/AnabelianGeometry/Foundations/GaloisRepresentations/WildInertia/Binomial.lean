import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.WildInertia.KrullIntersection

noncomputable section

namespace PadicSections
namespace G

attribute [local instance] PadicIntAlgebra

open Matrix

variable {l : ℕ} [Fact l.Prime] {E : Type} [Field E] [Algebra ℚ_[l] E]

def IsPadicIntegralMatrix (l : ℕ) [Fact l.Prime] {E : Type} [Field E] [Algebra ℚ_[l] E]
    (A : Matrix (Fin 2) (Fin 2) E) : Prop :=
  ∀ a b, IsIntegral ℤ_[l] (A a b)

theorem isIntegral_padicInt_natCast (n : ℕ) : IsIntegral ℤ_[l] (n : E) := by
  have := isIntegral_algebraMap (R := ℤ_[l]) (A := E) (x := (n : ℤ_[l]))
  rwa [map_natCast] at this

theorem isPadicIntegralMatrix_add {A B : Matrix (Fin 2) (Fin 2) E} (hA : IsPadicIntegralMatrix l A)
    (hB : IsPadicIntegralMatrix l B) : IsPadicIntegralMatrix l (A + B) := fun a b => (hA a b).add (hB a b)

theorem isPadicIntegralMatrix_mul {A B : Matrix (Fin 2) (Fin 2) E} (hA : IsPadicIntegralMatrix l A)
    (hB : IsPadicIntegralMatrix l B) : IsPadicIntegralMatrix l (A * B) := by
  intro a b
  rw [Matrix.mul_apply]
  exact IsIntegral.sum _ fun k _ => (hA a k).mul (hB k b)

theorem isPadicIntegralMatrix_one : IsPadicIntegralMatrix l (1 : Matrix (Fin 2) (Fin 2) E) := by
  intro a b
  rw [Matrix.one_apply]
  split_ifs
  · exact isIntegral_one
  · exact isIntegral_zero

theorem isPadicIntegralMatrix_natCast_smul (n : ℕ) {A : Matrix (Fin 2) (Fin 2) E} (hA : IsPadicIntegralMatrix l A) :
    IsPadicIntegralMatrix l ((n : E) • A) := fun a b => by
  rw [Matrix.smul_apply, smul_eq_mul]; exact (isIntegral_padicInt_natCast n).mul (hA a b)

theorem exists_integral_one_add_smul_pow_eq (X : Matrix (Fin 2) (Fin 2) E) (hX : IsPadicIntegralMatrix l X) (c : E)
    (hc : IsIntegral ℤ_[l] c) (N : ℕ) :
    ∃ R : Matrix (Fin 2) (Fin 2) E, IsPadicIntegralMatrix l R ∧
      (1 + c • X) ^ N = 1 + ((N : E) * c) • X + (c ^ 2) • R := by
  induction N with
  | zero => exact ⟨0, fun a b => by simpa using isIntegral_zero, by simp⟩
  | succ N ih =>
    obtain ⟨R, hR, hRe⟩ := ih
    refine ⟨(N : E) • (X * X) + R * (1 + c • X), ?_, ?_⟩
    · refine isPadicIntegralMatrix_add (isPadicIntegralMatrix_natCast_smul N (isPadicIntegralMatrix_mul hX hX)) (isPadicIntegralMatrix_mul hR ?_)
      refine isPadicIntegralMatrix_add isPadicIntegralMatrix_one fun a b => ?_
      rw [Matrix.smul_apply, smul_eq_mul]; exact hc.mul (hX a b)
    · rw [pow_succ, hRe]
      push_cast
      simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_add,
        smul_smul, add_smul]
      abel_nf
      module

theorem congr_zero_of_one_add_pow_congr_one (l : ℕ) [Fact l.Prime] (E : Type) [Field E] [Algebra ℚ_[l] E]
    (X : Matrix (Fin 2) (Fin 2) E) (hX : ∀ a b, IsPadicIntIntegral l (X a b)) (j : ℕ) (hj : 1 ≤ j) (N : ℕ)
    (hN : Nat.Coprime N l)
    (h : ∀ a b, IsPadicIntIntegral l ((((1 + (l : E) ^ j • X) ^ N - 1) a b) / (l : E) ^ (j + 1))) :
    ∀ a b, IsPadicIntIntegral l (X a b / (l : E)) := by
  have hX' : IsPadicIntegralMatrix l X := fun a b => (isPadicIntIntegral_iff_isIntegral l _).1 (hX a b)
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hl : (l : E) ≠ 0 := by
    have : (l : E) = algebraMap ℚ_[l] E (l : ℚ_[l]) := (map_natCast _ _).symm
    rw [this]
    exact (map_ne_zero _).2 (by exact_mod_cast (Fact.out : l.Prime).ne_zero)
  obtain ⟨R, hR, hRe⟩ := exists_integral_one_add_smul_pow_eq X hX' ((l : E) ^ (i + 1))
    ((isIntegral_padicInt_natCast l).pow _) N
  have hunit : IsUnit (N : ℤ_[l]) := by
    by_contra hnu
    have hm : (N : ℤ_[l]) ∈ IsLocalRing.maximalIdeal ℤ_[l] := hnu
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_natCast,
      ZMod.natCast_eq_zero_iff] at hm
    exact (Fact.out : l.Prime).one_lt.ne' (Nat.Coprime.eq_one_of_dvd hN.symm hm)
  obtain ⟨u, hu⟩ := hunit.exists_left_inv
  intro a b
  have hab := (isPadicIntIntegral_iff_isIntegral l _).1 (h a b)
  have hsub : (1 + ((N : E) * (l : E) ^ (i + 1)) • X + ((l : E) ^ (i + 1)) ^ 2 • R - 1 :
      Matrix (Fin 2) (Fin 2) E) = ((N : E) * (l : E) ^ (i + 1)) • X + ((l : E) ^ (i + 1)) ^ 2 • R := by
    abel
  rw [hRe, hsub, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul,
    smul_eq_mul] at hab
  have e : (((N : E) * (l : E) ^ (i + 1)) * X a b + ((l : E) ^ (i + 1)) ^ 2 * R a b) /
      (l : E) ^ (i + 1 + 1) = (N : E) * (X a b / l) + (l : E) ^ i * R a b := by
    field_simp
    ring
  rw [e] at hab
  have h2 : IsIntegral ℤ_[l] ((N : E) * (X a b / l)) := by
    have := hab.sub (((isIntegral_padicInt_natCast l).pow i).mul (hR a b))
    simpa using this
  have h3 := (isIntegral_algebraMap (R := ℤ_[l]) (A := E) (x := u)).mul h2
  rw [isPadicIntIntegral_iff_isIntegral]
  have e2 : algebraMap ℤ_[l] E u * ((N : E) * (X a b / l)) = X a b / l := by
    rw [← mul_assoc, ← map_natCast (algebraMap ℤ_[l] E) N, ← map_mul, hu, map_one, one_mul]
  rwa [e2] at h3

end G
end PadicSections
