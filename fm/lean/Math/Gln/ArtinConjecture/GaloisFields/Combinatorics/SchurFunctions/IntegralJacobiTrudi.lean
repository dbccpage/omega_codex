import Gln.Functoriality.SmallRank.LFunctions.Asai.LittlewoodIdentity
set_option autoImplicit false
open Matrix Finset
noncomputable section
namespace ArtinGaloisProofs.LittlewoodSchurIdentity

abbrev cz : ℤ →+* ℂ := Int.castRingHom ℂ

def alternantPolynomial {N : ℕ} (e : Fin N → ℕ) : MvPolynomial (Fin N) ℤ :=
  (Matrix.of fun i j => MvPolynomial.X j ^ e i).det

def IntegralJacobiTrudi {N : ℕ} (l : Fin N → ℕ) : MvPolynomial (Fin N) ℤ :=
  (Matrix.of fun i j : Fin N => if 0 ≤ (l i : ℤ) - ((i : ℕ) : ℤ) + ((j : ℕ) : ℤ) then
    MvPolynomial.hsymm (Fin N) ℤ (((l i : ℤ) - ((i : ℕ) : ℤ) + ((j : ℕ) : ℤ)).toNat) else 0).det

theorem ev_map {N : ℕ} (y : Fin N → ℂ) (p : MvPolynomial (Fin N) ℤ) :
    MvPolynomial.aeval y p = MvPolynomial.eval y (MvPolynomial.map cz p) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval_map]
  congr 1

theorem ev_alternantPolynomial {N : ℕ} (y : Fin N → ℂ) (e : Fin N → ℕ) :
    MvPolynomial.eval y (MvPolynomial.map cz (alternantPolynomial e)) = WhittakerFunctionals.alt (fun i => (e i : ℤ)) y := by
  rw [alternantPolynomial, RingHom.map_det, RingHom.map_det, WhittakerFunctionals.alt]
  congr 1; ext i j
  simp [RingHom.mapMatrix_apply]

theorem eval_map_integralJacobiTrudi {N : ℕ} (y : Fin N → ℂ) (l : Fin N → ℕ) :
    MvPolynomial.eval y (MvPolynomial.map cz (IntegralJacobiTrudi l)) = RankinSelbergTheory.JT (fun i => (l i : ℤ)) y := by
  rw [IntegralJacobiTrudi, RingHom.map_det, RingHom.map_det, RankinSelbergTheory.JT]
  congr 1; ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, SymplecticTransfer.hc]
  split_ifs <;> simp [MvPolynomial.map_hsymm]

theorem staircase_natCast {N : ℕ} : (fun i : Fin N => (((N - 1 - i.val : ℕ)) : ℤ)) = fun i : Fin N => (N : ℤ) - 1 - ((i : ℕ) : ℤ) := by
  funext i; have := i.2; omega

theorem vandermonde_alternant_ne_zero {N : ℕ} : WhittakerFunctionals.alt (fun i : Fin N => (((N - 1 - i.val : ℕ)) : ℤ)) (fun i => (i : ℂ) + 1) ≠ 0 := by
  rw [staircase_natCast]
  refine (WhittakerFunctionals.schur_alt (fun a b h => ?_) fun i => ?_).1
  · have : ((a : ℕ) : ℂ) = ((b : ℕ) : ℂ) := by simpa using h
    exact Fin.ext (by exact_mod_cast this)
  · exact Nat.cast_add_one_ne_zero (i : ℕ)

theorem alternantPolynomial_ne {N : ℕ} : alternantPolynomial (fun i : Fin N => N - 1 - i.val) ≠ 0 := fun h => vandermonde_alternant_ne_zero (by
  rw [← ev_alternantPolynomial, h, map_zero, map_zero])

theorem key {N : ℕ} (l : Fin N → ℕ) (hl : Antitone l) :
    alternantPolynomial (fun i => l i + (N - 1 - i.val)) = IntegralJacobiTrudi l * alternantPolynomial (fun i : Fin N => N - 1 - i.val) := by
  apply MvPolynomial.map_injective cz Int.cast_injective
  rw [map_mul]
  refine sub_eq_zero.1 ?_
  have hM : MvPolynomial.map cz (alternantPolynomial (fun i : Fin N => N - 1 - i.val)) * ∏ i, MvPolynomial.X i ≠ 0 := by
    intro h
    have := congrArg (MvPolynomial.eval (fun i : Fin N => (i : ℂ) + 1)) h
    rw [map_mul, map_prod, ev_alternantPolynomial, map_zero] at this
    rcases mul_eq_zero.1 this with h1 | h1
    · exact vandermonde_alternant_ne_zero h1
    · rw [prod_eq_zero_iff] at h1
      obtain ⟨i, -, hi⟩ := h1
      simp only [MvPolynomial.eval_X] at hi
      exact (Nat.cast_add_one_ne_zero (i : ℕ)) hi
  refine (mul_eq_zero.1 (MvPolynomial.funext fun y => ?_)).resolve_right hM
  rw [map_mul, map_zero, map_mul, map_prod, ev_alternantPolynomial]
  simp only [MvPolynomial.eval_X]
  by_cases h0 : ∀ i, y i ≠ 0
  · by_cases hi : Function.Injective y
    · rw [map_sub, map_mul, ev_alternantPolynomial, ev_alternantPolynomial, eval_map_integralJacobiTrudi]
      have la : Antitone fun i => (l i : ℤ) := fun a b h => by have := hl h; simp only; omega
      have e1 := (WhittakerFunctionals.schur_alt hi h0).2 _ la
      rw [RankinSelbergTheory.schur_eq_jacobiTrudi la (fun i => by positivity) h0] at e1
      rw [staircase_natCast]
      have e2 : (fun i : Fin N => (((l i + (N - 1 - i.val) : ℕ)) : ℤ)) = fun i : Fin N => (l i : ℤ) + ((N : ℤ) - 1 - ((i : ℕ) : ℤ)) := by
        funext i; have := i.2; omega
      rw [e2, ← e1, sub_self, zero_mul]
    · obtain ⟨a, b, e, ab⟩ := Function.not_injective_iff.1 hi
      rw [WhittakerFunctionals.alt, det_zero_of_column_eq ab (fun i => by simp [e])]
      simp
  · push Not at h0
    obtain ⟨i, hi⟩ := h0
    rw [prod_eq_zero (mem_univ i) hi, mul_zero, mul_zero]

theorem pairs {n : ℕ} (f : Fin n → Fin n → ℂ) :
    ∏ p : {p : Fin n × Fin n // p.1 < p.2}, f p.1.1 p.1.2 = ∏ i, ∏ j ∈ Ioi i, f i j := by
  rw [← Finset.prod_subtype (univ.filter fun p : Fin n × Fin n => p.1 < p.2) (by simp) (fun p => f p.1 p.2),
    prod_filter, Fintype.prod_prod_type]
  exact prod_congr rfl fun i _ => (CMBaseChange.prod_Ioi (f i) i).symm

end ArtinGaloisProofs.LittlewoodSchurIdentity
