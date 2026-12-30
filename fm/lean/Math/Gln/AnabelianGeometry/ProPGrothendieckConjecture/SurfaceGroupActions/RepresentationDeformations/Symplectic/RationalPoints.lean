import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Symplectic.Transvections

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.A
open Matrix MvPolynomial

section
variable (p : ℕ) [Fact p.Prime] {g : ℕ} (o : Fin g) (M : ℕ)

def nearBasisCoordinate (k : Fin g ⊕ Fin g) (t : ℤ) : ℚ_[p] :=
  (Pi.single (.inl o) 1 : Fin g ⊕ Fin g → ℚ_[p]) k + (p : ℚ_[p]) ^ M * (if k = .inr o then 1 + p * t else t)

def nearBasisPoint (n : Fin g ⊕ Fin g → ℤ) : Fin g ⊕ Fin g → ℚ_[p] := fun k => nearBasisCoordinate p o M k (n k)

variable {p o M}

theorem sz_rat (sp : HandleSymplecticLieAlgebra) (η : ℝ) (P : MvPolynomial ((Fin g ⊕ Fin g) ⊕ (Fin g ⊕ Fin g)) ℂ_[p])
    (hM : ‖(p : ℚ_[p])‖ ^ M ≤ η)
    (H : ∀ S ∈ symplecticGroup (Fin g) ℚ_[p], (∀ i k, ‖(S - 1) i k‖ ≤ η) → ∀ u : Fin g ⊕ Fin g → ℚ_[p], u (.inr o) = 0 →
      P.eval (algebraMap ℚ_[p] ℂ_[p] ∘ Sum.elim (S · (.inl o)) (S *ᵥ u)) = 0)
    (n : Fin g ⊕ Fin g → ℤ) (u : Fin g ⊕ Fin g → ℚ_[p]) (hu : mu (nearBasisPoint p o M n) u = 0) :
    P.eval (algebraMap ℚ_[p] ℂ_[p] ∘ Sum.elim (nearBasisPoint p o M n) u) = 0 := by
  set a : Fin g ⊕ Fin g → ℚ_[p] := Pi.single (.inl o) 1 with ha
  set w : Fin g ⊕ Fin g → ℚ_[p] := fun k => if k = .inr o then 1 + p * n k else n k with hw
  set v : Fin g ⊕ Fin g → ℚ_[p] := (p : ℚ_[p]) ^ M • w with hv
  have hx : nearBasisPoint p o M n = a + v := by funext k; simp [nearBasisPoint, nearBasisCoordinate, ha, hv, hw]
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpn : ∀ t : ℤ, ‖(p : ℚ_[p]) * t‖ < 1 := fun t => by
    rw [norm_mul]
    calc ‖(p : ℚ_[p])‖ * ‖(t : ℚ_[p])‖ ≤ ‖(p : ℚ_[p])‖ * 1 := by gcongr; exact Padic.norm_int_le_one t
      _ < 1 := by rw [mul_one]; exact Padic.norm_p_lt_one
  have h1t : ∀ t : ℤ, ‖(1 : ℚ_[p]) + p * t‖ = 1 := fun t => by
    rw [Padic.add_eq_max_of_ne (by rw [norm_one]; exact (hpn t).ne'), norm_one]
    exact max_eq_left (hpn t).le
  have hw1 : ‖w (.inr o)‖ = 1 := by simp only [hw, if_pos rfl]; exact h1t _
  have hwle : ∀ i, ‖w i‖ ≤ 1 := fun i => by
    simp only [hw]; split_ifs
    · exact (h1t _).le
    · exact Padic.norm_int_le_one _
  have hw0 : w (.inr o) ≠ 0 := by intro h; rw [h, norm_zero] at hw1; exact zero_ne_one hw1
  have hva : mu v a = -((p : ℚ_[p]) ^ M * w (.inr o)) := by
    rw [sz_mu_comm, ha, sz_mu_single_left]; simp [hv]
  have hvane : mu v a ≠ 0 := by
    rw [hva]; exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hp0) hw0)
  set c := (mu v a)⁻¹ with hcdef
  have hc : c * mu v a = 1 := inv_mul_cancel₀ hvane
  set S : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℚ_[p] := 1 + c • tv v with hSdef
  have hS : S ∈ symplecticGroup (Fin g) ℚ_[p] := ((sp ℚ_[p] g (fun _ => True)).1 v).2.2 c
  have hSv : ∀ y, S *ᵥ y = y + (c * mu v y) • v := sz_T_mulVec c v
  have hnear : ∀ i k, ‖(S - 1) i k‖ ≤ η := by
    intro i k
    have e1 : (S - 1) i k = -((p : ℚ_[p]) ^ M * (w i * (J (Fin g) ℚ_[p] *ᵥ w) k)) / w (.inr o) := by
      rw [hSdef, add_sub_cancel_left, Matrix.smul_apply, tv, vecMulVec_apply, smul_eq_mul, hcdef, hva, hv,
        mulVec_smul]
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp
    have h2 : ‖(J (Fin g) ℚ_[p] *ᵥ w) k‖ ≤ 1 := by
      rw [sz_J_mulVec]; cases k <;> simp [hwle]
    rw [e1, norm_div, norm_neg, hw1, div_one, norm_mul, norm_mul, norm_pow]
    refine le_trans ?_ hM
    calc ‖(p : ℚ_[p])‖ ^ M * (‖w i‖ * ‖(J (Fin g) ℚ_[p] *ᵥ w) k‖) ≤ ‖(p : ℚ_[p])‖ ^ M * (1 * 1) := by
          gcongr
          · exact hwle i
      _ = _ := by ring
  set u0 := u - (c * mu v u) • v with hyp497
  have hu0 : u0 (.inr o) = 0 := by
    rw [← sz_mu_single_left o u0, ← ha]
    have e2 : mu a u0 = mu (a + v) u := by
      rw [hyp497, sz_mu_sub_right, sz_mu_smul_right, sz_mu_add_left, sz_mu_comm a v]
      linear_combination (mu v u) * hc
    rw [e2, ← hx, hu]
  have hSu0 : S *ᵥ u0 = u := by
    rw [hSv]
    have e3 : mu v u0 = mu v u := by
      rw [hyp497, sz_mu_sub_right, sz_mu_smul_right, sz_mu_self]; ring
    rw [e3, hyp497, sub_add_cancel]
  have hcol : (fun i => S i (.inl o)) = nearBasisPoint p o M n := by
    have e4 : (fun i => S i (.inl o)) = S *ᵥ a := by rw [ha, mulVec_single_one]; rfl
    rw [e4, hSv, hc, one_smul, hx]
  have := H S hS hnear u0 hu0
  rw [hcol, hSu0] at this
  exact this
end
end ProPGrothendieck.SurfaceGroupOuterActions.A
