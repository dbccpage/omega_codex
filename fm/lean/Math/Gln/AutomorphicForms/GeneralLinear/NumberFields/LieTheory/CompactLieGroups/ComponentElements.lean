import Gln.AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.SimpleRootOrbit

open Matrix Function Complex Module Topology
open GaussianFoundations.Lie (IsLie Exp Ad diff dmap)
open ModelCorollaries.Statement (Rep)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Unique.TwistP
open McMullenTheorem₂ ActP OrbitP GaussianFoundations.Lie
variable {d r l : ℕ}

theorem cobound (σ : Equiv.Perm (Fin l)) (θ : Fin l → ℝ) (t : ∀ i, θ (σ i) = θ i) (h : ∀ (k : ℕ) i, (σ ^ k) i = i → exp ((k * θ i : ℝ) * I) = 1) :
    ∃ φ : Fin l → ℝ, ∀ i, exp ((θ i + φ (σ i) - φ i : ℝ) * I) = 1 := by
  have t' : ∀ (k : ℕ) i, θ ((σ ^ k) i) = θ i := fun k i => by
    induction k with
    | zero => rfl
    | succ k e => rw [pow_succ', Equiv.Perm.mul_apply, t, e]
  have h' : ∀ x (a b : ℕ), (σ ^ a) x = (σ ^ b) x → exp ((a * θ x : ℝ) * I) = exp ((b * θ x : ℝ) * I) := fun x a b e => by
    wlog q : a ≤ b generalizing a b
    · exact (this b a e.symm (le_of_not_ge q)).symm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le q
    rw [pow_add, Equiv.Perm.mul_apply] at e
    rw [Nat.cast_add, add_mul, ofReal_add, add_mul, Complex.exp_add, h k x ((σ ^ a).injective e).symm, mul_one]
  let x i : Fin l := (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) i).out
  have x1 : ∀ i, x (σ i) = x i := fun i => congrArg Quotient.out (Quotient.sound (Equiv.Perm.sameCycle_apply_left.2 (.refl _ _)))
  have x2 : ∀ i, ∃ n : ℕ, (σ ^ n) (x i) = i := fun i => Equiv.Perm.SameCycle.exists_nat_pow_eq (Quotient.mk_out (s := Equiv.Perm.SameCycle.setoid σ) i)
  choose n e using x2
  refine ⟨fun i => -(n i * θ (x i)), fun i => ?_⟩
  have := h' (x i) (n i + 1) (n (σ i)) (by rw [pow_succ', Equiv.Perm.mul_apply, e, ← x1, e])
  rw [← div_eq_one_iff_eq (exp_ne_zero _), ← Complex.exp_sub] at this
  have q := t' (n i) (x i)
  rw [e] at q
  rw [← this, q]; simp only [x1]; congr 1; push_cast; ring

variable {G : Cpt} [IsLie G]
theorem le_of_Exp {S : Subgroup G} (h : ∀ X, Exp X ∈ S) : G0 G ≤ S := fun _ m =>
  (IsClopen.connectedComponent_subset ⟨S.isClosed_of_isOpen (isOpen_of_Exp_mem h), isOpen_of_Exp_mem h⟩ S.one_mem) m
theorem comm_Exp {g : G} {X} (h : Ad g X = X) : Commute g (Exp X) := by simpa using Ad_eq_iff.1 h 1
theorem mem_centralizer_of_ad_eq_one {z : G} (h : Ad z = 1) : z ∈ Subgroup.centralizer (G0 G : Set G) := fun x m =>
  Subgroup.mem_centralizer_singleton_iff.1 (le_of_Exp (fun X => Subgroup.mem_centralizer_singleton_iff.2 (comm_Exp (by rw [h]; rfl)).symm) m)
theorem scal {ρ : Rep G d} (i : IrrOn (G0 G) ρ) {x y : G} (h : Ad x = Ad y) : ∃ c : ℂ, ∀ w, tr ρ (x * w) = c * tr ρ (y * w) := by
  obtain ⟨c, e⟩ := i.2 (ρ (x * y⁻¹)).1 fun g m => by
    show _ = _
    rw [← val_mul, ← val_mul, mem_centralizer_of_ad_eq_one (z := x * y⁻¹) (by rw [map_mul, h, ← map_mul, mul_inv_cancel, map_one]) g m]
  exact ⟨c, fun w => by rw [show x * w = x * y⁻¹ * (y * w) by group, tr, val_mul, e, smul_mul_assoc, one_mul, trace_smul]; rfl⟩

end GeneralLinearForms.Unique.TwistP

namespace GeneralLinearForms.Unique
open McMullenTheorem₂ ActP OrbitP TwistP GaussianFoundations.Lie
theorem s_twist (h24 : St_inner) (h28 : St_act) (h30 : St_orbit) : St_twist := by
  intro G _ r j H P g g₁ top m gH gH₁ hyp
  obtain ⟨-, β, σ, b, a, -, sp, -⟩ := h28 G r j H P g gH
  obtain ⟨Z₀, e₀⟩ := (h28 G r j H P (g⁻¹ * g₁) (by rw [Ad_mul, gH₁]; nth_rw 1 [← gH]; rw [Ad_inv_Ad])).1 m
  obtain ⟨Z₁, Z₂, f, rfl⟩ := sp Z₀
  have add : ∀ X Y, Exp (j (X + Y)) = Exp (j X) * Exp (j Y) := fun X Y => by rw [map_add, Exp_add (P.reg.1.lie _ _)]
  have cj : ∀ Y, Ad (Exp (j (Z₁ + Y)) * g₁ * (Exp (j (Z₁ + Y)))⁻¹) = Ad (g * Exp (j (Z₂ + β.symm Y - Y))) := fun Y => by
    rw [show Z₂ + β.symm Y - Y = β.symm (Z₁ + Y) + (Z₂ + Z₁ - β.symm Z₁) + -(Z₁ + Y) by rw [map_add]; abel, add _ (-_), add (β.symm _), map_neg, Exp_neg, ← beta_inv b, Exp_Ad,
      map_mul Ad g, map_mul Ad (_ * Exp _), map_mul Ad (_ * g⁻¹⁻¹), ← e₀, ← map_mul, ← map_mul, ← map_mul]
    congr 1; group
  have f' : Ad g (j Z₂) = j Z₂ := by rw [b, f]
  have pw : ∀ (k : ℕ) Z, Ad (g ^ k) (j Z) = j ((β ^ k) Z) ∧ ∀ i, P.a ((σ ^ k) i) ((β ^ k) Z) = P.a i Z := fun k Z => by
    induction k with
    | zero => simp
    | succ k h => exact ⟨by rw [pow_succ', Ad_mul, h.1, b, pow_succ']; rfl, fun i => by rw [pow_succ', pow_succ', ← h.2 i, ← a ((σ ^ k) i)]; rfl⟩
  obtain ⟨φ, e⟩ := cobound σ (fun i => P.a i Z₂) (fun i => by rw [← a i, f]) fun k i h => by
    have := h30 G r j H P g k i (k • Z₂) top gH (by rw [map_nsmul, map_nsmul, f']) (fun Z Z' e => by rw [← (pw k Z).2 i, h, P.reg.1.1 (e.symm.trans (pw k Z).1)]) fun d ρ ir => by
      obtain ⟨s, hs⟩ := hyp d k ρ ir
      obtain ⟨c, hc⟩ := scal ir (x := (g * Exp (j Z₂)) ^ k) (y := (Exp (j Z₁) * g₁ * (Exp (j Z₁))⁻¹) ^ k) (by
        have := cj 0
        simp only [add_zero, map_zero, sub_zero] at this
        rw [map_pow, map_pow, this])
      refine ⟨c * s, fun Z q => ?_⟩
      rw [add_comm, add, map_nsmul, Exp_nsmul, ← mul_assoc, ← (comm_Exp f').mul_pow, hc, conj_pow, mul_assoc c, ← hs Z q, mul_assoc,
        (commute_Exp (P.reg.1.lie Z₁ Z)).inv_left.eq, ← mul_assoc, mul_assoc (Exp _), (isCh_tr_rep ρ).conj]
    rwa [map_nsmul, nsmul_eq_mul] at this
  obtain ⟨Y, y⟩ := solve P.indep φ
  refine ⟨Z₁ + Y, ?_⟩
  rw [cj, map_mul, (h24.1 G r j H P).1 _ fun i => by rw [map_sub, map_add, ← a i (β.symm Y), β.apply_symm_apply, y, y, e], mul_one]
end GeneralLinearForms.Unique
