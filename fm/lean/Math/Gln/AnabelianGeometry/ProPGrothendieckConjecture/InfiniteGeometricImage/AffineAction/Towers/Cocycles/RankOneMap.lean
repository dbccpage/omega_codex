import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.MeasureStatements

noncomputable section
namespace ProPGrothendieck.SO.A.B
open Module Function
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {O : Type} [Group O] [TopologicalSpace O] {V : ℕ → Subgroup O} {s : MulAut O} {k : ℕ} (Γ : FloorPairingModule p O V s k)
theorem D_apply_D_pow (n : ℕ) (x : Γ.M) : Γ.D ((Γ.D ^ n) x) = (Γ.D ^ (n + 1)) x := by rw [pow_succ', Module.End.mul_apply]
theorem pairing_D_right (i : ℕ) (m m' : Γ.M) : Γ.I i m (Γ.D m') = -Γ.I i (Γ.D m) m' - Γ.I i (Γ.D m) (Γ.D m') := by
  have := (Γ.iv.1 i 1 m m').2.2.1
  simp only [map_add, LinearMap.add_apply] at this
  linear_combination this
theorem pairing_D_pow_eq_zero_of_lt (i : ℕ) : ∀ (c a b : ℕ) (u v : Γ.M), k + 1 ≤ a + c → k + 1 ≤ a + b → Γ.I i ((Γ.D ^ a) u) ((Γ.D ^ b) v) = 0 := by
  intro c
  induction c with
  | zero => intro a b u v h _; rw [pow_eq_zero_of_le (show k + 1 ≤ a from h) Γ.du.2.1]; simp
  | succ c ih =>
    intro a b u v h l
    by_cases t : k + 1 ≤ a
    · rw [pow_eq_zero_of_le t Γ.du.2.1]; simp
    · obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
      rw [← D_apply_D_pow, pairing_D_right, D_apply_D_pow, D_apply_D_pow, ih (a + 1) b u v (by omega) (by omega), ih (a + 1) (b + 1) u v (by omega) (by omega)]
      simp
theorem pairing_D_pow_of_add_eq (i : ℕ) : ∀ (b a : ℕ) (u v : Γ.M), a + b = k → Γ.I i ((Γ.D ^ a) u) ((Γ.D ^ b) v) = (-1) ^ b * Γ.I i ((Γ.D ^ k) u) v := by
  intro b
  induction b with
  | zero => intro a u v h; obtain rfl : a = k := by omega
            simp
  | succ b ih =>
    intro a u v h
    rw [← D_apply_D_pow, pairing_D_right, D_apply_D_pow, D_apply_D_pow, ih (a + 1) u v (by omega), pairing_D_pow_eq_zero_of_lt Γ i (k + 1) (a + 1) (b + 1) u v (by omega) (by omega)]
    ring
theorem rho_D_pow (y : O) (n : ℕ) (m : Γ.M) : Γ.ρ y ((Γ.D ^ n) m) = (Γ.D ^ n) (Γ.ρ y m) :=
  (LinearMap.congr_fun ((Γ.du.2.2.1 y).pow_left n).eq m).symm
theorem pairing_rho_rho (i : ℕ) (x y : O) (w m : Γ.M) : Γ.I i (Γ.ρ x w) (Γ.ρ y m) = Γ.I i (Γ.ρ (y⁻¹ * x) w) m := by
  rw [← (Γ.iv.1 i y (Γ.ρ (y⁻¹ * x) w) m).1, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
omit [TopologicalSpace O] in
theorem sum_quotient_out_mul_left₄ {H : Subgroup O} [Fintype (O ⧸ H)] {B : Type} [AddCommMonoid B] (F : O → B) (hF : ∀ x, ∀ v ∈ H, F (x * v) = F x) (y : O) :
    ∑ x : O ⧸ H, F (y * x.out) = ∑ x : O ⧸ H, F x.out := by
  refine Fintype.sum_equiv (MulAction.toPerm y) _ _ fun x => ?_
  obtain ⟨v, e⟩ := QuotientGroup.mk_out_eq_mul H (y * x.out)
  have t : MulAction.toPerm y x = ((y * x.out : O) : O ⧸ H) := by
    conv_lhs => rw [← QuotientGroup.out_eq' x]
    rfl
  rw [t, e, hF _ _ v.2]
variable {A : Type} [AddCommGroup A] [Module ℤ_[p] A] (α : O →* End ℤ_[p] A) (i : ℕ) [Fintype (O ⧸ V i)]
def auxiliaryTerm₂₃ (w : Γ.M) (a : A) : Γ.M →ₗ[ℤ_[p]] A := ∑ x : O ⧸ V i, (Γ.I i (Γ.ρ x.out w)).smulRight (α x.out a)
theorem rankOneMap_apply (w : Γ.M) (a : A) (m : Γ.M) : auxiliaryTerm₂₃ Γ α i w a m = ∑ x : O ⧸ V i, Γ.I i (Γ.ρ x.out w) m • α x.out a := by
  simp [auxiliaryTerm₂₃, LinearMap.sum_apply]
def rankOneMapSpan (W : Submodule ℤ_[p] Γ.M) : Submodule ℤ_[p] (Γ.M →ₗ[ℤ_[p]] A) := .span _ {f | ∃ w ∈ W, ∃ a, f = auxiliaryTerm₂₃ Γ α i w a}
variable {α i} (hα : ∀ v ∈ V i, α v = 1)
include hα
theorem rankOneMap_rho (w : Γ.M) (a : A) (y : O) (m : Γ.M) : auxiliaryTerm₂₃ Γ α i w a (Γ.ρ y m) = α y (auxiliaryTerm₂₃ Γ α i w a m) := by
  have r := sum_quotient_out_mul_left₄ (H := V i) (fun x => Γ.I i (Γ.ρ x w) m • α (y * x) a) (fun x v hv => by
    have e := (Γ.iv.2.1 w m i x).1 v hv
    simp only at e
    rw [e, ← mul_assoc, map_mul α (y * x), hα v hv, mul_one]) y⁻¹
  rw [rankOneMap_apply, rankOneMap_apply, map_sum]
  simp only [mul_inv_cancel_left] at r
  simp only [pairing_rho_rho, map_smul]
  rw [r]
  exact Finset.sum_congr rfl fun x _ => by rw [map_mul, Module.End.mul_apply]
theorem rankOneMap_eq_smul_of_pairing {w m : Γ.M} {c : ℤ_[p]} (a : A) (h : ∀ x, Γ.I i (Γ.ρ x w) m = if x ∈ V i then c else 0) : auxiliaryTerm₂₃ Γ α i w a m = c • a := by
  have e : ∀ x : O ⧸ V i, Γ.I i (Γ.ρ x.out w) m • α x.out a = if x = ((1 : O) : O ⧸ V i) then c • a else 0 := fun x => by
    have q : x = ((1 : O) : O ⧸ V i) ↔ x.out ∈ V i := by
      conv_lhs => rw [← QuotientGroup.out_eq' x]
      rw [QuotientGroup.eq, mul_one, inv_mem_iff]
    rw [h]
    by_cases t : x.out ∈ V i
    · rw [if_pos t, if_pos (q.2 t), hα _ t, Module.End.one_apply]
    · rw [if_neg t, if_neg (mt q.1 t), zero_smul]
  rw [rankOneMap_apply, Finset.sum_congr rfl fun x _ => e x, Finset.sum_ite_eq' Finset.univ]
  simp
end ProPGrothendieck.SO.A.B
