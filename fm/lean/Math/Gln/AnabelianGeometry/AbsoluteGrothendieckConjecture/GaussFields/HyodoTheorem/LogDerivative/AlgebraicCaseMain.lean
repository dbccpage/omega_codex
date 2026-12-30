import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.AlgebraicCase
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.SeparableRelation

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.HyodoTheorem

universe u

variable {p : ℕ} [Fact p.Prime] {CC : Type u} [NontriviallyNormedField CC]

theorem kummerLogDerivAlgebraicUnitAt_of_hasAinfModXiSqData [CharZero CC] (S : gaussFieldSetting p CC)
    (hpkg : ∀ ε : ℕ → CC, isCompatibleRootsOfUnity p ε → hasAinfModXiSqData S ε) : kummerLogDerivAlgebraicUnitAt S := by
  classical
  intro ε r κ D f rf κf hK hD hf hfalg hf1 hrf hκf
  obtain ⟨s, c, hs, hQ, hQ1⟩ := exists_monomial_relation_derivative_ne_zero S hfalg
  obtain ⟨v, w, hw0, hwfix, hvw⟩ := hyodoLogDeriv_step1c S hK hf1 hrf hκf (hpkg ε hK.1) s c
    (fun m => (m.2 : Fin S.g → ℕ)) (fun m => m.1) hs hQ
  have hder := fun l => logDerivation_monomial_relation hD hf s c (fun m => (m.2 : Fin S.g → ℕ)) (fun m => m.1)
    (fun m hm => (hs m hm).1) hQ l
  set Q' : CC := ∑ m ∈ s, (m.1 : CC) * c m * (∏ i, S.y i ^ (m.2 : Fin S.g → ℕ) i) * f ^ (m.1 - 1)
    with hQ'
  have hQ'mem : Q' ∈ S.FF := sum_mem fun m hm =>
    mul_mem (mul_mem (mul_mem (natCast_mem _ _) (constants_mem_FF S _ (hs m hm).1))
      (prod_mem fun i _ => pow_mem (gaussVariable_mem_FF S i) _)) (pow_mem hf _)
  have hf0 : f ≠ 0 := by intro h; rw [h, norm_zero] at hf1; exact zero_ne_one hf1
  have hjf : ∑ m ∈ s, (m.1 : CC) * (c m * (∏ i, S.y i ^ (m.2 : Fin S.g → ℕ) i) * f ^ m.1) =
      f * Q' := by
    rw [hQ', Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rcases m with ⟨j, I⟩
    rcases j with _ | j
    · simp
    · simp only [Nat.add_sub_cancel, pow_succ]
      ring
  refine ⟨v / (w * f * Q'), fun σ => ?_⟩
  rw [map_div₀, map_mul, map_mul, hwfix σ, isometricAutFixing_fix σ hf, isometricAutFixing_fix σ hQ'mem, ← sub_div,
    hvw σ]
  have hexp : ∑ m ∈ s, ((∑ i, ((m.2 : Fin S.g → ℕ) i : CC) * S.zp (κ i σ)) +
        (m.1 : CC) * S.zp (κf σ)) * (c m * (∏ i, S.y i ^ (m.2 : Fin S.g → ℕ) i) * f ^ m.1) =
      ∑ i, S.zp (κ i σ) * ∑ m ∈ s, ((m.2 : Fin S.g → ℕ) i : CC) *
        (c m * (∏ i, S.y i ^ (m.2 : Fin S.g → ℕ) i) * f ^ m.1) +
      S.zp (κf σ) * ∑ m ∈ s, (m.1 : CC) * (c m * (∏ i, S.y i ^ (m.2 : Fin S.g → ℕ) i) * f ^ m.1) := by
    simp only [add_mul, Finset.sum_mul, Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => ?_
      ring
    all_goals (refine Finset.sum_congr rfl fun m _ => ?_; ring)
  rw [hexp, hjf]
  have hsum : ∑ i, S.zp (κ i σ) * ∑ m ∈ s, ((m.2 : Fin S.g → ℕ) i : CC) *
        (c m * (∏ i, S.y i ^ (m.2 : Fin S.g → ℕ) i) * f ^ m.1) =
      -(Q' * f) * ∑ i, D i f / f * S.zp (κ i σ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hder i]
    field_simp
  rw [hsum]
  have hQ'0 : Q' ≠ 0 := hQ1
  field_simp
  ring

theorem kummerLogDerivAlgebraicUnit_of_pkg (hpkg : ainfModXiSqDataExists.{u}) : kummerLogDerivAlgebraicUnit.{u} := by
  intro p _ CC _ _ _ _ _ S
  exact kummerLogDerivAlgebraicUnitAt_of_hasAinfModXiSqData S (fun ε hε => hpkg p CC S ε hε)

end AbsoluteGrothendieck.GaussFields.HyodoTheorem

end
