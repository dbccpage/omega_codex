import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.KummerMaps
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.KummerTower.GaussProperty

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.KummerTowerAverages

open AbsoluteGrothendieck.GaussFields.HyodoTheorem

universe u

variable {p : ℕ} [Fact p.Prime] {CC : Type*} [NontriviallyNormedField CC]

theorem gaussField_poly_natDegree_ne_zero (S : gaussFieldSetting p CC) : S.F.natDegree ≠ 0 := by
  intro h
  have h1 : S.F = Polynomial.C (S.F.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h
  have h2 : S.F.coeff 0 = 1 := by
    have := S.F_monic.coeff_natDegree
    rwa [h] at this
  have h3 := S.F_root
  rw [h1, h2, Polynomial.eval_C] at h3
  exact one_ne_zero h3

theorem kummerImageSubgroup_sub [CharZero CC] [IsUltrametricDist CC] (S : gaussFieldSetting p CC)
    {ε : ℕ → CC} {r : Fin S.g → ℕ → CC} {κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]}
    (h : isKummerData S ε r κ) :
    ∀ v ∈ kummerImageSubgroup κ, ∃ σ : isometricAutFixing S.FF, ∀ i, κ i σ = v i := by
  have hr0 : ∀ i n, r i n ≠ 0 := by
    intro i n h0
    have := norm_gaussVariableRoot_eq_one S (fun i => (h.2 i).1) i n
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  have hadd : ∀ i σ τ, κ i (σ * τ) = κ i σ + κ i τ := fun i σ τ =>
    kummer_add S h.1 (hr0 i) (h.2 i).2 σ τ
  have h1 : ∀ i, κ i 1 = 0 := fun i => by
    have := hadd i 1 1
    simp only [mul_one] at this
    linear_combination -this
  intro v hv
  induction hv using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨σ, rfl⟩ := hx
    exact ⟨σ, fun i => rfl⟩
  | zero => exact ⟨1, fun i => h1 i⟩
  | add x y _ _ hx hy =>
    obtain ⟨σ, hσ⟩ := hx
    obtain ⟨τ, hτ⟩ := hy
    exact ⟨σ * τ, fun i => by rw [hadd, hσ, hτ]; rfl⟩
  | neg x _ hx =>
    obtain ⟨σ, hσ⟩ := hx
    refine ⟨σ⁻¹, fun i => ?_⟩
    have := hadd i σ σ⁻¹
    rw [mul_inv_cancel, h1, hσ] at this
    simp only [Pi.neg_apply]
    linear_combination -this

theorem kummerDualGeneratorsOfIndexBoundAt_thm [CharZero CC] [IsUltrametricDist CC] (S : gaussFieldSetting p CC) :
    KummerDualGeneratorsOfIndexBoundAt S := by
  classical
  have hp := (Fact.out : p.Prime)
  have hN := gaussField_poly_natDegree_ne_zero S
  refine ⟨Nat.pow_log_le_self p hN, ?_⟩
  intro ε r κ h hi0 hiN
  obtain ⟨e, u, hu, hn⟩ := Nat.exists_eq_pow_mul_and_not_dvd hi0 p hp.ne_one
  have hu0 : 0 < u := Nat.pos_of_ne_zero (by rintro rfl; exact hu (dvd_zero p))
  have he : e ≤ Nat.log p S.F.natDegree := by
    apply Nat.le_log_of_pow_le hp.one_lt
    calc p ^ e ≤ p ^ e * u := Nat.le_mul_of_pos_right _ hu0
      _ = (kummerImageSubgroup κ).index := hn.symm
      _ ≤ _ := hiN
  have hunit : IsUnit (u : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
    exact (Nat.Prime.coprime_iff_not_dvd hp).2 hu
  have key : ∀ j : Fin S.g, ∃ σ : isometricAutFixing S.FF, ∀ i,
      κ i σ = if i = j then (p : ℤ_[p]) ^ Nat.log p S.F.natDegree else 0 := by
    intro j
    have hmem := AddSubgroup.nsmul_index_mem (kummerImageSubgroup κ)
      (fun i => if i = j then (↑hunit.unit⁻¹ : ℤ_[p]) *
        (p : ℤ_[p]) ^ (Nat.log p S.F.natDegree - e) else 0)
    obtain ⟨σ, hσ⟩ := kummerImageSubgroup_sub S h _ hmem
    refine ⟨σ, fun i => ?_⟩
    rw [hσ, Pi.smul_apply, nsmul_eq_mul]
    split_ifs with hij
    · rw [hn]
      push_cast
      calc (p : ℤ_[p]) ^ e * (u : ℤ_[p]) *
            ((↑hunit.unit⁻¹ : ℤ_[p]) * (p : ℤ_[p]) ^ (Nat.log p S.F.natDegree - e))
          = (p : ℤ_[p]) ^ e * (p : ℤ_[p]) ^ (Nat.log p S.F.natDegree - e) *
              ((u : ℤ_[p]) * ↑hunit.unit⁻¹) := by ring
        _ = (p : ℤ_[p]) ^ Nat.log p S.F.natDegree := by
          rw [IsUnit.mul_val_inv, mul_one, ← pow_add, Nat.add_sub_cancel' he]
    · simp
  choose s hs using key
  exact ⟨s, fun i j => hs j i⟩

theorem kummerDualGeneratorsOfIndexBound_thm : KummerDualGeneratorsOfIndexBound.{u} := by
  intro p _ CC _ _ _ _ _ S
  exact kummerDualGeneratorsOfIndexBoundAt_thm S

end AbsoluteGrothendieck.GaussFields.KummerTowerAverages

end
