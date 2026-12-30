import Gln.AnabelianGeometry.HilbertianFields.GroupStatements
set_option autoImplicit false
open MulAction

namespace HilbertianFields.HilbertianProofs.TorsionFiltrationPower
variable {G A : Type} [Group G] [AddCommGroup A] [DistribMulAction G A]

theorem mem_torsionFixingSubgroup (m : ℕ) (g : G) : g ∈ torsionFixingSubgroup₃ G A m ↔ ∀ P : A, m • P = 0 → g • P = P := by
  unfold torsionFixingSubgroup₃
  rw [mem_fixingSubgroup_iff]
  exact Iff.rfl

theorem inv_mul_mem_torsionFixingSubgroup (m : ℕ) (a b : G) :
    a⁻¹ * b ∈ torsionFixingSubgroup₃ G A m ↔ ∀ P : A, m • P = 0 → b • P = a • P := by
  rw [mem_torsionFixingSubgroup]
  refine forall_congr' fun P => imp_congr_right fun _ => ?_
  rw [mul_smul, inv_smul_eq_iff]

theorem pow_smul_eq_add_of_mem_torsionFixingSubgroup (hP : HilbertianFields.TorsionActionPowerFormula) {p i : ℕ} (hi : 2 ≤ i) {g : G} (hg : g ∈ torsionFixingSubgroup₃ G A (p ^ i)) {Q : A}
    (hQ : p ^ (i + 2) • Q = 0) : g ^ p • Q = Q + (g • (p • Q) - p • Q) := by
  have h0 : (p ^ i * p ^ i) • Q = 0 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
    have e : p ^ (2 + j) * p ^ (2 + j) = p ^ j * p ^ (2 + j + 2) := by ring
    rw [e, mul_smul, hQ, smul_zero]
  rw [hP G A (p ^ i) p g Q hg h0, smul_sub, smul_comm g p Q]

theorem pow_mem_torsionFixingSubgroup_succ (hP : HilbertianFields.TorsionActionPowerFormula) {p i : ℕ} (hi : 2 ≤ i) {g : G} (hg : g ∈ torsionFixingSubgroup₃ G A (p ^ i)) :
    g ^ p ∈ torsionFixingSubgroup₃ G A (p ^ (i + 1)) := by
  rw [mem_torsionFixingSubgroup]
  intro P hP1
  have h2 : p ^ (i + 2) • P = 0 := by
    rw [pow_succ' p (i + 1), mul_smul, hP1, smul_zero]
  have h3 : p ^ i • (p • P) = 0 := by
    rw [← mul_smul, ← pow_succ, hP1]
  rw [pow_smul_eq_add_of_mem_torsionFixingSubgroup hP hi hg h2, (mem_torsionFixingSubgroup _ _).1 hg _ h3, sub_self, add_zero]

theorem pow_inv_mul_pow_mem_torsionFixingSubgroup_iff_key (hP : HilbertianFields.TorsionActionPowerFormula) {p i : ℕ} (hi : 2 ≤ i)
    (hdiv : ∀ P : A, p ^ (i + 1) • P = 0 → ∃ Q : A, p ^ (i + 1) • Q = p ^ i • P) {a b : G}
    (ha : a ∈ torsionFixingSubgroup₃ G A (p ^ i)) (hb : b ∈ torsionFixingSubgroup₃ G A (p ^ i)) :
    (a ^ p)⁻¹ * b ^ p ∈ torsionFixingSubgroup₃ G A (p ^ (i + 2)) ↔ a⁻¹ * b ∈ torsionFixingSubgroup₃ G A (p ^ (i + 1)) := by
  rw [inv_mul_mem_torsionFixingSubgroup, inv_mul_mem_torsionFixingSubgroup]
  constructor
  · intro hab P hP1
    obtain ⟨Q, hQ⟩ := hdiv P hP1
    have h2 : p ^ (i + 2) • Q = 0 := by
      rw [pow_succ' p (i + 1), mul_smul, hQ, ← mul_smul, ← pow_succ', hP1]
    have h3 : p ^ i • (P - p • Q) = 0 := by
      rw [smul_sub, ← mul_smul, ← pow_succ, hQ, sub_self]
    have h4 := hab Q h2
    rw [pow_smul_eq_add_of_mem_torsionFixingSubgroup hP hi ha h2, pow_smul_eq_add_of_mem_torsionFixingSubgroup hP hi hb h2] at h4
    have h5 : b • (p • Q) = a • (p • Q) := sub_left_injective (add_left_cancel h4)
    have h6 := (mem_torsionFixingSubgroup _ _).1 ha _ h3
    have h7 := (mem_torsionFixingSubgroup _ _).1 hb _ h3
    have e : P = (P - p • Q) + p • Q := (sub_add_cancel _ _).symm
    rw [e, smul_add, smul_add, h5, h6, h7]
  · intro hab Q h2
    have h3 : p ^ (i + 1) • (p • Q) = 0 := by
      rw [← mul_smul, ← pow_succ, h2]
    rw [pow_smul_eq_add_of_mem_torsionFixingSubgroup hP hi ha h2, pow_smul_eq_add_of_mem_torsionFixingSubgroup hP hi hb h2, hab _ h3]

end HilbertianFields.HilbertianProofs.TorsionFiltrationPower

open HilbertianFields.HilbertianProofs.TorsionFiltrationPower in
theorem HilbertianFields.HilbertianProofs.torsionFiltrationPowerMap_of_powerFormula (h : HilbertianFields.TorsionActionPowerFormula) : HilbertianFields.TorsionFiltrationPowerMap := by
  intro G A _ _ _ p i H hi hH hdiv hpos
  have hmem : ∀ g : H, g.1 ^ p ∈ H ⊓ HilbertianFields.torsionFixingSubgroup₃ G A (p ^ (i + 1)) := fun g =>
    ⟨H.pow_mem g.2 p, HilbertianFields.HilbertianProofs.TorsionFiltrationPower.pow_mem_torsionFixingSubgroup_succ h hi (hH g.2)⟩
  let u : H → (H ⊓ HilbertianFields.torsionFixingSubgroup₃ G A (p ^ (i + 1)) : Subgroup G) := fun g => ⟨g.1 ^ p, hmem g⟩
  have hu : ∀ a b : H, (u a)⁻¹ * u b ∈ (HilbertianFields.torsionFixingSubgroup₃ G A (p ^ (i + 2))).subgroupOf (H ⊓ HilbertianFields.torsionFixingSubgroup₃ G A (p ^ (i + 1))) ↔
      a⁻¹ * b ∈ (HilbertianFields.torsionFixingSubgroup₃ G A (p ^ (i + 1))).subgroupOf H := fun a b => by
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf]
    exact pow_inv_mul_pow_mem_torsionFixingSubgroup_iff_key h hi hdiv (hH a.2) (hH b.2)
  let f : H ⧸ (HilbertianFields.torsionFixingSubgroup₃ G A (p ^ (i + 1))).subgroupOf H →
      (H ⊓ HilbertianFields.torsionFixingSubgroup₃ G A (p ^ (i + 1)) : Subgroup G) ⧸
        (HilbertianFields.torsionFixingSubgroup₃ G A (p ^ (i + 2))).subgroupOf (H ⊓ HilbertianFields.torsionFixingSubgroup₃ G A (p ^ (i + 1))) :=
    fun q => QuotientGroup.mk (u q.out)
  have hf : Function.Injective f := by
    intro a b hab
    have h1 := (hu _ _).1 (QuotientGroup.eq.1 hab)
    have h2 := QuotientGroup.eq.2 h1
    rwa [QuotientGroup.out_eq', QuotientGroup.out_eq'] at h2
  haveI hfin : Finite ((H ⊓ HilbertianFields.torsionFixingSubgroup₃ G A (p ^ (i + 1)) : Subgroup G) ⧸
      (HilbertianFields.torsionFixingSubgroup₃ G A (p ^ (i + 2))).subgroupOf (H ⊓ HilbertianFields.torsionFixingSubgroup₃ G A (p ^ (i + 1)))) :=
    Nat.finite_of_card_ne_zero hpos.ne'
  refine ⟨Nat.card_le_card_of_injective f hf, fun heq g hg => ?_⟩
  have hbij : Function.Bijective f := hf.bijective_of_nat_card_le (le_of_eq heq.symm)
  obtain ⟨q, hq⟩ := hbij.2 (QuotientGroup.mk ⟨g, hg⟩)
  refine ⟨q.out.1, q.out.2, ?_⟩
  have h1 := QuotientGroup.eq.1 hq
  rw [Subgroup.mem_subgroupOf] at h1
  exact h1
