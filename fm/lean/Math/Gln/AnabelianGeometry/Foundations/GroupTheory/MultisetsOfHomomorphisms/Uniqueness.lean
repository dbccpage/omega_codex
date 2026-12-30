import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.SumsOfLinearCharacters.Statements

namespace PadicSections.G

theorem homEqOfValuesAmongHoms_holds : HomEqOfValuesAmongHoms := by
  intro r n P _ _ A _ _ hr hn ka κ hκ
  classical
  have := Fact.mk hr
  by_contra hne
  push Not at hne
  set δ : Fin n → (P →* Multiplicative A) := fun i => κ * (ka i)⁻¹ with hδ
  have hmem : ∀ i y, y ∈ (δ i).ker ↔ κ y = ka i y := by
    intro i y
    simp [δ, MonoidHom.mem_ker, mul_inv_eq_one]
  have hpow : ∀ x : Multiplicative A, x ^ r = 1 := by
    intro x
    have h0 : r • (Multiplicative.toAdd x) = 0 := by
      rw [← Nat.cast_smul_eq_nsmul (ZMod r), ZMod.natCast_self, zero_smul]
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_one]
    exact h0
  have hidx : ∀ i, r ≤ (δ i).ker.index := by
    intro i
    have hex : ∃ y, δ i y ≠ 1 := by
      by_contra h
      push Not at h
      apply hne i
      ext y
      exact (hmem i y).1 (MonoidHom.mem_ker.2 (h y))
    obtain ⟨y, hy⟩ := hex
    have hord : orderOf (δ i y) = r := orderOf_eq_prime (hpow _) hy
    rw [Subgroup.index_ker]
    have hz : Nat.card (Subgroup.zpowers (δ i y)) = r := by rw [Nat.card_zpowers, hord]
    rw [← hz]
    apply Subgroup.card_le_of_le
    intro z hz'
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz'
    exact MonoidHom.mem_range.2 ⟨y ^ k, map_zpow _ _ _⟩
  have hcard : ∀ i, Nat.card (δ i).ker * r ≤ Nat.card P := by
    intro i
    calc Nat.card (δ i).ker * r ≤ Nat.card (δ i).ker * (δ i).ker.index :=
          Nat.mul_le_mul_left _ (hidx i)
      _ = Nat.card P := Subgroup.card_mul_index _
  have hfil : ∀ i, (Finset.univ.filter (fun y => y ∈ (δ i).ker)).card = Nat.card (δ i).ker := by
    intro i
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight (by simp))
  have hcov : Fintype.card P ≤ ∑ i, (Finset.univ.filter (fun y => y ∈ (δ i).ker)).card := by
    calc Fintype.card P = (Finset.univ : Finset P).card := rfl
      _ ≤ (Finset.univ.biUnion fun i => Finset.univ.filter (fun y => y ∈ (δ i).ker)).card := by
          apply Finset.card_le_card
          intro y _
          obtain ⟨i, hi⟩ := hκ y
          simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
          exact ⟨i, (hmem i y).2 hi⟩
      _ ≤ _ := Finset.card_biUnion_le
  simp_rw [hfil] at hcov
  have hmain : r * Fintype.card P ≤ n * Fintype.card P := by
    calc r * Fintype.card P ≤ ∑ i, r * Nat.card (δ i).ker := by
          rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left _ hcov
      _ ≤ ∑ _i : Fin n, Nat.card P :=
          Finset.sum_le_sum fun i _ => by rw [mul_comm]; exact hcard i
      _ = n * Fintype.card P := by simp [Nat.card_eq_fintype_card]
  have hpos : 0 < Fintype.card P := Fintype.card_pos
  have := Nat.le_of_mul_le_mul_right hmain hpos
  omega

end PadicSections.G
