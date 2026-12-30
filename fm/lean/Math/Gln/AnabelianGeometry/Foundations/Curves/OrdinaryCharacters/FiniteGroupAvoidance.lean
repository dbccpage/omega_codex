import Mathlib

noncomputable section
open Classical
namespace PadicSections.G.Mv

theorem pow_add_mul_lt_pow (l q m g N c : ℕ) (hl : 2 ≤ l) (hg : 1 ≤ g) (hm : m = l * q)
    (hZ : N * m ^ 2 ≤ c * m ^ (2 * g)) (hmc : 2 * c < m) : q ^ (2 * g) + m * N < m ^ (2 * g) := by
  have hm0 : 0 < m := by omega
  have hA : m ^ (2 * g) = l ^ (2 * g) * q ^ (2 * g) := by rw [hm, mul_pow]
  have h4 : 4 ≤ l ^ (2 * g) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (2 * g) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ l ^ (2 * g) := Nat.pow_le_pow_left hl _
  have hB : 4 * q ^ (2 * g) ≤ m ^ (2 * g) := by rw [hA]; exact Nat.mul_le_mul_right _ h4
  have hApos : 0 < m ^ (2 * g) := pow_pos hm0 _
  set A := m ^ (2 * g)
  set B := q ^ (2 * g)
  set X := m ^ 2 with hX
  have hXpos : 0 < X := by positivity
  have hQ : 2 * (m * N * X) < X * A := by
    have e1 : m * N * X = m * (N * X) := by ring
    rw [e1]
    calc 2 * (m * (N * X)) ≤ 2 * (m * (c * A)) := by gcongr
      _ = (2 * c) * m * A := by ring
      _ < m * m * A := by
          apply Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hmc hm0) hApos
      _ = X * A := by rw [hX]; ring
  have hP : 4 * (B * X) ≤ A * X := by
    have := Nat.mul_le_mul_right X hB; linarith
  have hsum : (B + m * N) * X < A * X := by nlinarith
  exact Nat.lt_of_mul_lt_mul_right hsum

theorem exists_nsmul_ne_zero_and_multiples_notMem {G : Type} [AddCommGroup G] [Finite G] (l q m g c e : ℕ) (hl : l.Prime)
    (hg : 1 ≤ g) (hm : m = l * q) (hme : m = l ^ e) (hcard : Nat.card G = m ^ (2 * g))
    (htor : ∀ x : G, m • x = 0) (Z : Set G) (hZ : Z.ncard * m ^ 2 ≤ c * m ^ (2 * g))
    (hsmall : {x : G | q • x = 0}.ncard ≤ q ^ (2 * g)) (hmc : 2 * c < m) :
    ∃ x : G, q • x ≠ 0 ∧ ∀ r : ℕ, r < m → ¬ l ∣ r → r • x ∉ Z := by
  haveI := Fintype.ofFinite G
  set S : Finset ℕ := (Finset.range m).filter (fun r => ¬ l ∣ r) with hS
  set ZF : Finset G := Z.toFinset with hZF
  set A0 : Finset G := Finset.univ.filter (fun x : G => q • x = 0) with hA0
  set BadF : Finset G := A0 ∪ S.biUnion (fun r => Finset.univ.filter (fun x : G => r • x ∈ Z)) with hBad
  have hinj : ∀ r ∈ S, Function.Injective (fun x : G => r • x) := by
    intro r hr x y hxy
    simp only [hS, Finset.mem_filter] at hr
    have hcop : Nat.Coprime r m := by
      rw [hme]
      exact Nat.Coprime.pow_right _ ((Nat.coprime_comm).mp ((Nat.Prime.coprime_iff_not_dvd hl).mpr hr.2))
    have h1 : r • (x - y) = 0 := by simp only at hxy; rw [smul_sub, hxy, sub_self]
    have h2 : m • (x - y) = 0 := htor _
    have h3 := Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero h1) (addOrderOf_dvd_of_nsmul_eq_zero h2)
    rw [hcop] at h3
    have h4 := addOrderOf_dvd_iff_nsmul_eq_zero.mp h3
    rw [one_nsmul] at h4
    exact sub_eq_zero.mp h4
  have hN : Z.ncard = ZF.card := Set.ncard_eq_toFinset_card' Z
  have hpre : ∀ r ∈ S, (Finset.univ.filter (fun x : G => r • x ∈ Z)).card ≤ ZF.card := by
    intro r hr
    apply Finset.card_le_card_of_injOn (fun x : G => r • x)
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx
      simpa [hZF] using hx
    · exact (hinj r hr).injOn
  have hA0c : A0.card ≤ q ^ (2 * g) := by
    have : {x : G | q • x = 0}.ncard = A0.card := by
      rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
    omega
  have hSc : S.card ≤ m := by
    calc S.card ≤ (Finset.range m).card := Finset.card_filter_le _ _
      _ = m := Finset.card_range m
  have hBc : BadF.card ≤ q ^ (2 * g) + m * ZF.card := by
    calc BadF.card ≤ A0.card + (S.biUnion (fun r => Finset.univ.filter (fun x : G => r • x ∈ Z))).card :=
          Finset.card_union_le _ _
      _ ≤ A0.card + ∑ r ∈ S, (Finset.univ.filter (fun x : G => r • x ∈ Z)).card := by
          gcongr; exact Finset.card_biUnion_le
      _ ≤ q ^ (2 * g) + ∑ _r ∈ S, ZF.card := add_le_add hA0c (Finset.sum_le_sum fun r hr => hpre r hr)
      _ = q ^ (2 * g) + S.card * ZF.card := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ q ^ (2 * g) + m * ZF.card := by gcongr
  have hlt : q ^ (2 * g) + m * ZF.card < m ^ (2 * g) :=
    pow_add_mul_lt_pow l q m g ZF.card c hl.two_le hg hm (by rw [← hN]; exact hZ) hmc
  have hcardU : (Finset.univ : Finset G).card = m ^ (2 * g) := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hcard]
  obtain ⟨x, -, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := BadF) (t := Finset.univ)
    (by rw [hcardU]; omega)
  refine ⟨x, fun h => hx (Finset.mem_union_left _ (by simp [hA0, h])), fun r hr hlr hZr => hx ?_⟩
  apply Finset.mem_union_right
  exact Finset.mem_biUnion.mpr ⟨r, by simp [hS, hr, hlr], by simp [hZr]⟩

end PadicSections.G.Mv
