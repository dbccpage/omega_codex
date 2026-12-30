import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaBasis.LatticePointOperator

noncomputable section

open Classical

namespace PadicSections.G.WeilPairingOrthogonality

open PadicSections.G.ThetaVarieties PadicSections.G.ThetaTransformationLaws PadicSections.G.ThetaTranslationOperators

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (T : ThetaVarietyData K Ω)

def E2 (n : ℕ) : Prop :=
    (∀ A A' B, A ∈ T.TorsionPreimageSubgroup n → A' ∈ T.TorsionPreimageSubgroup n → B ∈ T.TorsionPreimageSubgroup n →
      T.ee n (A + A') B = T.ee n A B * T.ee n A' B ∧ T.ee n B (A + A') = T.ee n B A * T.ee n B A') ∧
    (∀ A B, A ∈ T.TorsionPreimageSubgroup n → B ∈ T.Λ → T.ee n A B = 1 ∧ T.ee n B A = 1) ∧
    (∀ A B, A ∈ T.TorsionPreimageSubgroup n → B ∈ T.TorsionPreimageSubgroup n → T.ee n A B ^ n = 1) ∧
    (∀ A ∈ T.TorsionPreimageSubgroup n, T.ee n A A = 1) ∧
    (∀ (σ : Ω ≃ₐ[K] Ω) A B, A ∈ T.TorsionPreimageSubgroup n → B ∈ T.TorsionPreimageSubgroup n → σ (T.ee n A B) = T.ee n (σ • A) (σ • B)) ∧
    (∀ (m : ℕ) A B, A ∈ T.TorsionPreimageSubgroup (m * n) → B ∈ T.TorsionPreimageSubgroup n → T.ee (m * n) A B = T.ee n (m • A) B) ∧
    (∀ A ∈ T.TorsionPreimageSubgroup n, (∀ B ∈ T.TorsionPreimageSubgroup n, T.ee n A B = 1) → A ∈ T.Λ) ∧
    ∃ ε : ℤˣ, ∀ A B (f : T.M → Ω), A ∈ T.TorsionPreimageSubgroup n → B ∈ T.TorsionPreimageSubgroup n →
      T.Tr n A (T.Tr n B f) = T.ee n B A ^ (ε : ℤ) • T.Tr n B (T.Tr n A f)

variable {T}

theorem mem_torsion_of_mem_lattice₂ {n : ℕ} {y : T.M} (hy : y ∈ T.Λ) : y ∈ T.TorsionPreimageSubgroup n := T.Λ.nsmul_mem hy n

theorem pairing_ee_mul_swap_eq_one {n : ℕ} (hE : E2 T n) {A B : T.M} (hA : A ∈ T.TorsionPreimageSubgroup n) (hB : B ∈ T.TorsionPreimageSubgroup n) :
    T.ee n A B * T.ee n B A = 1 := by
  have hAB : A + B ∈ T.TorsionPreimageSubgroup n := (T.TorsionPreimageSubgroup n).add_mem hA hB
  have h1 := hE.2.2.2.1 _ hAB
  rw [(hE.1 A B (A + B) hA hB hAB).1, (hE.1 A B A hA hB hA).2, (hE.1 A B B hA hB hB).2,
    hE.2.2.2.1 A hA, hE.2.2.2.1 B hB] at h1
  rw [← h1]; ring

theorem weilPairing_ne_zero₂ {n : ℕ} (hE : E2 T n) {A B : T.M} (hA : A ∈ T.TorsionPreimageSubgroup n) (hB : B ∈ T.TorsionPreimageSubgroup n) :
    T.ee n A B ≠ 0 := by
  intro h0; have := pairing_ee_mul_swap_eq_one hE hA hB; rw [h0, zero_mul] at this; exact zero_ne_one this

theorem lift_sub {m : ℕ} (b : T.TorsionQuotient m → T.M)
    (hb : ∀ x, ∃ hb : b x ∈ T.TorsionPreimageSubgroup m, (QuotientAddGroup.mk (⟨b x, hb⟩ : T.TorsionPreimageSubgroup m) : T.TorsionQuotient m) = x)
    {B B' : T.M} (hB : B ∈ T.TorsionPreimageSubgroup m) (hB' : B' ∈ T.TorsionPreimageSubgroup m)
    (he : (QuotientAddGroup.mk (⟨B, hB⟩ : T.TorsionPreimageSubgroup m) : T.TorsionQuotient m) = QuotientAddGroup.mk ⟨B', hB'⟩) :
    B - B' ∈ T.Λ := by
  rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at he
  have : B - B' = -(-B + B') := by abel
  rw [this]; exact T.Λ.neg_mem he

theorem lift_mem {m : ℕ} {b : T.TorsionQuotient m → T.M}
    (hb : ∀ x, ∃ hb : b x ∈ T.TorsionPreimageSubgroup m, (QuotientAddGroup.mk (⟨b x, hb⟩ : T.TorsionPreimageSubgroup m) : T.TorsionQuotient m) = x)
    (x : T.TorsionQuotient m) : b x ∈ T.TorsionPreimageSubgroup m := (hb x).1

theorem lift_of {m : ℕ} {b : T.TorsionQuotient m → T.M}
    (hb : ∀ x, ∃ hb : b x ∈ T.TorsionPreimageSubgroup m, (QuotientAddGroup.mk (⟨b x, hb⟩ : T.TorsionPreimageSubgroup m) : T.TorsionQuotient m) = x)
    {B : T.M} (hB : B ∈ T.TorsionPreimageSubgroup m) :
    b (QuotientAddGroup.mk (⟨B, hB⟩ : T.TorsionPreimageSubgroup m)) - B ∈ T.Λ := by
  obtain ⟨h1, h2⟩ := hb (QuotientAddGroup.mk (⟨B, hB⟩ : T.TorsionPreimageSubgroup m))
  exact lift_sub b hb h1 hB h2

theorem lift_inj {m : ℕ} {b : T.TorsionQuotient m → T.M}
    (hb : ∀ x, ∃ hb : b x ∈ T.TorsionPreimageSubgroup m, (QuotientAddGroup.mk (⟨b x, hb⟩ : T.TorsionPreimageSubgroup m) : T.TorsionQuotient m) = x)
    {x x' : T.TorsionQuotient m} (h : b x - b x' ∈ T.Λ) : x = x' := by
  obtain ⟨h1, e1⟩ := hb x
  obtain ⟨h2, e2⟩ := hb x'
  rw [← e1, ← e2, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
  have : -b x + b x' = -(b x - b x') := by abel
  show -b x + b x' ∈ T.Λ
  rw [this]; exact T.Λ.neg_mem h

theorem lift_add {m : ℕ} {b : T.TorsionQuotient m → T.M}
    (hb : ∀ x, ∃ hb : b x ∈ T.TorsionPreimageSubgroup m, (QuotientAddGroup.mk (⟨b x, hb⟩ : T.TorsionPreimageSubgroup m) : T.TorsionQuotient m) = x)
    (x x' : T.TorsionQuotient m) : b (x + x') - (b x + b x') ∈ T.Λ := by
  obtain ⟨h1, e1⟩ := hb x
  obtain ⟨h2, e2⟩ := hb x'
  have hs : b x + b x' ∈ T.TorsionPreimageSubgroup m := (T.TorsionPreimageSubgroup m).add_mem h1 h2
  have : x + x' = QuotientAddGroup.mk (⟨b x + b x', hs⟩ : T.TorsionPreimageSubgroup m) := by
    calc x + x' = (QuotientAddGroup.mk (⟨b x, h1⟩ : T.TorsionPreimageSubgroup m) : T.TorsionQuotient m) +
          QuotientAddGroup.mk (⟨b x', h2⟩ : T.TorsionPreimageSubgroup m) := by rw [e1, e2]
      _ = _ := rfl
  have h := lift_of hb hs
  rw [← this] at h
  exact h

theorem pairing_ee_eq_of_sub_mem_lattice_left {n : ℕ} (hE : E2 T n) {A A' D : T.M} (hA : A ∈ T.TorsionPreimageSubgroup n) (hA' : A' ∈ T.TorsionPreimageSubgroup n)
    (hD : D ∈ T.TorsionPreimageSubgroup n) (h : A - A' ∈ T.Λ) : T.ee n A D = T.ee n A' D := by
  have e : A = A' + (A - A') := by abel
  rw [e, (hE.1 A' (A - A') D hA' (mem_torsion_of_mem_lattice₂ h) hD).1, (hE.2.1 D (A - A') hD h).2, mul_one]

theorem pairing_ee_eq_of_sub_mem_lattice_right {n : ℕ} (hE : E2 T n) {A A' D : T.M} (hA : A ∈ T.TorsionPreimageSubgroup n) (hA' : A' ∈ T.TorsionPreimageSubgroup n)
    (hD : D ∈ T.TorsionPreimageSubgroup n) (h : A - A' ∈ T.Λ) : T.ee n D A = T.ee n D A' := by
  have e : A = A' + (A - A') := by abel
  rw [e, (hE.1 A' (A - A') D hA' (mem_torsion_of_mem_lattice₂ h) hD).2, (hE.2.1 D (A - A') hD h).1, mul_one]

theorem orth {m : ℕ} (hE : E2 T m) [Fintype (T.TorsionQuotient m)] {b : T.TorsionQuotient m → T.M}
    (hb : ∀ x, ∃ hb : b x ∈ T.TorsionPreimageSubgroup m, (QuotientAddGroup.mk (⟨b x, hb⟩ : T.TorsionPreimageSubgroup m) : T.TorsionQuotient m) = x)
    {D : T.M} (hD : D ∈ T.TorsionPreimageSubgroup m) :
    ∑ z, T.ee m (b z) D = if D ∈ T.Λ then (Fintype.card (T.TorsionQuotient m) : Ω) else 0 := by
  split_ifs with hDl
  · rw [Finset.sum_congr rfl (fun z _ => (hE.2.1 (b z) D (lift_mem hb z) hDl).1)]
    simp
  · have hmul : ∀ z z', T.ee m (b (z + z')) D = T.ee m (b z) D * T.ee m (b z') D := by
      intro z z'
      rw [pairing_ee_eq_of_sub_mem_lattice_left hE (lift_mem hb _) ((T.TorsionPreimageSubgroup m).add_mem (lift_mem hb z) (lift_mem hb z')) hD
        (lift_add hb z z'), (hE.1 _ _ _ (lift_mem hb z) (lift_mem hb z') hD).1]
    obtain ⟨B, hB, hne⟩ : ∃ B ∈ T.TorsionPreimageSubgroup m, T.ee m D B ≠ 1 := by
      by_contra hc; push Not at hc; exact hDl (hE.2.2.2.2.2.2.1 D hD hc)
    set z0 : T.TorsionQuotient m := QuotientAddGroup.mk (⟨B, hB⟩ : T.TorsionPreimageSubgroup m)
    have hz0 : T.ee m (b z0) D ≠ 1 := by
      rw [pairing_ee_eq_of_sub_mem_lattice_left hE (lift_mem hb z0) hB hD (lift_of hb hB)]
      intro h1; apply hne
      have := pairing_ee_mul_swap_eq_one hE hD hB; rw [h1, mul_one] at this; exact this
    have hs : ∑ z, T.ee m (b z) D = T.ee m (b z0) D * ∑ z, T.ee m (b z) D := by
      calc ∑ z, T.ee m (b z) D = ∑ z, T.ee m (b (Equiv.addLeft z0 z)) D :=
            (Equiv.sum_comp (Equiv.addLeft z0) (fun z => T.ee m (b z) D)).symm
        _ = ∑ z, T.ee m (b z0) D * T.ee m (b z) D :=
            Finset.sum_congr rfl (fun z _ => hmul z0 z)
        _ = _ := (Finset.mul_sum _ _ _).symm
    have h2 : (1 - T.ee m (b z0) D) * ∑ z, T.ee m (b z) D = 0 := by
      rw [sub_mul, one_mul, ← hs, sub_self]
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact absurd (sub_eq_zero.1 h3).symm hz0
    · exact h3

end PadicSections.G.WeilPairingOrthogonality
