import Gln.AnabelianGeometry.Foundations.RepresentationTheory.FiniteLevel.LocalSubrings
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

variable {p : ℕ} [Fact p.Prime]

section
variable {HH : Type} [Group HH] [TopologicalSpace HH] [IsTopologicalGroup HH] [CompactSpace HH]

theorem exists_subset_of_iInter_subset_isOpen (S : ℕ → Set HH) (hS : ∀ n, IsClosed (S n)) (hm : ∀ n, S (n + 1) ⊆ S n)
    (V : Set HH) (hV : IsOpen V) (hSV : (⋂ n, S n) ⊆ V) : ∃ n, S n ⊆ V := by
  have hd : Directed (· ⊇ ·) (fun n => S n ∩ Vᶜ) := by
    have hanti : Antitone S := antitone_nat_of_succ_le hm
    intro a b
    refine ⟨max a b, Set.inter_subset_inter_left _ (hanti (le_max_left a b)),
      Set.inter_subset_inter_left _ (hanti (le_max_right a b))⟩
  obtain ⟨n, hn⟩ := (isCompact_univ (X := HH)).elim_directed_family_closed (fun n => S n ∩ Vᶜ)
    (fun n => (hS n).inter hV.isClosed_compl) (by
      refine Set.disjoint_iff_inter_eq_empty.2 ?_
      ext x
      simp only [Set.mem_inter_iff, Set.mem_univ, true_and, Set.mem_iInter, Set.mem_compl_iff,
        Set.mem_empty_iff_false, iff_false, not_forall]
      by_contra h
      push Not at h
      exact (h 0).2 (hSV (Set.mem_iInter.mpr fun n => (h n).1))) hd
  refine ⟨n, fun x hx => ?_⟩
  by_contra hc
  have : x ∈ Set.univ ∩ (S n ∩ Vᶜ) := ⟨trivial, hx, hc⟩
  rw [hn.inter_eq] at this
  exact this

theorem exists_dvd_pow_mem_open_normal_subgroup (U : Subgroup HH) [U.Normal] (hU : IsOpen (U : Set HH)) (c : ℕ)
    (h : HH) : ∃ N, c ≤ N ∧ c ∣ N ∧ h ^ N ∈ U := by
  have := Subgroup.quotient_finite_of_isOpen U hU
  have hi : U.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  refine ⟨U.index * c, ?_, dvd_mul_left _ _, ?_⟩
  · exact le_mul_of_one_le_left (Nat.zero_le _) (Nat.one_le_iff_ne_zero.mpr hi)
  · rw [pow_mul]; exact U.pow_mem (U.pow_index_mem h) c

end

section
variable {R : Subring (PadicAlgCl p)} {m : ℕ}

def IsCongruentOneModPow (K : ℕ) (A : Matrix (Fin m) (Fin m) R) : Prop :=
  ∃ M : Matrix (Fin m) (Fin m) R, A - 1 = (p : R) ^ K • M

theorem isCongruentOneModPow_iff (K : ℕ) (A : Matrix (Fin m) (Fin m) R) :
    IsCongruentOneModPow (p := p) K A ↔ ∀ i j, (p : R) ^ K ∣ (A - 1) i j := by
  constructor
  · rintro ⟨M, hM⟩ i j
    rw [hM]; exact ⟨M i j, by simp [smul_eq_mul]⟩
  · intro h
    choose M hM using h
    exact ⟨Matrix.of M, by ext i j; simp [hM i j, smul_eq_mul]⟩

theorem isCongruentOneModPow_mul (K : ℕ) (A B : Matrix (Fin m) (Fin m) R) (hA : IsCongruentOneModPow (p := p) K A)
    (hB : IsCongruentOneModPow (p := p) K B) : IsCongruentOneModPow (p := p) K (A * B) := by
  obtain ⟨M, hM⟩ := hA
  obtain ⟨M', hM'⟩ := hB
  have hA' : A = 1 + (p : R) ^ K • M := by rw [← hM]; abel
  have hB' : B = 1 + (p : R) ^ K • M' := by rw [← hM']; abel
  refine ⟨M + M' + (p : R) ^ K • (M * M'), ?_⟩
  rw [hA', hB']
  simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul]
  abel

def RepCongruenceSubgroup {HH : Type} [Group HH] (f : HH →* Matrix (Fin m) (Fin m) R) (K : ℕ) : Subgroup HH where
  carrier := {h | IsCongruentOneModPow (p := p) K (f h)}
  one_mem' := ⟨0, by simp⟩
  mul_mem' {a b} ha hb := by
    show IsCongruentOneModPow K (f (a * b))
    rw [map_mul]; exact isCongruentOneModPow_mul K _ _ ha hb
  inv_mem' {a} ha := by
    obtain ⟨M, hM⟩ := ha
    refine ⟨-(f a⁻¹ * M), ?_⟩
    have h1 : f a⁻¹ * f a = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    have hA : f a = 1 + (p : R) ^ K • M := by rw [← hM]; abel
    have : f a⁻¹ * (1 + (p : R) ^ K • M) = 1 := by rw [← hA, h1]
    rw [mul_add, mul_one, Matrix.mul_smul] at this
    rw [smul_neg, ← this]; abel

instance RepCongruenceSubgroup_normal {HH : Type} [Group HH] (f : HH →* Matrix (Fin m) (Fin m) R) (K : ℕ) :
    (RepCongruenceSubgroup (p := p) f K).Normal where
  conj_mem a ha g := by
    obtain ⟨M, hM⟩ := ha
    refine ⟨f g * M * f g⁻¹, ?_⟩
    show f (g * a * g⁻¹) - 1 = _
    have hA : f a = 1 + (p : R) ^ K • M := by rw [← hM]; abel
    have h1 : f g * f g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    rw [map_mul, map_mul, hA, mul_add, mul_one, add_mul, h1, Matrix.mul_smul, Matrix.smul_mul]
    abel

end

section
variable {R : Subring (PadicAlgCl p)} {m : ℕ} {HH : Type} [Group HH] [TopologicalSpace HH]

theorem cong_set (f : HH → Matrix (Fin m) (Fin m) R) (K : ℕ) :
    {h | IsCongruentOneModPow (p := p) K (f h)} =
      ⋂ i, ⋂ j, (fun h => f h i j - (1 : Matrix (Fin m) (Fin m) R) i j) ⁻¹' {x : R | (p : R) ^ K ∣ x} := by
  ext h
  simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, isCongruentOneModPow_iff, Matrix.sub_apply]

theorem isOpen_setOf_isCongruentOneModPow (hR : IsLocalIntegralPadicSubring R) (f : HH → Matrix (Fin m) (Fin m) R)
    (hf : ∀ i j, Continuous fun h => f h i j) (K : ℕ) : IsOpen {h | IsCongruentOneModPow (p := p) K (f h)} := by
  rw [cong_set]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    (isOpen_setOf_p_pow_dvd hR K).preimage ((hf i j).sub continuous_const)

theorem cong_closed (hR : IsLocalIntegralPadicSubring R) (f : HH → Matrix (Fin m) (Fin m) R)
    (hf : ∀ i j, Continuous fun h => f h i j) (K : ℕ) : IsClosed {h | IsCongruentOneModPow (p := p) K (f h)} := by
  rw [cong_set]
  exact isClosed_iInter fun i => isClosed_iInter fun j =>
    (isClosed_setOf_p_pow_dvd hR K).preimage ((hf i j).sub continuous_const)

end

open Pointwise in
theorem exists_congruence_level_approximation {Rk R0 : Subring (PadicAlgCl p)} (hk : IsLocalIntegralPadicSubring Rk) (h0 : IsLocalIntegralPadicSubring R0)
    {HH : Type} [Group HH] [TopologicalSpace HH] [IsTopologicalGroup HH] [CompactSpace HH] {r : ℕ}
    (rt : HH →* Matrix (Fin r) (Fin r) Rk) (pi : HH →* Matrix (Fin 2) (Fin 2) R0) {G : Type}
    (chs : G → HH → Rk) (hrt : ∀ i j, Continuous fun h => rt h i j)
    (hpi : ∀ i j, Continuous fun h => pi h i j) (hch : ∀ g, Continuous (chs g)) (κ : ℕ) :
    ∃ κ', ∀ h, IsCongruentOneModPow (p := p) κ' (pi h) → (∀ g, chs g h = 1) →
      ∃ h', pi h' = 1 ∧ (∀ g, chs g h' = 1) ∧ ∃ M, rt h - rt h' = (p : Rk) ^ κ • M := by
  let K' : Set HH := {h | pi h = 1 ∧ ∀ g, chs g h = 1}
  let S : ℕ → Set HH := fun n => {h | IsCongruentOneModPow (p := p) n (pi h)} ∩ ⋂ g, {h | chs g h = 1}
  have hS : ∀ n, IsClosed (S n) := fun n =>
    (cong_closed h0 (fun h => pi h) hpi n).inter
      (isClosed_iInter fun g => isClosed_eq (hch g) continuous_const)
  have hm : ∀ n, S (n + 1) ⊆ S n := by
    rintro n h ⟨⟨M, hM⟩, h2⟩
    exact ⟨⟨(p : R0) • M, by rw [hM, smul_smul, pow_succ]⟩, h2⟩
  let V : Set HH := K' * (RepCongruenceSubgroup (p := p) rt κ : Set HH)
  have hV : IsOpen V := IsOpen.mul_left (isOpen_setOf_isCongruentOneModPow hk (fun h => rt h) hrt κ)
  have hSV : (⋂ n, S n) ⊆ V := by
    intro h hh
    rw [Set.mem_iInter] at hh
    have hpi1 : pi h = 1 := by
      refine Matrix.ext fun i j => ?_
      have := eq_zero_of_forall_p_pow_dvd_localIntegral h0 ((pi h - 1) i j) fun n =>
        (isCongruentOneModPow_iff n (pi h)).1 (hh n).1 i j
      rw [Matrix.sub_apply] at this
      exact sub_eq_zero.mp this
    refine ⟨h, ⟨hpi1, fun g => Set.mem_iInter.mp (hh 0).2 g⟩, 1, (RepCongruenceSubgroup (p := p) rt κ).one_mem, mul_one h⟩
  obtain ⟨n, hn⟩ := exists_subset_of_iInter_subset_isOpen S hS hm V hV hSV
  refine ⟨n, fun h hc hg => ?_⟩
  obtain ⟨h', ⟨hp', hg'⟩, u, ⟨M, hM⟩, rfl⟩ := hn ⟨hc, Set.mem_iInter.mpr hg⟩
  refine ⟨h', hp', hg', rt h' * M, ?_⟩
  rw [map_mul, ← Matrix.mul_smul, ← hM, mul_sub, mul_one]

end Hzk
end G
end PadicSections
