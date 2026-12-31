import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.ChartLinearAlgebra.Statements

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.ChartLinearAlgebra
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments Matrix
noncomputable section

def bv {p : ℕ} [Fact p.Prime] {h : ℕ} (z : Lat p (Fin h)) (i0 : Fin h) (ui : ℤ_[p]) (k : Fin h) :
    Fin h → ℤ_[p] :=
  fun j => if k = i0 then (if j = i0 then ui else 0) else
    (if j = k then 1 else 0) - (if j = i0 then z k * ui else 0)

def bS {p : ℕ} [Fact p.Prime] {h : ℕ} (z : Lat p (Fin h)) (i0 : Fin h) :
    Matrix (Fin h) (Fin h) ℤ_[p] :=
  fun j m => if m = i0 then z j else (if j = m then 1 else 0)

def Good {p : ℕ} [Fact p.Prime] {h : ℕ} (Ω : Matrix (Fin h) (Fin h) ℤ_[p]) (z : Lat p (Fin h))
    (a : Fin h → ℤ_[p]) : Prop :=
  ¬ ∃ c : ℤ_[p], ∀ j, ‖(Ω *ᵥ a) j - c * z j‖ < 1

variable {p : ℕ} [hp : Fact p.Prime] {h : ℕ} {z : Lat p (Fin h)} {i0 : Fin h} {ui : ℤ_[p]}

lemma padicInt_norm_sub_le_max₂ (a b : ℤ_[p]) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg, ← norm_neg b]; exact IsUltrametricDist.norm_add_le_max _ _

lemma bv_self_dotProduct (hu : ui * z i0 = 1) : bv z i0 ui i0 ⬝ᵥ z = 1 := by
  simp [bv, dotProduct, ite_mul, hu]

lemma bv_dotProduct_of_ne {k : Fin h} (hk : k ≠ i0) (w : Lat p (Fin h)) :
    bv z i0 ui k ⬝ᵥ w = w k - z k * ui * w i0 := by
  simp [bv, hk, dotProduct, sub_mul, ite_mul, Finset.sum_sub_distrib]

lemma bv_dotProduct_eq_zero (hu : ui * z i0 = 1) {k : Fin h} (hk : k ≠ i0) : bv z i0 ui k ⬝ᵥ z = 0 := by
  rw [bv_dotProduct_of_ne hk, mul_assoc, hu, mul_one, sub_self]

lemma bv_apply_of_ne {k k' : Fin h} (hk : k ≠ i0) (hk' : k' ≠ i0) :
    bv z i0 ui k k' = if k' = k then 1 else 0 := by
  simp [bv, hk, hk']

lemma adapted_forms_mul_inverse_eq_one (hu : ui * z i0 = 1) : Matrix.of (bv z i0 ui) * bS z i0 = 1 := by
  ext k m
  simp only [Matrix.mul_apply, Matrix.of_apply, bS, Matrix.one_apply, bv]
  by_cases hk : k = i0 <;> by_cases hm : m = i0
  · subst hk; subst hm; simp [ite_mul, hu]
  · subst hk; simp [hm, ite_mul, Ne.symm hm]
  · subst hm; simp [hk, sub_mul, ite_mul, Finset.sum_sub_distrib, mul_assoc, hu]
  · simp [hk, hm, sub_mul, ite_mul, mul_ite, Finset.sum_sub_distrib, Ne.symm hm, eq_comm]

lemma form_le (l : Lat p (Fin h) →ₗ[ℤ_[p]] ℤ_[p]) (hu : ui * z i0 = 1) (hl : l z = 0)
    (w : Lat p (Fin h)) : ‖l w‖ = 0 ∨ ∃ k, k ≠ i0 ∧ ‖l w‖ ≤ ‖bv z i0 ui k ⬝ᵥ w‖ := by
  obtain ⟨d, hd⟩ : ∃ d : Lat p (Fin h), d = w - (ui * w i0) • z := ⟨_, rfl⟩
  have hlw : l w = l d := by rw [hd, map_sub, map_smul, hl, smul_zero, sub_zero]
  rw [hlw, LinearMap.pi_apply_eq_sum_univ]
  obtain ⟨k, -, hk⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
    (Finset.univ_nonempty_iff.mpr ⟨i0⟩) (fun k => d k • l fun j => if k = j then 1 else 0)
  have hk' : ‖∑ k, d k • l fun j => if k = j then 1 else 0‖ ≤ ‖d k‖ := by
    refine hk.trans ?_
    rw [smul_eq_mul, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)
  by_cases hki : k = i0
  · left
    have : d k = 0 := by
      rw [hd, hki, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (-(w i0)) * hu
    rw [this, norm_zero] at hk'
    exact le_antisymm hk' (norm_nonneg _)
  · right
    refine ⟨k, hki, hk'.trans (le_of_eq ?_)⟩
    rw [bv_dotProduct_of_ne hki, hd, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring_nf

lemma good_sol (hu : ui * z i0 = 1) (Ω : Matrix (Fin h) (Fin h) ℤ_[p]) (a : Fin h → ℤ_[p])
    (hg : Good Ω z a) : ∃ l' : Fin h → ℤ_[p], l' ⬝ᵥ z = 1 ∧ l' ⬝ᵥ (Ω *ᵥ a) = 0 := by
  obtain ⟨v, hv⟩ : ∃ v, v = Ω *ᵥ a := ⟨_, rfl⟩
  rw [← hv]
  obtain ⟨m, hm⟩ : ∃ m, ¬ ‖v m - (v i0 * ui) * z m‖ < 1 := by
    by_contra hc
    push Not at hc
    exact hg ⟨_, hv ▸ hc⟩
  have hm1 : ‖v m - v i0 * ui * z m‖ = 1 := le_antisymm (PadicInt.norm_le_one _) (not_lt.mp hm)
  obtain ⟨D, hD⟩ := PadicInt.isUnit_iff.mpr hm1
  have hDD : ((D⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * (v m - v i0 * ui * z m) = 1 := by
    rw [← hD]; exact Units.inv_mul D
  have hmi0 : m ≠ i0 := by
    intro hmi
    rw [hmi] at hm1
    have e0 : v i0 - v i0 * ui * z i0 = 0 := by linear_combination (-(v i0)) * hu
    rw [e0, norm_zero] at hm1
    exact zero_ne_one hm1
  refine ⟨fun j => (if j = i0 then (1 - (-(v i0 * ui) * ((D⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) * z m) * ui else 0) +
    (if j = m then -(v i0 * ui) * ((D⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) else 0), ?_, ?_⟩
  · simp only [dotProduct, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    linear_combination (1 - (-(v i0 * ui) * ((D⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) * z m) * hu
  · simp only [dotProduct, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    linear_combination (-(v i0 * ui)) * hDD

lemma good_add (Ω : Matrix (Fin h) (Fin h) ℤ_[p]) (a b : Fin h → ℤ_[p]) (ha : Good Ω z a)
    (hb : ¬ Good Ω z b) : Good Ω z (a + b) ∧ Good Ω z (b + a) := by
  obtain ⟨c', hc'⟩ := not_not.mp hb
  have key : ∀ c : ℤ_[p], ¬ ∀ j, ‖(Ω *ᵥ (a + b)) j - c * z j‖ < 1 := by
    intro c hc
    apply ha ⟨c - c', fun j => ?_⟩
    have e : (Ω *ᵥ a) j - (c - c') * z j =
        ((Ω *ᵥ (a + b)) j - c * z j) - ((Ω *ᵥ b) j - c' * z j) := by
      rw [mulVec_add, Pi.add_apply]; ring
    rw [e]
    exact lt_of_le_of_lt (padicInt_norm_sub_le_max₂ _ _) (max_lt (hc j) (hc' j))
  refine ⟨fun ⟨c, hc⟩ => key c hc, fun ⟨c, hc⟩ => key c ?_⟩
  rwa [add_comm] at hc

lemma small_of (Ω : Matrix (Fin h) (Fin h) ℤ_[p]) (hΩ : IsUnit Ω.det) (x : Fin h → ℤ_[p])
    (hx : ∀ j, ‖(Ω *ᵥ x) j‖ < 1) (j : Fin h) : ‖x j‖ < 1 := by
  have e : x = Ω⁻¹ *ᵥ (Ω *ᵥ x) := by rw [mulVec_mulVec, nonsing_inv_mul Ω hΩ, one_mulVec]
  rw [e]
  obtain ⟨k, -, hk⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
    (Finset.univ_nonempty_iff.mpr ⟨j⟩) (fun k => Ω⁻¹ j k * (Ω *ᵥ x) k)
  calc ‖(Ω⁻¹ *ᵥ (Ω *ᵥ x)) j‖ = ‖∑ k, Ω⁻¹ j k * (Ω *ᵥ x) k‖ := rfl
    _ ≤ _ := hk
    _ ≤ ‖(Ω *ᵥ x) k‖ := by
        rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)
    _ < 1 := hx k

lemma not_two_bad (Ω : Matrix (Fin h) (Fin h) ℤ_[p]) (hΩ : IsUnit Ω.det) {k1 k2 : Fin h}
    (h12 : k1 ≠ k2) (h1 : k1 ≠ i0) (h2 : k2 ≠ i0) (b1 : ¬ Good Ω z (bv z i0 ui k1))
    (b2 : ¬ Good Ω z (bv z i0 ui k2)) : False := by
  obtain ⟨c, hc⟩ := not_not.mp b1
  obtain ⟨c', hc'⟩ := not_not.mp b2
  have small : ∀ (y : ℤ_[p]) (t : ℤ_[p]), ‖t‖ < 1 → ‖y * t‖ < 1 := fun y t ht => by
    rw [norm_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)) ht
  have hx : ∀ j, ‖(Ω *ᵥ (c' • bv z i0 ui k1 - c • bv z i0 ui k2)) j‖ < 1 := by
    intro j
    have e : (Ω *ᵥ (c' • bv z i0 ui k1 - c • bv z i0 ui k2)) j =
        c' * ((Ω *ᵥ bv z i0 ui k1) j - c * z j) - c * ((Ω *ᵥ bv z i0 ui k2) j - c' * z j) := by
      rw [mulVec_sub, mulVec_smul, mulVec_smul, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul]; ring
    rw [e]
    exact lt_of_le_of_lt (padicInt_norm_sub_le_max₂ _ _) (max_lt (small _ _ (hc j)) (small _ _ (hc' j)))
  have hk1 := small_of Ω hΩ _ hx k1
  have hk2 := small_of Ω hΩ _ hx k2
  rw [Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, bv_apply_of_ne h1 h1,
    bv_apply_of_ne h2 h1, if_pos rfl, if_neg h12, mul_one, mul_zero, sub_zero] at hk1
  rw [Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, bv_apply_of_ne h1 h2,
    bv_apply_of_ne h2 h2, if_pos rfl, if_neg (Ne.symm h12), mul_one, mul_zero, zero_sub, norm_neg] at hk2
  have hb1 : ∀ j, ‖(Ω *ᵥ bv z i0 ui k1) j‖ < 1 := fun j => by
    have e : (Ω *ᵥ bv z i0 ui k1) j = ((Ω *ᵥ bv z i0 ui k1) j - c * z j) + c * z j := by ring
    rw [e]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt (hc j) ?_)
    rw [norm_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)) hk2
  have := small_of Ω hΩ _ hb1 k1
  rw [bv_apply_of_ne h1 h1, if_pos rfl, norm_one] at this
  exact lt_irrefl _ this

lemma perm_ext {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) (i c : Fin n)
    (hS : ∀ j ∈ S, j ≠ i ∧ σ j ≠ c) : ∃ τ : Equiv.Perm (Fin n), τ i = c ∧ ∀ j ∈ S, τ j = σ j := by
  refine ⟨σ * Equiv.swap i (σ⁻¹ c), ?_, fun j hj => ?_⟩
  · simp [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  · obtain ⟨h1, h2⟩ := hS j hj
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1]
    intro h; apply h2; rw [h]; simp

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.ChartLinearAlgebra
