import Gln.AutomorphicForms.UnramifiedPlaces.BasedRings.Defs
set_option autoImplicit false
open Filter Topology
open scoped Classical
noncomputable section
namespace UnramifiedPlaces.BasedRingRigidity
open ChamberAlternants N.BasedRingsWithPoints.PointedBasedRing
variable {n : ℕ}
namespace P
def Need (Λ : Set (WeightLattice n)) (μ : WeightLattice n) (K : Finset (Fin n)) (b : Fin n) (r : ℕ) : Prop := ∀ β : WeightLattice n, (∀ i ∉ K, β i = 0) → (∀ i, |β i| ≤ r) →
  (∑ i, β i = -1 → μ + β ∈ Λ ∧ ∀ i ∉ K, μ + (β + e1 i) ∈ Λ) ∧ (∑ i, β i = 0 → μ + (β + e1 b) ∈ Λ)
theorem gap (d : Fin n → ℤ) {B : ℤ} (h : 1 ≤ B) : ∃ m ≤ n, ∀ i, d i ≤ B ^ (m + 1) ∨ B ^ (m + 2) < d i := by
  by_contra! k
  choose f a b using fun m : Fin (n + 1) => k m m.is_le
  have : ∀ x y, f x = f y → x ≤ y := fun x y e => not_lt.1 fun l => (a x).not_ge (e ▸ (b y).trans (pow_le_pow_right₀ h (by omega)))
  simpa using Fintype.card_le_of_injective f fun x y e => (this x y e).antisymm (this y x e.symm)
theorem low {v : WeightLattice n} {C : ℤ} (p : 0 ≤ C) (s : 2 * ∑ i, v i ≤ n) {i : Fin n} (h : n * C + n < v i) : ∃ j, v j ≤ -C := by
  by_contra! k
  have := Finset.single_le_sum (f := fun j => v j + C) (fun j _ => by linarith [k j]) (Finset.mem_univ i)
  simp [Finset.sum_add_distrib] at this; linarith
theorem sq_add (v θ : WeightLattice n) : ∑ i, (v + θ) i ^ 2 = ∑ i, v i ^ 2 + 2 * ∑ i, v i * θ i + ∑ i, θ i ^ 2 := by simp only [Pi.add_apply, add_sq, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
variable {Λ : Set (WeightLattice n)} {σ : CoordinatePermutations n} {r : ℕ} (T : ∀ a ∈ Λ, a + 1 ∈ Λ ∧ a - 1 ∈ Λ) (loc : ∀ K a b μ, a ∈ K → b ∉ K → bx μ (r + 2) ⊆ DeepChamber σ r → Need Λ μ K b r → μ ∈ Λ)
include T loc
theorem grow : ∃ R : ℕ, ∀ z (S : ℕ), bx z R ⊆ Λ → bx z (S + (r + 2)) ⊆ DeepChamber σ r → ∀ v : WeightLattice n, ∑ i, v i ^ 2 ≤ S ^ 2 → z + v ∈ Λ := by
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = n * r + n * (r + 1) ^ 2 + 1 := ⟨_, rfl⟩
  have B1 : (1 : ℤ) ≤ B := by omega
  refine ⟨n * B ^ (n + 2) + n, fun z S h0 h1 v => ?_⟩
  induction hk : (∑ i, v i ^ 2).toNat using Nat.strong_induction_on generalizing v with | _ k ih =>
  intro hv
  have ih : ∀ θ : WeightLattice n, 2 * ∑ i, v i * θ i + ∑ i, θ i ^ 2 < 0 → z + v + θ ∈ Λ := fun θ l => by
    have := sq_add v θ
    have : 0 ≤ ∑ i, (v + θ) i ^ 2 := by positivity
    exact add_assoc z v θ ▸ ih _ (by omega) _ rfl (by omega)
  by_cases c1 : n < 2 * ∑ i, v i
  · simpa using (T _ (ih (-1) (by simp; omega))).1
  by_cases c2 : n < 2 * ∑ i, (-v) i
  · simpa using (T _ (ih 1 (by simp at c2 ⊢; omega))).2
  refine by_contra fun c3 => c3 (h0 fun i => not_lt.1 fun c4 => c3 ?_)
  obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ v ⟨i, Finset.mem_univ i⟩
  obtain ⟨m, l, hm⟩ := gap (fun i => v a - v i) B1
  have C0 : (0 : ℤ) < B ^ (n + 2) := by positivity
  have n1 : (B : ℤ) ^ (n + 2) ≤ n * B ^ (n + 2) := le_mul_of_one_le_left C0.le (by have := i.pos; omega)
  obtain ⟨hi, b, hb⟩ : B ^ (n + 2) ≤ v a ∧ ∃ b, v b ≤ -B ^ (n + 2) := by
    simp only [Pi.add_apply, add_sub_cancel_left, lt_abs] at c4; push_cast at c4
    rcases c4 with c | c
    · exact ⟨by linarith [ha i (Finset.mem_univ _)], low C0.le (not_lt.1 c1) c⟩
    · obtain ⟨j, e⟩ := low C0.le (not_lt.1 c2) c
      exact ⟨(neg_le_neg_iff.1 e).trans (ha j (Finset.mem_univ _)), i, by linarith⟩
  have l1 : (B : ℤ) ^ (m + 2) ≤ B ^ (n + 2) := pow_le_pow_right₀ B1 (by omega)
  have l2 : (B : ℤ) ^ (m + 1) ≤ B ^ (m + 2) := pow_le_pow_right₀ B1 (by omega)
  have l3 : (1 : ℤ) ≤ B ^ (m + 1) := one_le_pow₀ B1
  refine loc {i | v a - v i ≤ B ^ (m + 1)} a b _ (by simp) (by simp; linarith) (fun x y => h1 fun j => ?_) fun β s t => ?_
  · have := abs_le_of_sq_le_sq' ((Finset.single_le_sum (f := fun i => v i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans hv) (by positivity)
    have := y j
    simp only [Pi.add_apply, abs_le] at *; omega
  have k1 : ∑ i, (v i - v a) * β i ≤ n * (B ^ (m + 1) * r) := (Finset.sum_le_card_nsmul _ _ ((B : ℤ) ^ (m + 1) * r) fun i _ => by
    by_cases e : v a - v i ≤ B ^ (m + 1)
    · refine (le_abs_self _).trans ((abs_mul _ _).trans_le (mul_le_mul (abs_le.2 ⟨by linarith, by linarith [ha i (Finset.mem_univ _)]⟩) (t i) (abs_nonneg _) (by linarith)))
    · rw [s i (by simpa using e), mul_zero]; positivity).trans_eq (by simp)
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum] at k1
  have k2 : ∀ θ : WeightLattice n, (∀ i, |θ i| ≤ r + 1) → ∑ i, v i * θ i ≤ n * (B ^ (m + 1) * r) - B ^ (m + 2) → z + v + θ ∈ Λ := fun θ x y => ih θ (by
    have := Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => sq_le_sq' (abs_le.1 (x i)).1 (abs_le.1 (x i)).2
    have w : (0 : ℤ) ≤ n * (r + 1) ^ 2 := by positivity
    rw [pow_succ _ (m + 1)] at y; nth_rw 3 [hB] at y
    simp only [Finset.card_fin, nsmul_eq_mul] at this; push_cast at y
    nlinarith)
  have k3 : ∀ j, ∑ i, v i * β i + v j ≤ n * (B ^ (m + 1) * r) - B ^ (m + 2) → z + v + (β + e1 j) ∈ Λ := fun j y => k2 _ (fun i => by
    have := t i; simp only [e1, Pi.add_apply, Pi.single_apply, abs_le] at *; split_ifs <;> omega) (by simpa [e1, mul_add, Finset.sum_add_distrib, Pi.single_apply] using y)
  refine ⟨fun e => ⟨k2 β (fun i => by linarith [t i]) (by rw [e] at k1; linarith), fun j y => k3 j ?_⟩, fun e => k3 b (by rw [e] at k1; linarith)⟩
  have := (hm j).resolve_left (by simpa using y)
  rw [e] at k1; linarith
theorem geo (big : ∀ (r : ℕ) (g : ℤ), ∃ z, bx z r ⊆ Λ ∩ DeepChamber σ g) : ∃ g, DeepChamber σ g ⊆ Λ := by
  obtain ⟨R, h⟩ := grow T loc
  obtain ⟨S, hS⟩ : ∃ S, S = n * (R + 1) := ⟨_, rfl⟩
  obtain ⟨z, k⟩ := big R (2 * S + 3 * r + 4)
  have z0 : ∀ z : WeightLattice n, z ∈ bx z R := fun z i => by simp
  refine ⟨2 * S + 3 * r + 4, fun y m => ?_⟩
  replace k := And.intro (k (z0 z)).2 fun a (b : a ∈ _) => (k b).1
  induction hk : ∑ i, (y i - z i).natAbs using Nat.strong_induction_on generalizing z with | _ d ih =>
  by_cases e : y = z
  · exact k.2 _ (e ▸ z0 y)
  obtain ⟨i, e⟩ := Function.ne_iff.1 e
  refine ih _ ?_ (fun i => if z i < y i then z i + 1 else if y i < z i then z i - 1 else z i) ⟨fun i j l => ?_, fun a b => ?_⟩ rfl
  · exact hk ▸ Finset.sum_lt_sum (fun i _ => by split_ifs <;> omega) ⟨i, Finset.mem_univ _, by split_ifs <;> omega⟩
  · have := k.1 i j l; have := m i j l
    beta_reduce; split_ifs <;> omega
  · refine add_sub_cancel z a ▸ h z S k.2 (fun a b i j l => ?_) (a - z) ((Finset.sum_le_card_nsmul _ _ ((R + 1 : ℤ) ^ 2) fun i _ => sq_le_sq' ?_ ?_).trans ?_)
    · have := k.1 i j l; have := b (σ i); have := b (σ j)
      simp only [abs_le] at *; omega
    iterate 2 have := b i; simp only [abs_le, Pi.sub_apply] at *; split_ifs at this <;> omega
    · rw [hS, Finset.card_fin, nsmul_eq_mul]; push_cast; rw [mul_pow]; gcongr; exact Int.le_self_sq _
end P
end UnramifiedPlaces.BasedRingRigidity
