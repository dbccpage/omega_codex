import Gln.AutomorphicForms.UnramifiedPlaces.BasedRings.Walls.RootMultiples
set_option autoImplicit false
open Filter Topology MonoidAlgebra
open scoped Classical
noncomputable section
namespace UnramifiedPlaces.BasedRingRigidity
open ChamberAlternants N.BasedRingsWithPoints.PointedBasedRing
namespace Wall
variable {n : ℕ}
variable {p q : Fin n}
def sb (p q : Fin n) : WeightLaurentPolynomials n →+* WeightLaurentPolynomials n := mp (AddMonoidHom.mk' (fun a => -(a ∘ Equiv.swap p q)) fun _ _ => by ext; simp [add_comm])
theorem sb_tm_eq_tm_neg_comp_swap (a : WeightLattice n) : sb p q (tm a) = tm (-(a ∘ Equiv.swap p q)) := map_term_weightLattice _ _
theorem th (pq : p ≠ q) (θ : WeightLaurentPolynomials n →+ ℤ) (cl : ∀ κ, ¬DiffersByRootMultiple p q κ 0 → θ (tm κ) = 0) (ps : ∀ φ, sb p q φ = bar φ → 0 ≤ θ (φ * bar φ))
    (nx : ∀ φ, sb p q φ = bar φ → θ ((∑ i, tm (e1 i)) * φ * bar φ) ≤ n * θ (φ * bar φ)) {Y} (hY : Y = tm (e1 p) + tm (e1 q)) : θ (Y * bar Y) ≤ 4 * θ 1 := by
  have sY : sb p q Y = bar Y := by simp [hY, sb_tm_eq_tm_neg_comp_swap, unitVector_comp_swap, add_comm]
  have p1 := ps 1 (by simp)
  have p2 := ps Y sY
  have l := th0 pq cl hY
  rw [map_one, mul_one] at p1
  generalize θ (Y * bar Y) = Q, θ 1 = u at *
  by_contra z
  obtain ⟨L, hL⟩ : ∃ L : ℕ, n * (4 * u + Q) < L := exists_nat_gt _
  obtain ⟨S, ne, w, fq, f⟩ := exists_folner_set pq L
  obtain ⟨F, hF⟩ : ∃ F, F = ∑ c ∈ S, tm c := ⟨_, rfl⟩
  have k : ∀ e : WeightLattice n, e p = e q → ∀ x y z v v' : ℕ, θ (tm e * (x * Y + y * bar Y + z * (Y * Y * bar Y) + v + v' * (Y * bar Y)) * (F * bar F)) = (S.filter (· + e ∈ S)).card * (v * u + v' * Q) := fun e h x y z v v' => by
    rw [hF, map_sum, Finset.sum_mul_sum]
    simp only [map_sum, bar_monomial₂, Finset.mul_sum, Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c m => (Finset.sum_congr rfl fun d m' => ?_).trans ((Finset.sum_ite_eq S (c + e) fun _ => v * u + v' * Q).trans (by simp))
    rw [mul_right_comm, ← monomial_add_weight, ← monomial_add_weight, l _ (by simp [h, w c m, w d m']), ← add_assoc, add_comm e, if_congr add_neg_eq_zero rfl rfl]
  have y : tm (e1 p + e1 q) * bar Y = Y := by simp [hY, mul_add, ← monomial_add_weight, add_comm]
  have N := nx (F * (2 + Y)) (by
    simp only [hF, map_mul, map_add, map_sum, map_ofNat, sY, sb_tm_eq_tm_neg_comp_swap, bar_monomial₂]
    rw [Finset.sum_congr rfl fun c m => by rw [comp_swap_eq_of_wall (w c m)]])
  have mq : q ∈ Finset.univ.erase p := by simp [pq.symm]
  have cd := Finset.card_erase_add_one mq
  have cd' := Finset.card_erase_add_one (Finset.mem_univ p)
  have fj := Finset.card_nsmul_le_sum _ _ _ f
  have kA := fun e h => k e h 2 2 0 4 1
  have kB := k 0 rfl 4 0 1 0 2
  have kC := k (e1 p + e1 q) (by simp [e1, pq, pq.symm]) 0 0 0 0 2
  push_cast at kA kB kC
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p), ← Finset.add_sum_erase _ _ mq, ← add_assoc, ← hY, map_mul bar, map_add bar, map_ofNat,
    show ∀ T, (Y + T) * (F * (2 + Y)) * (bar F * (2 + bar Y)) = tm 0 * (4 * Y + 0 * bar Y + 1 * (Y * Y * bar Y) + 0 + 2 * (Y * bar Y)) * (F * bar F) + tm (e1 p + e1 q) * (0 * Y + 0 * bar Y + 0 * (Y * Y * bar Y) + 0 + 2 * (Y * bar Y)) * (F * bar F) +
      T * (2 * Y + 2 * bar Y + 0 * (Y * Y * bar Y) + 4 + 1 * (Y * bar Y)) * (F * bar F) from fun T => by rw [monomial_zero_weight]; linear_combination (-2 * Y * F * bar F) * y,
    show F * (2 + Y) * (bar F * (2 + bar Y)) = tm 0 * (2 * Y + 2 * bar Y + 0 * (Y * Y * bar Y) + 4 + 1 * (Y * bar Y)) * (F * bar F) by rw [monomial_zero_weight]; ring, map_add, map_add, kB, kC, kA 0 rfl, Finset.sum_mul, Finset.sum_mul, map_sum,
    Finset.sum_congr rfl fun j m => kA (e1 j) (by simp only [Finset.mem_erase] at m; simp [e1, m.1.symm, m.2.1.symm]), ← Finset.sum_mul] at N
  rw [← Finset.mul_sum, nsmul_eq_mul] at fj
  simp only [add_zero, Finset.filter_mem_eq_inter, Finset.inter_self, Finset.card_univ, Fintype.card_fin] at N cd'
  have s0 : (0 : ℤ) < S.card := by exact_mod_cast ne.card_pos
  have cn : (n : ℤ) = ((Finset.univ.erase p).erase q).card + 2 := by omega
  have a1 := mul_le_mul_of_nonneg_right fj (show 0 ≤ 4 * u + Q by omega)
  have a2 := mul_le_mul_of_nonneg_right fq p2
  have a3 := mul_le_mul_of_nonneg_left N (show (0 : ℤ) ≤ L + 1 by omega)
  have a4 : L * (2 * Q - 8 * u) + 2 * Q ≤ n * (4 * u + Q) := le_of_mul_le_mul_left (by rw [cn] at a3 ⊢; linarith) s0
  have := mul_le_mul_of_nonneg_left (show 1 ≤ 2 * Q - 8 * u by omega) (Nat.cast_nonneg (α := ℤ) L)
  omega
def LimitForm₅ (p q : Fin n) (b : WeightLattice n → ℤ) : WeightLaurentPolynomials n →+ WeightLaurentPolynomials n →+ ℤ := (AddMonoidHom.mul.compl₂ bar.toAddMonoidHom).compr₂ (co 0) + (AddMonoidHom.mul.compl₂ (sb p q).toAddMonoidHom).compr₂ (shA b 0)
variable {b : WeightLattice n → ℤ} {D : ℤ}
theorem limitForm_eq (f g) : LimitForm₅ p q b f g = co 0 (f * bar g) + shA b 0 (f * sb p q g) := rfl
theorem Qf_tm_tm_eq_ite_add (a c) : LimitForm₅ p q b (tm a) (tm c) = (if a = c then 1 else 0) + b (a - c ∘ Equiv.swap p q) := by simp [limitForm_eq, sb_tm_eq_tm_neg_comp_swap, ← monomial_add_weight, coeff_monomial_weight, add_neg_eq_zero, sub_eq_add_neg]
theorem ln (pq : p ≠ q) (a : WeightLattice n) (l l' : ℤ) : a + l • (e1 p - e1 q) - (a + l' • (e1 p - e1 q)) ∘ Equiv.swap p q = (a p - a q + l + l') • (e1 p - e1 q) := funext fun j => by
  by_cases x : j = p
  · simp [x, e1, pq, pq.symm]; ring
  · by_cases y : j = q
    · simp [y, e1, pq, pq.symm]; ring
    · simp [x, y, e1, Equiv.swap_apply_def]
theorem le2 (pq : p ≠ q) (cl : ∀ a c, ¬DiffersByRootMultiple p q a c → b (a - c ∘ Equiv.swap p q) = 0) (z : ∀ k, D ≤ k → b (k • (e1 p - e1 q)) = 0)
    (ps : ∀ f, 0 ≤ LimitForm₅ p q b f f) (nx : ∀ f, LimitForm₅ p q b ((∑ i, tm (e1 i)) * f) f ≤ n * LimitForm₅ p q b f f) (a : WeightLattice n) : b ((a p - a q) • (e1 p - e1 q)) ≤ 2 := by
  obtain ⟨K, hK⟩ : ∃ K : ℕ, D ≤ a p - a q + K := ⟨(D - (a p - a q)).natAbs, by omega⟩
  obtain ⟨f, hf⟩ : ∃ f, f = ∑ l ∈ Finset.range K, tm (a + (l : ℤ) • (e1 p - e1 q) - e1 q) := ⟨_, rfl⟩
  have hz : (tm (e1 p) - tm (e1 q)) * f = tm (a + (K : ℤ) • (e1 p - e1 q)) - tm (a + (0 : ℤ) • (e1 p - e1 q)) := by
    rw [hf, Finset.mul_sum]
    refine (Finset.sum_congr rfl fun l _ => ?_).trans (Finset.sum_range_sub (fun l : ℕ => tm (a + (l : ℤ) • (e1 p - e1 q))) K)
    rw [sub_mul, ← monomial_add_weight, ← monomial_add_weight]; congr 2 <;> push_cast <;> module
  obtain ⟨θ, hθ⟩ : ∃ θ : WeightLaurentPolynomials n →+ ℤ, ∀ x, θ x = co 0 (x * (f * bar f)) + shA b 0 (x * (f * sb p q f)) := ⟨(co 0).comp (.mulRight _) + (shA b 0).comp (.mulRight _), fun _ => rfl⟩
  have k : ∀ ψ φ, sb p q φ = bar φ → θ (ψ * bar φ) = LimitForm₅ p q b (ψ * f) (φ * f) := fun ψ φ h => by rw [hθ, limitForm_eq, map_mul bar, map_mul (sb p q), h, mul_mul_mul_comm, mul_mul_mul_comm ψ (bar φ)]
  have t := th pq θ (fun κ h => by
    rw [← mul_one (tm κ), ← map_one bar, k _ _ (by simp), one_mul, hf]
    simp only [Finset.mul_sum, map_sum, AddMonoidHom.finset_sum_apply, ← monomial_add_weight, Qf_tm_tm_eq_ite_add]
    refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun l' _ => ?_
    have c : ¬DiffersByRootMultiple p q (κ + (a + (l' : ℤ) • (e1 p - e1 q) - e1 q)) (a + (l : ℤ) • (e1 p - e1 q) - e1 q) := fun c => h ⟨fun j x y => by simpa [e1, x, y] using c.1 j x y, by have := c.2; simp [e1, pq, pq.symm] at *; omega⟩
    rw [cl _ _ c, if_neg fun e => c (by rw [e]; exact ⟨fun _ _ _ => rfl, rfl⟩), add_zero]) (fun φ h => k φ φ h ▸ ps _) (fun φ h => by rw [k _ _ h, k _ _ h, mul_assoc]; exact nx _) rfl
  have u : ∀ i : Fin n, tm (e1 i) * tm (-e1 i) = 1 := fun i => by rw [← monomial_add_weight, add_neg_cancel, monomial_zero_weight]
  have s : bar (tm (e1 p) - tm (e1 q)) * sb p q f = -sb p q ((tm (e1 p) - tm (e1 q)) * f) := by simp [sb_tm_eq_tm_neg_comp_swap, unitVector_comp_swap, sub_mul]
  have e := hθ ((tm (e1 p) - tm (e1 q)) * bar (tm (e1 p) - tm (e1 q)))
  rw [mul_mul_mul_comm, ← map_mul, mul_mul_mul_comm, s, hz,
    show (tm (e1 p) - tm (e1 q)) * bar (tm (e1 p) - tm (e1 q)) = 4 • 1 - (tm (e1 p) + tm (e1 q)) * bar (tm (e1 p) + tm (e1 q)) by simp only [map_sub, map_add, bar_monomial₂]; linear_combination 2 * u p + 2 * u q, map_sub, map_nsmul] at e
  simp only [map_sub, bar_monomial₂, sb_tm_eq_tm_neg_comp_swap, mul_neg, map_neg, mul_sub, sub_mul, ← monomial_add_weight, shiftAction_monomial, zero_add, ← sub_eq_add_neg, ln pq, co_ap, coeff_monomial_weight, sub_self, if_true, add_zero, nsmul_eq_mul] at e
  rw [z _ hK, z _ (by omega)] at e
  split_ifs at e <;> omega
theorem fin (pq : p ≠ q) (cl : ∀ a c, ¬DiffersByRootMultiple p q a c → b (a - c ∘ Equiv.swap p q) = 0) (z : ∀ a : WeightLattice n, D ≤ a p - a q → b (a - a ∘ Equiv.swap p q) = 0)
    (ps : ∀ f, 0 ≤ LimitForm₅ p q b f f) (nx : ∀ f, LimitForm₅ p q b ((∑ i, tm (e1 i)) * f) f ≤ n * LimitForm₅ p q b f f) : ∃ m, ∀ a : WeightLattice n, a p - a q ≤ m → b (a - a ∘ Equiv.swap p q) = 0 := by
  have l0 : ∀ a : WeightLattice n, a - a ∘ Equiv.swap p q = (a p - a q) • (e1 p - e1 q) := fun a => by simpa using ln pq a 0 0
  have g : ∀ k : ℤ, (k • e1 p) p - (k • e1 p) q = k := fun k => by simp [e1, pq.symm]
  replace z : ∀ k, D ≤ k → b (k • (e1 p - e1 q)) = 0 := fun k h => by have := z (k • e1 p); rw [l0, g] at this; exact this h
  obtain ⟨m, h⟩ := (show {k : ℤ | b (k • (e1 p - e1 q)) ≠ 0}.Finite from by_contra fun i => by
    obtain ⟨T, s, c⟩ := Set.Infinite.exists_subset_card_eq i 4
    obtain ⟨m₀, h⟩ := T.bddBelow
    obtain ⟨m, h1, h2⟩ : ∃ m, m < m₀ ∧ D ≤ 2 * m₀ - m := ⟨min (m₀ - 1) (2 * m₀ - D), by omega⟩
    have k : ∀ l l' : ℤ, LimitForm₅ p q b (tm (m • e1 p + l • (e1 p - e1 q))) (tm (m • e1 p + l' • (e1 p - e1 q))) = (if l = l' then 1 else 0) + b ((m + l + l') • (e1 p - e1 q)) := fun l l' => by
      rw [Qf_tm_tm_eq_ite_add, ln pq, g, if_congr (Q := l = l') ⟨fun e => by simpa [e1, pq] using congrFun e p, fun e => e ▸ rfl⟩ rfl rfl]
    have a := ps (tm (m • e1 p + (0 : ℤ) • (e1 p - e1 q)) - ∑ k ∈ T, b (k • (e1 p - e1 q)) • tm (m • e1 p + (k - m) • (e1 p - e1 q)))
    have a' := g m ▸ le2 pq cl z ps nx (m • e1 p)
    have a2 := Finset.card_nsmul_le_sum T (fun k => b (k • (e1 p - e1 q)) * b (k • (e1 p - e1 q))) 1 fun k x => mul_self_pos.2 (s x)
    simp only [map_sub, map_sum, map_zsmul, AddMonoidHom.sub_apply, AddMonoidHom.finset_sum_apply, AddMonoidHom.zsmul_apply, k, smul_eq_mul, if_true, add_zero, add_sub_cancel] at a
    rw [Finset.sum_congr rfl fun k x => by rw [if_neg (by have := h x; omega), zero_add], Finset.sum_eq_zero (f := fun k => _ * (_ - _)) fun k x => by
      rw [if_neg (by have := h x; omega), zero_add, Finset.sum_eq_single k (fun j y e => by rw [if_neg (by omega), z (_ + _) (by have := h x; have := h y; omega)]; simp) (absurd x), z (_ + _) (by have := h x; omega)]; simp] at a
    simp only [c, nsmul_eq_mul] at a2; omega).bddBelow
  exact ⟨m - 1, fun a x => by_contra fun y => by have := h (l0 a ▸ y); omega⟩
end Wall
end UnramifiedPlaces.BasedRingRigidity
