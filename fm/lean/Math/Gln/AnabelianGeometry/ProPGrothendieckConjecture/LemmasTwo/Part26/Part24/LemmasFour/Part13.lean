import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part23
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.FirstLemmas.Part17

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open IntermediateField
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar (Fn IsResidueFieldOf DivisorDivisibleBy CoveringFullnessCondition CoveringLevelCondition card_le_pow_of_dvd_ord_mod_powers)
section
variable {p : ℕ} [Fact p.Prime] {k F E : Type} [Field k] [Field F] [Algebra (Qb p) F] [Field E] [Algebra k E] {v : AbsoluteValue F ℝ}
  {D : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F} {ρ : Qb p → k} {d : Derivation k E E} {r : F → E} (h : IsResidueFieldOf v D L ρ d r)
include h
theorem residueMap_eq_zero_iff {a : F} (ha : a ∈ L) (va : v a ≤ 1) : r a = 0 ↔ v a < 1 := (h.1 a ha a ha va va).2.2.1
theorem residueMap_add {a b : F} (ha : a ∈ L) (hb : b ∈ L) (va : v a ≤ 1) (vb : v b ≤ 1) : r (a + b) = r a + r b := (h.1 a ha b hb va vb).1
theorem residueMap_mul {a b : F} (ha : a ∈ L) (hb : b ∈ L) (va : v a ≤ 1) (vb : v b ≤ 1) : r (a * b) = r a * r b := (h.1 a ha b hb va vb).2.1
theorem residueMap_one : r 1 = 1 := by
  have h1 := residueMap_mul h L.one_mem L.one_mem v.map_one.le v.map_one.le
  have h2 : r 1 ≠ 0 := fun e => absurd ((residueMap_eq_zero_iff h L.one_mem v.map_one.le).1 e) (by simp)
  rw [mul_one] at h1
  exact (mul_eq_left₀ h2).1 h1.symm
theorem residueMap_pow {a : F} (ha : a ∈ L) (va : v a ≤ 1) (m : ℕ) : r (a ^ m) = r a ^ m := by
  induction m with
  | zero => simpa using residueMap_one h
  | succ m ih => rw [pow_succ, residueMap_mul h (pow_mem ha m) ha (by rw [map_pow]; exact pow_le_one₀ (v.nonneg _) va) va, ih, pow_succ]
theorem valuation_sub_lt_one_of_residueMap_eq (hv : IsNonarchimedean v) {a b : F} (ha : a ∈ L) (hb : b ∈ L) (va : v a ≤ 1) (vb : v b ≤ 1) (e : r a = r b) : v (a - b) < 1 := by
  have nb : v (-b) ≤ 1 := by rwa [v.map_neg]
  have h0 : r 0 = 0 := (residueMap_eq_zero_iff h L.zero_mem (by simp)).2 (by simp)
  have h1 := residueMap_add h hb (neg_mem hb) vb nb
  rw [add_neg_cancel, h0] at h1
  have h2 := residueMap_add h ha (neg_mem hb) va nb
  rw [← sub_eq_add_neg] at h2
  refine (residueMap_eq_zero_iff h (sub_mem ha hb) ?_).1 (by rw [h2, e]; exact h1.symm)
  rw [sub_eq_add_neg]
  exact (hv _ _).trans (max_le va nb)
theorem residueMap_finset_sum (hv : IsNonarchimedean v) {J : Type} (s : Finset J) (a : J → F) (ha : ∀ j, a j ∈ L ∧ v (a j) ≤ 1) :
    v (∑ j ∈ s, a j) ≤ 1 ∧ r (∑ j ∈ s, a j) = ∑ j ∈ s, r (a j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (residueMap_eq_zero_iff h L.zero_mem (by simp)).2 (by simp)
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, residueMap_add h (ha j).1 (sum_mem fun i _ => (ha i).1) (ha j).2 ih.1, ih.2]
    exact ⟨(hv _ _).trans (max_le (ha j).2 ih.1), rfl⟩
end

theorem valuationRoot_core {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F}
    (hv : IsNonarchimedean v) {k : Type} [Field k] [IsAlgClosed k] {ρ : Qb p → k} {Y T : Fn k} {d : Derivation k Y.F Y.F} {d' : Derivation k T.F T.F}
    (ψ : Y.F →ₐ[k] T.F) {L L' : IntermediateField (Qb p) F} {r : F → Y.F} {r' : F → T.F} (R : IsResidueFieldOf v D L ρ d r) (R' : IsResidueFieldOf v D L' ρ d' r') (LL : L ≤ L')
    (cp : ∀ a ∈ L, v a ≤ 1 → ψ (r a) = r' a) (n G : ℕ) (n0 : n ≠ 0)
    (se : ∀ (l : ℕ) [Fact l.Prime] r (f : Fin r → Y.F), AbsoluteGrothendieck.ClassGroupPTorsion.Ind l f → (∀ i, DivisorDivisibleBy k l (f i)) → r ≤ G)
    {J : Type} [Fintype J] (cJ : Fintype.card J = n ^ G) (y : J → F) (y1 : ∀ j, y j ∈ L' ∧ v (y j) = 1 ∧ y j ^ n ∈ L ∧ DivisorDivisibleBy k n (r (y j ^ n)))
    (sep : ∀ i j, ∀ b ∈ L, v (y i - b * y j) < 1 → i = j)
    (dec : ∀ a ∈ L', v a ≤ 1 → ∃ b : J → F, (∀ j, b j ∈ L ∧ v (b j) ≤ 1) ∧ a = ∑ j, b j * y j) : CoveringFullnessCondition ψ n := by
  have vy : ∀ j, v (y j ^ n) = 1 := fun j => by rw [map_pow, (y1 j).2.1, one_pow]
  have f0 : ∀ j, r (y j ^ n) ≠ 0 := fun j e => absurd ((residueMap_eq_zero_iff R (y1 j).2.2.1 (vy j).le).1 e) (by rw [vy]; exact lt_irrefl _)
  have rt : ∀ j, r' (y j) ^ n = ψ (r (y j ^ n)) := fun j => by
    rw [cp _ (y1 j).2.2.1 (vy j).le, residueMap_pow R' (y1 j).1 (y1 j).2.1.le]
  have : NeZero (n : Qb p) := ⟨Nat.cast_ne_zero.2 n0⟩
  have : NeZero n := ⟨n0⟩
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qb p) n
  have hω' : IsPrimitiveRoot (algebraMap (Qb p) F ω) n := hω.map_of_injective (algebraMap (Qb p) F).injective
  have pw : ∀ i j, (∃ u, r (y i ^ n) = r (y j ^ n) * u ^ n) → i = j := by
    rintro i j ⟨u, hu⟩
    obtain ⟨b, bL, vb, rfl⟩ := R.2.2 u
    have vbn : v (b ^ n) ≤ 1 := by rw [map_pow]; exact pow_le_one₀ (v.nonneg _) vb
    rw [← residueMap_pow R bL vb, ← residueMap_mul R (y1 j).2.2.1 (pow_mem bL n) (vy j).le vbn] at hu
    have h1 := valuation_sub_lt_one_of_residueMap_eq R hv (y1 i).2.2.1 (mul_mem (y1 j).2.2.1 (pow_mem bL n)) (vy i).le
      (by rw [map_mul, vy, one_mul]; exact vbn) hu
    rw [← mul_pow, hω'.pow_sub_pow_eq_prod_sub_mul _ _ (Nat.pos_of_ne_zero n0), map_prod] at h1
    have zz : ∀ z ∈ Polynomial.nthRootsFinset n (1 : F), z ∈ L ∧ v z = 1 := by
      intro z hz
      have e := (Polynomial.mem_nthRootsFinset (Nat.pos_of_ne_zero n0) _).1 hz
      obtain ⟨i, -, rfl⟩ := hω'.eq_pow_of_pow_eq_one e
      refine ⟨pow_mem (L.algebraMap_mem ω) i, ?_⟩
      have := congrArg v e
      rw [map_pow, map_one] at this
      exact (pow_eq_one_iff_of_nonneg (v.nonneg _) n0).1 this
    obtain ⟨z, hz, lt⟩ : ∃ z ∈ Polynomial.nthRootsFinset n (1 : F), v (y i - z * (y j * b)) < 1 := by
      by_contra! H
      exact absurd h1 (not_lt.2 (Finset.prod_induction _ (fun x : ℝ => 1 ≤ x) (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl H))
    exact sep i j (z * b) (mul_mem (zz z hz).1 bL) (by rwa [mul_assoc, mul_comm b])
  constructor
  · intro f hf
    by_cases z : f = 0
    · exact ⟨0, by rw [z, map_zero, zero_pow n0]⟩
    by_contra! H
    have nr : ∀ j u, f ≠ r (y j ^ n) * u ^ n := fun j u e => H (r' (y j) * ψ u) (by rw [mul_pow, rt, e, map_mul, map_pow])
    have c := card_le_pow_of_dvd_ord_mod_powers Y G se n n0 (J := Option J) (fun o => o.elim f fun j => r (y j ^ n)) (fun o => by cases o <;> simp [z, f0])
      (fun o => by
        cases o with
        | none => exact hf
        | some j => exact (y1 j).2.2.2) (fun a b => by
        rcases a with _ | i <;> rcases b with _ | j
        · exact fun _ => rfl
        · rintro ⟨u, hu⟩
          exact absurd hu (nr j u)
        · rintro ⟨u, hu⟩
          have u0 : u ≠ 0 := fun e => f0 i (by simpa [e, n0] using hu)
          refine absurd ?_ (nr i u⁻¹)
          simp only [Option.elim] at hu
          rw [hu, inv_pow, mul_inv_cancel_right₀ (pow_ne_zero _ u0)]
        · exact fun e => congrArg some (pw i j e))
    rw [Fintype.card_option, cJ] at c
    omega
  · refine eq_top_iff.2 fun z _ => ?_
    obtain ⟨a, aL, va, rfl⟩ := R'.2.2 z
    obtain ⟨b, hb, rfl⟩ := dec a aL va
    have m1 : ∀ j, b j * y j ∈ L' ∧ v (b j * y j) ≤ 1 := fun j =>
      ⟨mul_mem (LL (hb j).1) (y1 j).1, by rw [map_mul, (y1 j).2.1, mul_one]; exact (hb j).2⟩
    rw [(residueMap_finset_sum R' hv Finset.univ _ m1).2]
    refine sum_mem fun j _ => ?_
    rw [residueMap_mul R' (LL (hb j).1) (y1 j).1 (hb j).2 (y1 j).2.1.le, ← cp _ (hb j).1 (hb j).2]
    refine mul_mem (subset_adjoin _ _ ⟨r (b j) ^ n, fun V => ?_, by rw [map_pow]⟩) (subset_adjoin _ _ ⟨_, (y1 j).2.2.2, rt j⟩)
    rw [AbsoluteGrothendieck.ClassGroupPTorsion.C.ord_pow]
    exact dvd_mul_right _ _
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
