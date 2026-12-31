import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.SubnormalStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part02

noncomputable section
namespace ProPGrothendieck.Birational₂
open Subgroup Topology
variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] {V : ValuationSubring Ω} {d y : Ω ≃ₐ[F] Ω}
theorem preservesValuationSubring_of_isInertiaElement (h : IsInertiaElement₃ V y) : PreservesValuationSubring₂ V y := fun x => by
  refine ⟨fun m => by_contra fun o => ?_, fun m => by simpa using add_mem ((V.valuation_le_one_iff _).1 (h x m).le) m⟩
  have a : V.valuation x⁻¹ < 1 := (FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ V _).2 (.inr (by rwa [inv_inv]))
  have b := V.valuation.map_add_lt (h _ ((V.valuation_le_one_iff _).1 a.le)) a
  rw [sub_add_cancel, FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, map_inv₀, inv_inv, inv_eq_zero, map_eq_zero] at b
  exact b.elim (fun e => o (e ▸ V.zero_mem)) (· m)
theorem in_one (hq : ∀ c : ℚ, (c : Ω) ∈ V) [CharZero Ω] {n : ℕ} (n0 : n ≠ 0) {g : Ω ≃ₐ[F] Ω}
    (h : ∀ a ≠ 0, (∀ f : Ω ≃ₐ[F] Ω, (f ^ n) a = a) → V.valuation (g a - a) < V.valuation a) (x : Ω) (m : ∀ f : Ω ≃ₐ[F] Ω, (f ^ n) x = x) : g x = x := by
  have st (e : Ω ≃ₐ[F] Ω) (a) (u : ∀ f : Ω ≃ₐ[F] Ω, (f ^ n) a = a) (f : Ω ≃ₐ[F] Ω) : (f ^ n) (e a) = e a := by
    have := congrArg e (u (e⁻¹ * f * e⁻¹⁻¹))
    rwa [conj_pow, inv_inv, ← AlgEquiv.mul_apply, ← mul_assoc, mul_inv_cancel_left, AlgEquiv.mul_apply] at this
  by_contra o
  set a := g x - x with ha
  have a0 : a ≠ 0 := sub_ne_zero.2 o
  have v0 : V.valuation a ≠ 0 := (map_ne_zero _).2 a0
  have am (f : Ω ≃ₐ[F] Ω) : (f ^ n) a = a := by rw [ha, map_sub, st g x m, m]
  have b (k : ℕ) : V.valuation ((g ^ k) a - a) < V.valuation a := by
    induction k with
    | zero => simpa using zero_lt_iff.2 v0
    | succ k u =>
      have c := h _ ((map_ne_zero (g ^ k)).2 a0) (st (g ^ k) a am)
      rw [V.valuation.map_eq_of_sub_lt u] at c
      simpa [pow_succ'] using V.valuation.map_add_lt c u
  have c := V.valuation.map_sum_lt v0 (s := Finset.range n) fun k _ => b k
  have e : ∑ k ∈ Finset.range n, (g ^ k) a = 0 := by
    simp only [ha, map_sub, ← AlgEquiv.mul_apply, ← pow_succ]
    rw [Finset.sum_range_sub (fun k => (g ^ k) x), m, pow_zero, AlgEquiv.one_apply, sub_self]
  have v1 : ¬ V.valuation (n : Ω) < 1 := fun u => ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ V _).1 u).elim (Nat.cast_ne_zero.2 n0) (· (by simpa using hq (n : ℚ)⁻¹))
  rw [Finset.sum_sub_distrib, e, zero_sub, Valuation.map_neg, Finset.sum_const, Finset.card_range, nsmul_eq_mul, map_mul] at c
  exact c.not_ge (le_mul_of_one_le_left' (not_lt.1 v1))
variable [Algebra.IsAlgebraic F Ω]
theorem in_mul (h : IsInertiaElement₃ V y) {a w c : Ω} (m : c ∈ V) (u : V.valuation (y a - w * a) < V.valuation a) : V.valuation (y (c * a) - w * (c * a)) < V.valuation a := by
  rw [show y (c * a) - w * (c * a) = (y c - c) * y a + c * (y a - w * a) by rw [map_mul]; ring]
  refine V.valuation.map_add_lt ?_ ?_
  · rw [map_mul, FinitelyGeneratedFields.valuation_map_eq_of_stabilizes₂ V y (preservesValuationSubring_of_isInertiaElement h)]
    exact mul_lt_of_lt_one_left (zero_le.trans_lt u) (h c m)
  · rw [map_mul]
    exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 m)).trans_lt u
theorem in_pow (h : IsInertiaElement₃ V y) {a w : Ω} (m : w ∈ V) (u : V.valuation (y a - w * a) < V.valuation a) (k : ℕ) : V.valuation ((y ^ k) a - w ^ k * a) < V.valuation a := by
  induction k with
  | zero => simpa using zero_le.trans_lt u
  | succ k i =>
    rw [← FinitelyGeneratedFields.valuation_map_eq_of_stabilizes₂ V y (preservesValuationSubring_of_isInertiaElement h) (_ - _), map_sub] at i
    have := V.valuation.map_add_lt i (in_mul h (pow_mem m k) u)
    rwa [sub_add_sub_cancel, ← mul_assoc, ← pow_succ', ← AlgEquiv.mul_apply, ← pow_succ'] at this
theorem exists_rootOfUnity_valuation_sub_mul_lt (h : IsInertiaElement₃ V y) {n : ℕ} (n0 : n ≠ 0) {ζ : Ω} (z : IsPrimitiveRoot ζ n) {a : Ω} (a0 : a ≠ 0) (e : (y ^ n) a = a) : ∃ w, w ^ n = 1 ∧ V.valuation (y a - w * a) < V.valuation a := by
  have v0 : 0 < V.valuation a := zero_lt_iff.2 ((map_ne_zero _).2 a0)
  have b := in_pow h (a := a) (w := y a / a) ((V.valuation_le_one_iff _).1 (by rw [map_div₀, FinitelyGeneratedFields.valuation_map_eq_of_stabilizes₂ V y (preservesValuationSubring_of_isInertiaElement h), div_self v0.ne'])) (by rwa [div_mul_cancel₀ _ a0, sub_self, map_zero]) n
  rw [e, Valuation.map_sub_swap, ← sub_one_mul, map_mul, mul_lt_iff_lt_one_left v0, ← one_pow (M := Ω) n, z.pow_sub_pow_eq_prod_sub_mul _ _ (Nat.pos_of_ne_zero n0), map_prod] at b
  by_contra o
  refine b.not_ge (Finset.one_le_prod' fun w m => not_lt.1 fun u => o ⟨w, (Polynomial.mem_nthRootsFinset (Nat.pos_of_ne_zero n0) _).1 m, ?_⟩)
  rw [show y a - w * a = (y a / a - w * 1) * a by field_simp, map_mul]
  exact mul_lt_of_lt_one_left v0 u
theorem in_key (hq : ∀ c : ℚ, (c : Ω) ∈ V) [CharZero Ω] (hd : PreservesValuationSubring₂ V d) (h : IsInertiaElement₃ V y) {n m : ℕ} (n0 : n ≠ 0) {ζ : Ω} (z : IsPrimitiveRoot ζ n) (hm : ∀ w, w ^ n = 1 → d w = w ^ m) :
    ∀ x, (∀ f : Ω ≃ₐ[F] Ω, (f ^ n) x = x) → ((y ^ m)⁻¹ * (d * y * d⁻¹)) x = x := in_one hq n0 fun a a0 u => by
  obtain ⟨w, w1, w2⟩ := exists_rootOfUnity_valuation_sub_mul_lt h n0 z a0 (u y)
  have wV : w ∈ V := (V.valuation_le_one_iff _).1 ((pow_eq_one_iff_of_nonneg zero_le n0).1 (by rw [← map_pow, w1, map_one])).le
  have e : d (d⁻¹ a) = a := by rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  have b := in_mul h (c := d⁻¹ a / a) ((V.valuation_le_one_iff _).1 (by rw [map_div₀, ← FinitelyGeneratedFields.valuation_map_eq_of_stabilizes₂ V d hd, e, div_self ((map_ne_zero _).2 a0)])) w2
  rw [div_mul_cancel₀ _ a0, ← FinitelyGeneratedFields.valuation_map_eq_of_stabilizes₂ V d hd (_ - _), map_sub, map_mul, e, hm w w1] at b
  have c := V.valuation.map_sub_lt b (in_pow h wV w2 m)
  have k (j : ℕ) (x) : V.valuation ((y ^ j) x) = V.valuation x := by
    induction j with
    | zero => rfl
    | succ j i => rw [pow_succ', AlgEquiv.mul_apply, FinitelyGeneratedFields.valuation_map_eq_of_stabilizes₂ V y (preservesValuationSubring_of_isInertiaElement h), i]
  rw [sub_sub_sub_cancel_right] at c
  rwa [← k m (_ - _), map_sub, ← AlgEquiv.mul_apply, mul_inv_cancel_left]
omit [Algebra.IsAlgebraic F Ω] in
theorem exists_exponent_fixing_subset_nhds_one [Normal F Ω] {s : Set (Ω ≃ₐ[F] Ω)} (h : s ∈ 𝓝 1) : ∃ n : ℕ, n ≠ 0 ∧ ∀ g : Ω ≃ₐ[F] Ω, (∀ x, (∀ f : Ω ≃ₐ[F] Ω, (f ^ n) x = x) → g x = x) → g ∈ s := by
  obtain ⟨E, _, _, e⟩ := (krullTopology_mem_nhds_one_iff_of_normal F Ω s).1 h
  refine ⟨Nat.card (E ≃ₐ[F] E), Nat.card_pos.ne', fun g u => e ((E.mem_fixingSubgroup_iff g).2 fun x m => u x fun f => (E.mem_fixingSubgroup_iff _).1 ?_ x m)⟩
  rw [← E.restrictNormalHom_ker, MonoidHom.mem_ker, map_pow, pow_card_eq_one']
theorem in_holds : TameInertiaConjugation := by
  intro _ _ F Ω _ _ _ _ _ V d y hq hd h
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap F Ω).injective
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed F
  have r (n : ℕ) (n0 : n ≠ 0) : ∃ ζ : Ω, IsPrimitiveRoot ζ n :=
    have : NeZero (n : Ω) := ⟨Nat.cast_ne_zero.2 n0⟩
    HasEnoughRootsOfUnity.exists_primitiveRoot Ω n
  refine ⟨mem_closure_iff_nhds.2 fun t m => ?_, fun u => by_contra fun o => ?_⟩
  · obtain ⟨n, n0, e⟩ := exists_exponent_fixing_subset_nhds_one (s := (fun g => d * y * d⁻¹ * g⁻¹) ⁻¹' t) ((continuous_const.mul continuous_inv).continuousAt.preimage_mem_nhds (by simpa using m))
    obtain ⟨ζ, z⟩ := r n n0
    have : NeZero n := ⟨n0⟩
    obtain ⟨k, -, c⟩ := z.eq_pow_of_pow_eq_one (ξ := d ζ) (by rw [← map_pow, z.pow_eq_one, map_one])
    have := e _ (in_key hq hd h n0 z (m := k) fun w a => by
      obtain ⟨i, -, rfl⟩ := z.eq_pow_of_pow_eq_one a
      rw [map_pow, ← c, pow_right_comm])
    exact ⟨y ^ k, by simpa only [Set.mem_preimage, mul_inv_rev (y ^ k)⁻¹, inv_inv, mul_inv_cancel_left] using this, npow_mem_zpowers y k⟩
  · have := krullTopology_t2 (K := F) (L := Ω)
    obtain ⟨n, n0, e⟩ := exists_exponent_fixing_subset_nhds_one (s := {(y ^ 1)⁻¹ * (d * y * d⁻¹)}ᶜ) (compl_singleton_mem_nhds fun e => o (by
      rw [eq_comm, inv_mul_eq_one, pow_one, eq_mul_inv_iff_mul_eq] at e
      exact e.symm))
    obtain ⟨ζ, z⟩ := r n n0
    exact e _ (in_key hq hd h n0 z fun w a => by rw [pow_one, u w (isOfFinOrder_iff_pow_eq_one.2 ⟨n, Nat.pos_of_ne_zero n0, a⟩)]) rfl
end ProPGrothendieck.Birational₂
