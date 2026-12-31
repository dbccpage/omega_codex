import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.AffineCurveAndLocalFields.Finiteness.Part02

namespace ProPGrothendieck.CurvesOverTowers
open Polynomial
theorem cyclotomic_dvd_of_aeval_primitiveRoot_eq_zero {q N : ℕ} [Fact q.Prime] (nd : ¬ q ∣ N) {f : (ZMod q)[X]} (h : ∀ ζ : AlgebraicClosure (ZMod q), IsPrimitiveRoot ζ N → aeval ζ f = 0) : cyclotomic N (ZMod q) ∣ f := by
  have : NeZero (N : AlgebraicClosure (ZMod q)) := ⟨mt (CharP.cast_eq_zero_iff _ q N).1 nd⟩
  rw [← map_dvd_map' (algebraMap _ (AlgebraicClosure (ZMod q))), map_cyclotomic]
  by_cases f0 : f = 0
  · simp [f0]
  refine (IsAlgClosed.splits _).dvd_of_roots_le_roots (cyclotomic_ne_zero _ _) ((Multiset.le_iff_subset (roots_cyclotomic_nodup)).2 fun z hz => ?_)
  rw [mem_roots (map_ne_zero f0), IsRoot, eval_map_algebraMap]
  exact h z (isRoot_cyclotomic_iff.1 (isRoot_of_mem_roots hz))
theorem aeval_primitiveRoot_eq_zero_of_cyclotomic_dvd {q N : ℕ} [Fact q.Prime] (N0 : 0 < N) {f : (ZMod q)[X]} (h : cyclotomic N (ZMod q) ∣ f) {ζ : AlgebraicClosure (ZMod q)} (z : IsPrimitiveRoot ζ N) : aeval ζ f = 0 :=
  aeval_eq_zero_of_dvd_aeval_eq_zero h (by rw [← eval_map_algebraMap, map_cyclotomic]; exact z.isRoot_cyclotomic N0)
theorem funLeft_add_one_pow_apply {M : Type} [AddCommGroup M] (k : ℕ) (h : ℤ → M) (a : ℤ) : (LinearMap.funLeft ℤ M (· + (1 : ℤ)) ^ k : Module.End ℤ _) h a = h (a + k) := by
  induction k generalizing a with
  | zero => simp
  | succ k ih => rw [pow_succ', Module.End.mul_apply, LinearMap.funLeft_apply, ih]; congr 1; push_cast; ring
theorem f4_holds : F4 := by
  intro p q n j M _ τ c hp hq nd pj tp an
  have := Fact.mk hq
  have N0 : 0 < n * p := Nat.pos_of_ne_zero fun h => nd (h ▸ dvd_zero q)
  have n0 : 0 < n := Nat.pos_of_mul_pos_right N0
  have n1 : (n : ℤ) ≠ 0 := by omega
  refine ⟨?_, fun r u v h => ?_⟩
  · let o : Module.End ℤ (ℤ → M) := LinearMap.funLeft ℤ M (· + (1 : ℤ))
    let u := Units.ofPowEqOne τ p tp hp.ne_zero
    let h : ℤ → M := fun a => if (n : ℤ) ∣ a then (u ^ (j * (a / n))).1 c else 0
    have hn a : h (a + n) = (τ ^ j) (h a) := by
      simp only [h, dvd_add_self_right]
      split_ifs
      · rw [Int.add_ediv_of_dvd_right dvd_rfl, Int.ediv_self n1, mul_add, add_comm, zpow_add, mul_one, zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val]; rfl
      · simp
    have hk (k : ℕ) a : h (a + (n * k : ℕ)) = ((τ ^ j) ^ k) (h a) := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', Module.End.mul_apply, ← ih, ← hn]; congr 1; push_cast; ring
    have h0 : h 0 = c := by simp [h]
    have qc : q • c = 0 := by simpa using (an q).2 (by simp)
    have qh : q • h = 0 := funext fun a => by
      simp only [h, Pi.smul_apply]; split_ifs <;> simp [← map_nsmul, qc]
    have key (f : ℤ[X]) : (∀ a, aeval o f h (a + n) = (τ ^ j) (aeval o f h a)) ∧ ∃ G : ℕ → ℤ[X], (∀ i : ℕ, aeval o f h i = aeval τ (G i) c) ∧
        ∀ ζ ω : AlgebraicClosure (ZMod q), ω ^ j = ζ ^ n → ∑ i ∈ Finset.range n, ζ ^ (n - i) * aeval ω (G i) = ζ ^ n * aeval ζ f := by
      induction f using Polynomial.induction_on' with
      | add f g a b =>
        obtain ⟨a1, G, a2, a3⟩ := a
        obtain ⟨b1, H, b2, b3⟩ := b
        exact ⟨fun x => by simp [a1, b1], G + H, fun i => by simp [a2, b2], fun ζ ω e => by simp [mul_add, Finset.sum_add_distrib, a3 ζ ω e, b3 ζ ω e]⟩
      | monomial k a =>
        have e x : aeval o (monomial k a) h x = a • h (x + k) := by rw [aeval_monomial, ← funLeft_add_one_pow_apply k h x]; simp [o]
        refine ⟨fun x => by rw [e, e, map_zsmul, ← hn, add_right_comm], fun i => if n ∣ i + k then monomial (j * ((i + k) / n)) a else 0, fun i => ?_, fun ζ ω w => ?_⟩
        · rw [e]; beta_reduce; split_ifs with d
          · obtain ⟨m, d⟩ := d
            rw [← Nat.cast_add, d, Nat.mul_div_cancel_left _ n0, ← zero_add ((n * m : ℕ) : ℤ), hk, h0, aeval_monomial, pow_mul]; simp
          · have : ¬ (n : ℤ) ∣ i + k := fun x => d (by exact_mod_cast x)
            simp [h, this]
        · have : NeZero n := ⟨n0.ne'⟩
          beta_reduce
          have dv i : n ∣ i + k ↔ (i : ZMod n) = -k := by rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, add_eq_zero_iff_eq_neg]
          have lt := ZMod.val_lt (-k : ZMod n)
          rw [Finset.sum_eq_single_of_mem _ (Finset.mem_range.2 lt) fun i hi ne => by
            rw [if_neg fun d => ne (by rw [← (dv i).1 d, ZMod.val_cast_of_lt (Finset.mem_range.1 hi)])]; simp]
          have d := (dv _).2 (ZMod.natCast_zmod_val _)
          rw [if_pos d, aeval_monomial, aeval_monomial, pow_mul, w, ← pow_mul, Nat.mul_div_cancel' d, mul_left_comm, mul_left_comm (ζ ^ n), ← pow_add, ← pow_add]
          congr 2; omega
    obtain ⟨g, hg⟩ := cyclotomic.dvd_X_pow_sub_one (n * p) ℤ
    have s := f3_sep nd
    rw [hg, map_mul] at s
    have ec : f3_r q (cyclotomic (n * p) ℤ) = cyclotomic (n * p) (ZMod q) := map_cyclotomic _ _
    refine ⟨aeval o g h, (key g).1, fun f => ⟨fun z => ?_, fun ⟨w, e⟩ => ?_⟩⟩
    · refine (ec ▸ s.isCoprime).dvd_of_dvd_mul_right ((map_mul (f3_r q) f g) ▸ cyclotomic_dvd_of_aeval_primitiveRoot_eq_zero nd fun ζ hζ => ?_)
      obtain ⟨G, a2, a3⟩ := (key (f * g)).2
      have z1 := hζ.pow N0 rfl
      obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime ((hp.coprime_iff_not_dvd.2 pj).symm) hp.one_lt
      have w : ((ζ ^ n) ^ m) ^ j = ζ ^ n := by rw [← pow_mul, mul_comm, pow_eq_pow_mod _ z1.pow_eq_one, hm, pow_one]
      have z2 := z1.pow_of_coprime m (Nat.Coprime.symm (hp.coprime_iff_not_dvd.2 fun d => by rw [Nat.mod_eq_zero_of_dvd (d.mul_left j)] at hm; omega))
      have e := a3 ζ _ w
      rw [Finset.sum_eq_zero fun i _ => by
        have := aeval_primitiveRoot_eq_zero_of_cyclotomic_dvd hp.pos ((an (G i)).1 (by rw [← a2, f3_mul]; exact congrFun z i)) z2
        rw [← algebraMap_int_eq, aeval_map_algebraMap] at this; rw [this, mul_zero]] at e
      rw [coe_mapRingHom, ← algebraMap_int_eq, aeval_map_algebraMap]
      exact (mul_eq_zero.1 e.symm).resolve_left (z1.ne_zero hp.ne_zero)
    · obtain ⟨w, rfl⟩ := polynomial_reduction_mod_surjective w
      have e1 := f3_z o (f := f * g - w * (X ^ (n * p) - 1)) qh (by rw [hg, map_sub, map_mul, map_mul, map_mul, ec, show f3_r q f = _ from e]; ring)
      have e2 : aeval o (X ^ (n * p) - 1 : ℤ[X]) h = 0 := funext fun a => by
        rw [map_sub, map_pow, aeval_X, map_one, LinearMap.sub_apply, Pi.sub_apply, funLeft_add_one_pow_apply, hk, pow_right_comm, tp]; simp
      rwa [map_sub, LinearMap.sub_apply, f3_mul o w, e2, map_zero, sub_zero, f3_mul] at e1
  · have : NeZero ((n * p : ℕ) : ZMod q) := ⟨mt (ZMod.natCast_eq_zero_iff _ q).1 nd⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure (ZMod q)) (n * p)
    have e := aeval_primitiveRoot_eq_zero_of_cyclotomic_dvd N0 h hζ
    simp only [map_prod, map_sub, map_pow, aeval_X, Finset.prod_eq_zero_iff, sub_eq_zero] at e
    obtain ⟨i, -, e⟩ := e
    exact ⟨i, hζ.pow_inj (Nat.mod_lt _ N0) (Nat.mod_lt _ N0) (by rw [← pow_eq_pow_mod _ hζ.pow_eq_one, ← pow_eq_pow_mod _ hζ.pow_eq_one, e])⟩
end ProPGrothendieck.CurvesOverTowers
