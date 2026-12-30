import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.PowerValueStatements

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂
open Multiplicative WithZero Module Submodule
theorem finrank_quotient_eq_add_one {k L : Type} [Field k] [AddCommGroup L] [Module k L] {W W' : Submodule k L} {a : L} (h : a ∉ W) (e : W' = W ⊔ span k {a}) :
    (Module.Finite k W ↔ Module.Finite k W') ∧ (Module.Finite k W → finrank k W' = finrank k W + 1) ∧ (Module.Finite k (L ⧸ W) ↔ Module.Finite k (L ⧸ W')) ∧
    (Module.Finite k (L ⧸ W) → finrank k (L ⧸ W) = finrank k (L ⧸ W') + 1) := by
  subst e
  have q := quotientQuotientEquivQuotientSup W (span k {a})
  have m : (span k {a}).map W.mkQ = span k {W.mkQ a} := by simp [map_span]
  refine ⟨⟨fun _ => inferInstance, fun _ => Submodule.finiteDimensional_of_le (le_sup_left (b := span k {a}))⟩, fun _ => by
    have := finrank_sup_add_finrank_inf_eq W (span k {a})
    rwa [(disjoint_span_singleton_of_notMem h).eq_bot, finrank_bot, finrank_span_singleton fun e : a = 0 => h (e ▸ zero_mem _)] at this, ⟨fun _ => q.finiteDimensional, fun _ => ?_⟩, fun _ => ?_⟩
  · have := q.symm.finiteDimensional
    exact Module.Finite.of_submodule_quotient ((span k {a}).map W.mkQ)
  · rw [← q.finrank_eq, ← finrank_quotient_add_finrank ((span k {a}).map W.mkQ), m, finrank_span_singleton (by simpa using h)]
theorem subspaceExtensionStatement_holds : SubspaceExtensionStatement := by
  rintro k L _ _ _ U _ V a e h rfl
  by_cases c : a ∈ U ⊔ V
  · obtain ⟨u, hu, v, hv, rfl⟩ := mem_sup.1 c
    have e1 : U ⊔ span k {u + v} ⊔ V = U ⊔ V := le_antisymm (sup_le (sup_le le_sup_left ((span_singleton_le_iff_mem _ _).2 c)) le_sup_right) (sup_le_sup_right le_sup_left _)
    have e2 : U ⊔ span k {u + v} = span k {v} ⊔ U := le_antisymm (sup_le le_sup_right ((span_singleton_le_iff_mem _ _).2 (add_mem (mem_sup_right hu) (mem_sup_left (mem_span_singleton_self v)))))
      (sup_le ((span_singleton_le_iff_mem _ _).2 (by simpa using sub_mem (mem_sup_right (S := U) (mem_span_singleton_self (R := k) (u + v))) (mem_sup_left hu))) le_sup_left)
    obtain ⟨a1, a2, -⟩ := finrank_quotient_eq_add_one (W := U ⊓ V) (W' := (U ⊔ span k {u + v}) ⊓ V) (fun m => h (add_mem hu m.1)) (by rw [e2, sup_inf_assoc_of_le _ ((span_singleton_le_iff_mem _ _).2 hv), sup_comm])
    rw [IsIndexOfSubspacePair, IsIndexOfSubspacePair, e1, ← a1]
    exact and_congr_right fun f => and_congr_right fun _ => by rw [a2 f]; omega
  · have e1 : (U ⊔ span k {a}) ⊓ V = U ⊓ V := le_antisymm (fun x ⟨m, v⟩ => ⟨by
      obtain ⟨u, hu, _, ha, rfl⟩ := mem_sup.1 m
      obtain ⟨t, rfl⟩ := mem_span_singleton.1 ha
      by_cases t0 : t = 0
      · simpa [t0] using hu
      · exact (c ((smul_mem_iff _ t0).1 (by simpa using sub_mem (mem_sup_right (S := U) v) (mem_sup_left hu)))).elim, v⟩) (inf_le_inf_right _ le_sup_left)
    obtain ⟨-, -, a1, a2⟩ := finrank_quotient_eq_add_one c (sup_right_comm U _ V)
    rw [IsIndexOfSubspacePair, IsIndexOfSubspacePair, e1, ← a1]
    exact and_congr_right fun _ => and_congr_right fun f => by rw [a2 f]; omega
theorem residuePowerClasses_holds : ResiduePowerClasses := by
  intro p k L K _ _ _ _ _ O r A A' f hp hs h1 h2 h3 h O' c1 c2
  have kr : ∀ y : O, r y = 0 ↔ ¬ IsUnit y := fun y => SetLike.ext_iff.1 (IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective r hs)) y
  have iv : ∀ x y : O, x.1 ≠ 0 → y.1 = x.1⁻¹ → r x * r y = 1 := fun x y a b => by rw [← map_mul, show x * y = 1 from Subtype.ext (by simp [a, b]), map_one]
  let W : ValuationSubring L := ⟨(O'.toSubring.comap r).map O.subtype, fun x => by
    have k : ∀ x ∈ O, x⁻¹ ∉ O → x ∈ (O'.toSubring.comap r).map O.subtype := fun x a b => ⟨⟨x, a⟩, show r _ ∈ O' from ((kr ⟨x, a⟩).2 fun u => b (by
      obtain ⟨y, e⟩ := u.exists_right_inv
      exact (eq_inv_of_mul_eq_one_right (congrArg Subtype.val e) : y.1 = x⁻¹) ▸ y.2)).symm ▸ zero_mem _, rfl⟩
    by_cases a : x ∈ O <;> by_cases b : x⁻¹ ∈ O
    · by_cases z : x = 0
      · exact .inl ⟨0, (O'.toSubring.comap r).zero_mem, z.symm⟩
      exact (O'.mem_or_inv_mem (r ⟨x, a⟩)).imp (fun m => ⟨_, m, rfl⟩) fun m => ⟨⟨_, b⟩, show r _ ∈ O' from eq_inv_of_mul_eq_one_right (iv ⟨x, a⟩ ⟨_, b⟩ z rfl) ▸ m, rfl⟩
    · exact .inl (k x a b)
    · exact .inr (k _ b (by simpa using a))
    · exact ((O.mem_or_inv_mem x).elim a b).elim⟩
  obtain ⟨a, ha⟩ := h W (fun c => (h1 c).elim fun y e => ⟨y, show r y ∈ O' from e.2 ▸ c1 c, e.1⟩) fun a m => (h2 a m).elim fun y e => ⟨y, c2 _ e.2, e.1⟩
  obtain ⟨x, x1, x2⟩ := (W.valuation_le_one_iff _).1 ha.le
  obtain ⟨y, y1, y2⟩ := (W.valuation_le_one_iff (a ^ p * f)⁻¹).1 (by rw [map_inv₀, ha, inv_one])
  have m : a ∈ O := (O.valuation_le_one_iff a).1 ((pow_le_one_iff_of_nonneg zero_le hp.ne').1 (by
    have := O.valuation_le_one x
    rwa [show x.1 = _ from x2, map_mul, map_pow, (O.valuation_eq_one_iff f).1 (not_not.1 ((kr f).not.1 h3)), mul_one] at this))
  refine ⟨r ⟨a, m⟩, ?_⟩
  rw [← map_pow, ← map_mul, ← show x = ⟨a, m⟩ ^ p * f from Subtype.ext x2]
  exact (O'.valuation_eq_one_iff ⟨_, x1⟩).1 (IsUnit.of_mul_eq_one ⟨_, y1⟩ (Subtype.ext (iv x y (fun z => by simp [← show x.1 = _ from x2, z] at ha) (y2.trans (congrArg _ x2.symm)))))
theorem finitelyManyClassesModPowers_of_finite_fibres {p : ℕ} {L J : Type} [Field L] [Finite J] {S S' : L → Prop} (h : FinitelyManyClassesModPowers p S') (R : L → J → Prop) (e : ∀ f, S f → ∃ j, R f j)
    (u : ∀ f f' j, S f → S f' → R f j → R f' j → ∃ g, S' g ∧ f = f' * g) : FinitelyManyClassesModPowers p S := by
  classical
  obtain ⟨T, h⟩ := h
  choose! s s1 s2 using fun j (h : ∃ f, S f ∧ R f j) => h
  refine ⟨((Set.finite_range s).toFinset ×ˢ T).image fun z => z.1 * z.2, fun f a => ?_⟩
  obtain ⟨j, b⟩ := e f a
  obtain ⟨g, c, d⟩ := u f _ j a (s1 j ⟨f, a, b⟩) b (s2 j ⟨f, a, b⟩)
  obtain ⟨t, m, x, rfl⟩ := h g c
  exact ⟨_, Finset.mem_image.2 ⟨(s j, t), by simpa using m, rfl⟩, x, by rw [d, mul_assoc]⟩
theorem fieldElement_ne {p : ℕ} {k L : Type} [Field k] [Field L] [Algebra k L] {A : Finset L} {f : L} (h : Kv p k A f) : f ≠ 0 := by
  rintro rfl
  simpa using h ⊤ (fun _ => trivial) fun _ _ => trivial
theorem powerValuesAtPlaces_of (pt : CurvePowerClasses) : PowerValuesAtPlaces := by
  intro p hp k L I _ _ _ _ v A h0 pd
  classical
  obtain ⟨-, c1, -, -, c2, -⟩ := id pd
  choose! D d1 d2 using c2
  let S := A.biUnion fun a => (D a).support
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have k : ∀ f, Kv p k A f → ∀ x ∉ S, (p : ℤ) ∣ D f x := fun f h x m => by
    obtain ⟨a, e⟩ := h (v x).valuationSubring (c1 x) fun a u => by
      by_cases z : a = 0
      · exact z ▸ zero_mem _
      · exact ((d1 a z x).trans (by rw [Finsupp.notMem_support_iff.1 fun c => m (Finset.mem_biUnion.2 ⟨a, u, c⟩)]; rfl)).le
    have z : a ≠ 0 := by rintro rfl; simp [hp.out.ne_zero] at e
    rw [← (Valuation.isEquiv_valuation_valuationSubring (v x)).eq_one_iff_eq_one, map_mul, map_pow, d1 a z, d1 f (fieldElement_ne h), ← exp_nsmul, ← exp_add, exp_eq_one] at e
    exact ⟨-D a x, by simp at e; linarith⟩
  refine finitelyManyClassesModPowers_of_finite_fibres (J := S → ZMod p) (pt p _ L I v h0 pd) (fun f j => ∀ x, j x = D f x) (fun f _ => ⟨_, fun _ => rfl⟩) fun f f' j a a' b b' =>
    ⟨f / f', ⟨(D f - D f').mapRange (· / p) (by simp), fun x => ?_⟩, (mul_div_cancel₀ _ (fieldElement_ne a')).symm⟩
  rw [map_div₀, d1 f (fieldElement_ne a), d1 f' (fieldElement_ne a'), ← exp_sub, Finsupp.mapRange_apply, Int.mul_ediv_cancel', Finsupp.sub_apply]
  by_cases m : x ∈ S
  · exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 ((b' ⟨x, m⟩).symm.trans (b ⟨x, m⟩))
  · exact dvd_sub (k f a x m) (k f' a' x m)
theorem kf_holds : FixedRootsFiniteExtensions := by
  have k : ∀ (p : ℕ) [Fact p.Prime] (L M : Type) [Field L] [Field M] [Algebra L M], (p : L) ≠ 0 → Normal L M → ∀ h : M, (∀ s : M ≃ₐ[L] M, s h = h) →
      (∃ n, p.Coprime n ∧ h ^ n ∈ (algebraMap L M).range) ∧ (h ^ p ∈ (algebraMap L M).range → h ∈ (algebraMap L M).range) := fun p hp L M _ _ _ h0 _ h s => by
    classical
    obtain ⟨q, _⟩ := ExpChar.exists L
    have i := Algebra.IsIntegral.isIntegral (R := L) h
    obtain ⟨n, hn⟩ := (minpoly.natSepDegree_eq_one_iff_pow_mem q).1 (show (minpoly L h).natSepDegree = 1 by
      rw [Polynomial.natSepDegree_eq_of_splits _ (Normal.splits inferInstance h), Finset.card_eq_one]
      refine ⟨h, Finset.eq_singleton_iff_unique_mem.2 ⟨by simp [minpoly.ne_zero i], fun x m => ?_⟩⟩
      obtain ⟨σ, e⟩ := minpoly.exists_algEquiv_of_root' i.isAlgebraic (Polynomial.mem_aroots.1 (Multiset.mem_toFinset.1 m)).2
      rw [← e, s])
    have c : p.Coprime (q ^ n) := Nat.Coprime.pow_right _ ((expChar_is_prime_or_one L q).elim (fun u => (Nat.coprime_primes hp.out u).2 fun e => by
      cases ‹ExpChar L q›
      · exact u.ne_one rfl
      · exact h0 (e ▸ CharP.cast_eq_zero L q)) fun e => e ▸ Nat.coprime_one_right p)
    exact ⟨⟨_, c, hn⟩, fun u => by
      by_cases z : h = 0
      · exact z ▸ zero_mem _
      have := mul_mem (zpow_mem (K := (algebraMap L M).fieldRange) u (p.gcdA (q ^ n))) (zpow_mem (K := (algebraMap L M).fieldRange) hn (p.gcdB (q ^ n)))
      rwa [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add₀ z, ← Nat.gcd_eq_gcd_ab, c, Nat.cast_one, zpow_one] at this⟩
  intro p hp L M _ _ _ h0
  refine ⟨k p L M h0, fun _ => ?_⟩
  let N := IntermediateField.normalClosure L M (AlgebraicClosure M)
  have : NeZero p := ⟨hp.out.ne_zero⟩
  refine finitelyManyClassesModPowers_of_finite_fibres (J := Option ((N ≃ₐ[L] N) → rootsOfUnity p N)) (S' := fun g => ∃ a, g = a ^ p) ⟨{1}, fun f h => ⟨1, by simp, by simpa using h⟩⟩
    (fun f j => ∃ h : N, h ^ p = algebraMap L N f ∧ j.elim (h = 0) fun z => h ≠ 0 ∧ ∀ s, s h = (z s).1 * h) (fun f ⟨h, e⟩ => ?_) ?_
  · have e : algebraMap M N h ^ p = algebraMap L N f := by rw [← map_pow, e, ← IsScalarTower.algebraMap_apply]
    generalize algebraMap M N h = h at e
    by_cases z : h = 0
    · exact ⟨none, h, e, z⟩
    · exact ⟨some fun s => rootsOfUnity.mkOfPowEq (s h / h) (by rw [div_pow, ← map_pow, e, s.commutes, ← e, div_self (pow_ne_zero _ z)]), h, e, z, fun s => (div_mul_cancel₀ _ z).symm⟩
  · rintro f f' (_ | j) - - ⟨h, e, a⟩ ⟨h', e', a'⟩
    · exact ⟨1, ⟨1, by simp⟩, (algebraMap L N).injective (by rw [mul_one, ← e, ← e', show h = 0 from a, show h' = 0 from a'])⟩
    · obtain ⟨b, hb⟩ := (k p L N h0 inferInstance (h / h') fun s => by rw [map_div₀, a.2, a'.2, mul_div_mul_left _ _ (Units.ne_zero _)]).2 ⟨f / f', by rw [div_pow, e, e', map_div₀]⟩
      exact ⟨_, ⟨b, rfl⟩, (algebraMap L N).injective (by rw [map_mul, map_pow, hb, ← e, ← e', ← mul_pow, mul_div_cancel₀ _ a'.1])⟩
end ProPGrothendieck.MarkedExtensions₂
