import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.DifferenceSizes
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.WildIndex.Main

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open ProPGrothendieck.SenTheoryCharts AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Module
variable {p : ℕ} [hp : Fact p.Prime] (E : IntermediateField ℚ_[p] (SenTheoryCharts.Qb p)) [FiniteDimensional ℚ_[p] E]
theorem norm_p_Qb_lt_one : ‖(p : SenTheoryCharts.Qb p)‖ < 1 := norm_prime_algClosure_eq_inv (p := p) ▸ inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hp.1.one_lt)
theorem lattice_exists_surjective_integers_zmod_prime_pow (k : ℕ) : ∃ φ : E → Fin (finrank ℚ_[p] E) → ZMod (p ^ k), (∀ x y : E, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → (φ x = φ y ↔ ‖x - y‖ ≤ ‖(p : SenTheoryCharts.Qb p)‖ ^ k)) ∧ ∀ z, ∃ x, ‖x‖ ≤ 1 ∧ φ x = z := by
  classical
  have ns : ∀ (c : ℤ_[p]) (x : E), ‖c • x‖ = ‖c‖ * ‖x‖ := fun c x => by rw [← algebraMap_smul ℚ_[p], norm_smul]; rfl
  let O : Submodule ℤ_[p] E := ⟨⟨⟨{x | ‖x‖ ≤ 1}, fun {a b} x y => (IsUltrametricDist.norm_add_le_max a.1 b.1).trans (max_le x y)⟩, by simp⟩, fun c x m => (ns c x).trans_le (mul_le_one₀ c.2 (norm_nonneg _) m)⟩
  have : O.IsLattice ℚ_[p] := by
    refine ⟨?_, eq_top_iff.2 fun x _ => ?_⟩
    · let b := finBasis ℚ_[p] E
      obtain ⟨c, hc⟩ := NormedField.exists_lt_norm ℚ_[p] ‖b.equivFunL.toContinuousLinearMap‖
      have c0 := (norm_nonneg _).trans_lt hc
      refine (Submodule.fg_span (Set.finite_range (c • b ·))).of_le fun x m => b.sum_repr x ▸ sum_mem fun i _ => ?_
      have : ‖b.repr x i / c‖ ≤ 1 := by
        rw [norm_div, div_le_one c0]
        exact ((norm_le_pi_norm (b.equivFunL x) i).trans (b.equivFunL.toContinuousLinearMap.unit_le_opNorm x m)).trans hc.le
      obtain ⟨d, hd⟩ : ∃ d : ℤ_[p], algebraMap _ ℚ_[p] d * c = b.repr x i := ⟨⟨_, this⟩, div_mul_cancel₀ _ (norm_pos_iff.1 c0)⟩
      rw [← hd, mul_smul, algebraMap_smul]
      exact Submodule.smul_mem _ d (Submodule.subset_span ⟨i, rfl⟩)
    · obtain ⟨c, hc⟩ := NormedField.exists_lt_norm ℚ_[p] ‖x‖
      have c0 := (norm_nonneg _).trans_lt hc
      rw [← smul_inv_smul₀ (norm_pos_iff.1 c0) x]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (show ‖_‖ ≤ 1 by rw [norm_smul, norm_inv, inv_mul_le_one₀ c0]; exact hc.le))
  have := Submodule.IsLattice.free ℚ_[p] O
  have := Submodule.IsLattice.finite ℚ_[p] O
  let e := (finBasisOfFinrankEq ℤ_[p] O (congrArg Cardinal.toNat (Submodule.IsLattice.rank' ℚ_[p] O) : _ = finrank ℚ_[p] E)).equivFun
  have np : ‖(p : ℤ_[p]) ^ k‖ = ‖(p : SenTheoryCharts.Qb p)‖ ^ k := by rw [norm_pow, norm_prime_algClosure_eq_inv, PadicInt.norm_p]
  refine ⟨fun x i => if h : x ∈ O then PadicInt.toZModPow k (e ⟨x, h⟩ i) else 0, fun x y (a : x ∈ O) (b : y ∈ O) => ?_, fun z => ⟨(e.symm fun i => (z i).val).1, (e.symm _).2, funext fun i => by simp⟩⟩
  simp only [funext_iff, dif_pos a, dif_pos b, ← RingHom.sub_mem_ker_iff, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  refine ⟨fun h => ?_, fun h i => ?_⟩
  · choose c hc using h
    obtain ⟨c, rfl⟩ := e.surjective c
    have : x - y = (p : ℤ_[p]) ^ k • c.1 := congrArg Subtype.val (e.injective (a₁ := ⟨x, a⟩ - ⟨y, b⟩) (a₂ := (p : ℤ_[p]) ^ k • c) (by rw [map_sub, map_smul]; exact funext hc))
    rw [this, ns, np]
    exact mul_le_of_le_one_right (by positivity) c.2
  · obtain ⟨w, hw⟩ : ∃ w, (p : ℤ_[p]) ^ k • w = x - y := ⟨_, (algebraMap_smul ℚ_[p] _ _).symm.trans (smul_inv_smul₀ (by simp [hp.1.ne_zero]) _)⟩
    rw [← hw, ns, np, mul_le_iff_le_one_right (pow_pos norm_prime_algClosure_pos k)] at h
    exact ⟨e ⟨w, h⟩ i, congrFun ((map_sub e _ _).symm.trans ((congrArg e (Subtype.ext hw.symm)).trans (map_smul e _ _))) i⟩
omit [FiniteDimensional ℚ_[p] E] in
theorem exists_pow_prime_eq_of_norm_sub_one_le (p2 : p ≠ 2) {a : SenTheoryCharts.Qb p} (m : a ∈ E) (h : ‖a - 1‖ ≤ ‖(p : SenTheoryCharts.Qb p)‖ ^ 2) : ∃ t ∈ E, t ^ p = a := by
  have p3 : 1 < p - 1 := by have := hp.1.two_le; omega
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (p : SenTheoryCharts.Qb p) (one_pos.trans p3)
  replace hc := (norm_pow _ _).symm.trans (congrArg norm hc)
  have c1 := (pow_lt_one_iff_of_nonneg (norm_nonneg c) (by omega)).1 (hc.trans_lt norm_p_Qb_lt_one)
  have c0 : 0 < ‖c‖ := (norm_nonneg c).lt_of_ne fun o => by rw [← o, zero_pow (by omega)] at hc; exact norm_prime_algClosure_pos.ne hc
  obtain ⟨z, rfl⟩ := IsAlgClosed.exists_pow_nat_eq a hp.1.pos
  obtain ⟨ζ, q⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (SenTheoryCharts.Qb p) p
  have e := congrArg (‖Polynomial.eval 1 ·‖) (X_pow_sub_C_eq_prod q hp.1.pos (rfl : z ^ p = _))
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, one_pow, Polynomial.eval_prod, norm_prod] at e
  obtain ⟨i, -, l⟩ : ∃ i ∈ Finset.range p, ‖1 - ζ ^ i * z‖ < ‖c‖ := by
    by_contra! n
    have := Finset.prod_le_prod₀ (fun _ _ => c0.le) n
    rw [← e, norm_sub_rev, Finset.prod_const, Finset.card_range] at this
    exact (this.trans h).not_gt (by rw [← hc, ← pow_mul]; exact pow_lt_pow_right_of_lt_one₀ c0 c1 (by omega))
  have w : (ζ ^ i * z) ^ p = z ^ p := by rw [mul_pow, pow_right_comm, q.pow_eq_one, one_pow, one_mul]
  generalize ζ ^ i * z = t at l w
  have t1 := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := t - 1) (y := 1) (by rw [norm_sub_rev, norm_one]; exact (l.trans c1).ne)
  rw [sub_add_cancel, norm_sub_rev, norm_one, max_eq_right (l.trans c1).le] at t1
  have t0 : t ≠ 0 := norm_ne_zero_iff.1 (t1 ▸ one_ne_zero)
  refine ⟨t, mem_of_fixed_by_fixingSubgroup E fun σ o => (div_eq_one_iff_eq t0).1 (ne_far hc (by rw [div_pow, ← map_pow, w, show σ _ = _ from o ⟨_, m⟩]; exact div_self (w.symm.trans_ne (pow_ne_zero _ t0))) ?_), w⟩
  rw [div_sub_one t0, norm_div, t1, div_one, show σ t - t = σ (t - 1) + (1 - t) by simp]
  exact ne_lt (by rwa [isom_bar, norm_sub_rev]) l
theorem exists_invariant_classes_mod_pow_prime (p2 : p ≠ 2) : ∃ c : SenTheoryCharts.Qb p → ZMod p × (Fin (finrank ℚ_[p] E) → ZMod (p ^ 2)), ∀ w ∈ E, ∀ w' ∈ E, w ≠ 0 → w' ≠ 0 → c w = c w' → ∃ t ∈ E, w = w' * t ^ p := by
  classical
  obtain ⟨π, m, π0, -, al⟩ := ne_unif E
  obtain ⟨φ, h, -⟩ := lattice_exists_surjective_integers_zmod_prime_pow E 2
  choose! k hk using al
  have n : ∀ w ∈ E, w ≠ 0 → ‖w / π ^ k w‖ = 1 := fun w a b => by rw [norm_div, norm_zpow, ← hk w a b, div_self (norm_ne_zero_iff.2 b)]
  refine ⟨fun w => (k w, if a : w ∈ E then φ ⟨_, div_mem a (zpow_mem m (k w))⟩ else 0), fun w a w' a' b b' e => ?_⟩
  simp only [Prod.mk.injEq, dif_pos a, dif_pos a'] at e
  obtain ⟨j, hj⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e.1.symm
  have p0 := norm_pos_iff.1 π0
  obtain ⟨t, mt, ht⟩ := exists_pow_prime_eq_of_norm_sub_one_le E p2 (div_mem (div_mem a (zpow_mem m (k w))) (div_mem a' (zpow_mem m (k w')))) (by
    rw [div_sub_one (div_ne_zero b' (zpow_ne_zero _ p0)), norm_div, n _ a' b', div_one]; exact (h ⟨_, div_mem a (zpow_mem m _)⟩ ⟨_, div_mem a' (zpow_mem m _)⟩ (n _ a b).le (n _ a' b').le).1 e.2)
  refine ⟨_, mul_mem mt (zpow_mem m j), ?_⟩
  rw [mul_pow, ht, ← zpow_natCast, ← zpow_mul, mul_comm j, ← hj, zpow_sub₀ p0]
  field_simp
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem fixedUnitClasses_holds : FixedUnitClasses := by
  classical
  intro p hp p2 K γ S _ h
  let F := IntermediateField.fixedField (Subgroup.zpowers γ)
  have : FiniteDimensional ℚ_[p] (F.map K.val) := (F.equivMap K.val).toLinearEquiv.finiteDimensional
  obtain ⟨c, hc⟩ := exists_invariant_classes_mod_pow_prime (F.map K.val) p2
  have rk : finrank ℚ_[p] (F.map K.val) * orderOf γ = finrank ℚ_[p] K := by
    rw [← (F.equivMap K.val).toLinearEquiv.finrank_eq, ← Nat.card_zpowers, ← IntermediateField.finrank_fixedField_eq_card, finrank_mul_finrank]
  have : IsGalois F K := IsGalois.of_fixed_field K (Subgroup.zpowers γ)
  let e := IntermediateField.subgroupEquivAlgEquiv (Subgroup.zpowers γ)
  let g := e ⟨γ, Subgroup.mem_zpowers γ⟩
  have hg : ∀ x, x ∈ Subgroup.zpowers g := e.surjective.forall.2 fun ⟨_, n, rfl⟩ => ⟨n, (map_zpow e _ n).symm⟩
  have : IsCyclic Gal(K/F) := ⟨g, hg⟩
  choose! y hy using fun x m => (h x m).1
  have y0 : ∀ x ∈ S, y x ≠ 0 := fun x m o => by simpa [o, hp.1.ne_zero] using hy x m
  have ex : ∀ x ∈ S, ∀ x' ∈ S, Algebra.norm F (y x) = Algebra.norm F (y x') → ∃ z : Kˣ, (x / x' * z ^ p).1 ∈ F := fun x m x' m' o => by
    obtain ⟨z, hz⟩ := groupCohomology.exists_div_of_norm_eq_one hg (x := y x / y x') (mul_right_cancel₀ (Algebra.norm_ne_zero_iff.2 (y0 x' m')) (by rw [← map_mul, div_mul_cancel₀ _ (y0 x' m'), o, one_mul]))
    refine ⟨z, (IntermediateField.mem_fixedField_iff _ _).2 (Subgroup.zpowers_le (H := MulAction.stabilizer _ _) |>.2 (show γ _ = _ from ?_))⟩
    replace hz : (z / γ z : K) ^ p = _ := congrArg (· ^ p) hz
    have := (map_ne_zero γ).2 z.ne_zero
    have := y0 x' m'
    simp only [Units.val_mul, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val, map_mul, map_div₀, map_pow, hy x m, hy x' m']
    rw [div_pow, div_pow] at hz
    field_simp at hz ⊢
    linear_combination -hz
  let ν := fun x => Algebra.norm F (y x)
  have i1 := fun x (m : x ∈ S) => Function.invFunOn_pos (f := ν) (s := (S : Set Kˣ)) ⟨x, m, rfl⟩
  choose! z hz using fun x m => ex x m _ (i1 x m).1 (i1 x m).2.symm
  have := Finset.card_le_card_of_injOn (s := S) (t := (Polynomial.nthRoots p (1 : F)).toFinset ×ˢ Finset.univ) (fun x => (ν x, c (x / Function.invFunOn ν S (ν x) * z x ^ p).1.1)) (fun x m => by
    have := congrArg (Algebra.norm F) (hy x m)
    rw [show γ x = g x from rfl, Algebra.norm_eq_of_algEquiv, map_mul, map_pow, left_eq_mul₀ (Algebra.norm_ne_zero_iff.2 x.ne_zero)] at this
    simpa [Polynomial.mem_nthRoots hp.1.pos] using this) fun x m x' m' o => by
      obtain ⟨o1, o2⟩ := Prod.mk.inj o
      obtain ⟨_, ⟨t, -, rfl⟩, ht⟩ := hc _ ⟨_, hz x m, rfl⟩ _ ⟨_, hz x' m', rfl⟩ ((map_ne_zero K.val).2 (Units.ne_zero _)) ((map_ne_zero K.val).2 (Units.ne_zero _)) o2
      rw [← map_pow, ← map_mul] at ht
      replace ht := K.val.injective ht
      have t0 : t ≠ 0 := fun q => Units.ne_zero _ (by rwa [q, zero_pow hp.1.ne_zero, mul_zero] at ht)
      replace ht : _ = _ * Units.mk0 t t0 ^ p := Units.ext ht
      refine (h x m).2 x' m' (z x' * Units.mk0 t t0 / z x) ?_
      rw [o1, div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, div_left_inj] at ht
      rw [div_pow, mul_pow, ← mul_div_assoc, ← mul_assoc, ← ht, mul_div_cancel_right]
  rw [Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_fun, ZMod.card, ZMod.card, Fintype.card_fin] at this
  refine (Nat.pow_le_pow_left (this.trans (Nat.mul_le_mul_right _ ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)))) _).trans_eq ?_
  rw [← rk]; ring
end ProPGrothendieck.CurvesOverTowers
