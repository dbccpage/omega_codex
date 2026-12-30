import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.ClassesWithoutForms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.LargeGroupOfPairs.IntegersModuloPrimePower

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Polynomial Multiplicative
open scoped Topology Classical
section
variable {K : Type} [Field K] {N : ℕ} {ζ : K}
theorem dvd_sub_of_primitiveRoot_zpow_mul_eq (h : IsPrimitiveRoot ζ N) (n : N ≠ 0) {a b : ℤ} {y : K} (y0 : y ≠ 0) (e : ζ ^ a * y = ζ ^ b * y) : (N : ℤ) ∣ a - b :=
  (h.zpow_eq_one_iff_dvd _).1 (by rw [zpow_sub₀ (h.ne_zero n), mul_right_cancel₀ y0 e, div_self (zpow_ne_zero _ (h.ne_zero n))])
theorem exists_eq_primitiveRoot_zpow_mul_of_pow_eq (h : IsPrimitiveRoot ζ N) (n : N ≠ 0) {y z : K} (y0 : y ≠ 0) (e : z ^ N = y ^ N) : ∃ a : ℤ, z = ζ ^ a * y :=
  have : NeZero N := ⟨n⟩; (h.eq_pow_of_pow_eq_one (ξ := z / y) (by rw [div_pow, e, div_self (pow_ne_zero _ y0)])).elim fun i o => ⟨i, by rw [zpow_natCast, o.2, div_mul_cancel₀ _ y0]⟩
theorem prod_nthRootsFinset_one_sub [IsAlgClosed K] (h : IsPrimitiveRoot ζ N) (n : N ≠ 0) {η : K} (e : η ≠ 0) : ∏ x ∈ nthRootsFinset N η, (1 - x) = 1 - η := by
  have := congrArg (eval 1) ((IsAlgClosed.splits (X ^ N - C η)).eq_prod_roots_of_monic (monic_X_pow_sub_C η n))
  rw [nthRootsFinset_def, ← Multiset.toFinset_eq (h.nthRoots_nodup e), Finset.prod_mk, nthRoots]
  simpa [eval_multiset_prod] using this.symm
end
variable {p : ℕ} [hp : Fact p.Prime] {ζ : SenTheoryCharts.Qb p} {s : ℕ} (h : IsPrimitiveRoot ζ (p ^ (s + 1)))
include h
theorem norm_one_sub_primitiveRoot_pow_totient₂ : ‖1 - ζ‖ ^ (p ^ (s + 1)).totient = ‖(p : SenTheoryCharts.Qb p)‖ := by
  have n0 := pow_pos hp.1.pos (s + 1)
  have : NeZero (p ^ (s + 1)) := ⟨n0.ne'⟩
  have le : ∀ {a b : SenTheoryCharts.Qb p}, IsPrimitiveRoot a (p ^ (s + 1)) → IsPrimitiveRoot b (p ^ (s + 1)) → ‖1 - b‖ ≤ ‖1 - a‖ := fun {a b} u v => by
    obtain ⟨i, -, rfl⟩ := u.eq_pow_of_pow_eq_one v.pow_eq_one
    exact i.rec (by simp) fun i ih => (congrArg norm (by rw [pow_succ]; ring)).trans_le ((IsUltrametricDist.norm_add_le_max (1 - a) (a * (1 - a ^ i))).trans (max_le le_rfl (by rwa [norm_mul, (u.isOfFinOrder n0.ne').norm_eq_one, one_mul])))
  rw [← eval_one_cyclotomic_prime_pow (R := SenTheoryCharts.Qb p) s, cyclotomic_eq_prod_X_sub_primitiveRoots h, eval_prod, norm_prod, ← h.card_primitiveRoots, ← Finset.prod_const]
  exact Finset.prod_congr rfl fun a m => by simpa using (le ((mem_primitiveRoots n0).1 m) h).antisymm (le h ((mem_primitiveRoots n0).1 m))
theorem exists_kummer_class_one_sub_primitiveRoot : ∃ (E : padicAbsGaloisGroup p → ℤ_[p]) (y : SenTheoryCharts.Qb p), y ^ p ^ (s + 1) = 1 - ζ ∧ (∀ n : ℕ, ∀ᶠ σ in 𝓝 1, (p : ℤ_[p]) ^ n ∣ E σ) ∧ ∀ σ, σ ζ = ζ → (∃ a : ℤ, σ y = ζ ^ a * y ∧ PadicInt.toZModPow (s + 1) (E σ) = a) ∧ ∀ τ, τ ζ = ζ → E (τ * σ) = E τ + E σ := by
  have p0 := fun k => pow_ne_zero k hp.1.ne_zero
  obtain ⟨Z, hZ⟩ : ∃ Z : ℕ → Finset (SenTheoryCharts.Qb p), ∀ k x, x ∈ Z k ↔ x ^ p ^ k = ζ := ⟨_, fun k x => mem_nthRootsFinset (p0 k).bot_lt ζ⟩
  have pr : ∀ k, ∀ x ∈ Z k, IsPrimitiveRoot x (p ^ (k + s + 1)) := fun k x m => (orderOf_eq_prime_pow (x := x) (p := p) (n := k + s) (by
    rw [pow_add, pow_mul, (hZ k x).1 m]; exact h.pow_ne_one_of_pos_of_lt (p0 s) (Nat.pow_lt_pow_succ hp.1.one_lt)) (by rw [add_assoc, pow_add, pow_mul, (hZ k x).1 m, h.pow_eq_one])) ▸ IsPrimitiveRoot.orderOf x
  have st : ∀ σ : padicAbsGaloisGroup p, σ ζ = ζ → ∀ k x, x ∈ Z k ↔ σ x ∈ Z k := fun σ o k x => by rw [hZ, hZ, ← map_pow, ← σ.injective.eq_iff, o]
  have sm : ∀ σ : padicAbsGaloisGroup p, σ ζ = ζ → ∀ k (f : _ → ℤ), ∑ x ∈ Z k, f (σ x) = ∑ x ∈ Z k, f x := fun σ o k f => Finset.sum_equiv σ.toEquiv (st σ o k) fun _ _ => rfl
  choose y hy using fun k (x : SenTheoryCharts.Qb p) => IsAlgClosed.exists_pow_nat_eq (1 - x) (p0 (k + s + 1)).bot_lt
  have y0 : ∀ k, ∀ x ∈ Z k, y k x ≠ 0 := fun k x m o => (pr k x m).ne_one (Nat.one_lt_pow (by omega) hp.1.one_lt) (sub_eq_zero.1 ((hy k x).symm.trans (by rw [o, zero_pow (p0 _)]))).symm
  choose! c hc using fun k (σ : padicAbsGaloisGroup p) (o : σ ζ = ζ) x (m : x ∈ Z k) => exists_eq_primitiveRoot_zpow_mul_of_pow_eq (pr k _ ((st σ o k x).1 m)) (p0 _) (y0 k _ ((st σ o k x).1 m)) (z := σ (y k x)) (by rw [← map_pow, hy, hy, map_sub, map_one])
  obtain ⟨e, he⟩ : ∃ e : padicAbsGaloisGroup p → ℕ → ℤ, ∀ σ k, e σ k = if σ ζ = ζ then ∑ x ∈ Z k, c k σ x else 0 := ⟨_, fun _ _ => rfl⟩
  have cp : ∀ σ k, (p : ℤ) ^ (k + s + 1) ∣ e σ (k + 1) - e σ k := fun σ k => by
    rw [he, he]
    split_ifs with o
    swap
    · simp
    have fb : ∀ η ∈ Z k, (Z (k + 1)).filter (· ^ p = η) = nthRootsFinset p η := fun η m => Finset.ext fun x => by
      rw [Finset.mem_filter, mem_nthRootsFinset hp.1.pos, and_iff_right_iff_imp, hZ, pow_succ', pow_mul]; exact fun v => v ▸ (hZ k η).1 m
    choose! d hd using fun η (m : η ∈ Z k) => exists_eq_primitiveRoot_zpow_mul_of_pow_eq (pr k η m) (p0 _) (y0 k η m) (z := ∏ x ∈ nthRootsFinset p η, y (k + 1) x ^ p) (by
      rw [hy, ← prod_nthRootsFinset_one_sub (h.pow (p0 _).bot_lt (pow_succ p s)) hp.1.ne_zero ((pr k η m).ne_zero (p0 _)), ← Finset.prod_pow]
      exact Finset.prod_congr rfl fun x _ => by rw [← pow_mul, ← pow_succ', ← hy (k + 1), add_right_comm k 1 s])
    rw [← Finset.sum_fiberwise_of_maps_to (g := (· ^ p)) (t := Z k) fun x m => (hZ _ _).2 (by rw [← pow_mul, ← pow_succ', (hZ _ x).1 m]), ← add_sub_add_right_eq_sub _ _ (∑ x ∈ Z k, d x)]
    nth_rewrite 1 [← sm σ o k d]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Nat.cast_pow]
    refine Finset.dvd_sum fun η m => dvd_sub_of_primitiveRoot_zpow_mul_eq (pr k _ ((st σ o k η).1 m)) (p0 _) (y0 k _ ((st σ o k η).1 m)) ?_
    have z := (pr k _ ((st σ o k η).1 m)).ne_zero (p0 _)
    rw [zpow_add₀ z, zpow_add₀ z, mul_assoc, ← hd _ ((st σ o k η).1 m), mul_right_comm, ← hc k σ o η m, ← map_zpow₀ σ η (d η), ← map_mul, mul_comm (y k η), ← hd η m, map_prod, fb η m,
      ← Finset.prod_equiv σ.toEquiv (s := nthRootsFinset p η) (f := fun x => y (k + 1) (σ x) ^ p) (fun x => by simp only [mem_nthRootsFinset hp.1.pos]; exact σ.injective.eq_iff.symm.trans (by rw [map_pow]; rfl)) fun _ _ => rfl,
      show ∀ (t : Finset (SenTheoryCharts.Qb p)) (f : _ → ℤ), σ η ^ ∑ x ∈ t, f x = ∏ x ∈ t, σ η ^ f x from fun t f => t.induction_on (by simp) fun a t n i => by rw [Finset.sum_insert n, Finset.prod_insert n, zpow_add₀ z, i], ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x v => ?_
    obtain ⟨v', rfl⟩ := Finset.mem_filter.1 ((fb η m).ge v)
    rw [map_pow, map_pow, hc _ σ o x v', mul_pow, ← zpow_natCast, ← zpow_natCast (_ ^ _), zpow_comm]
  have cq := fun σ k => (pow_dvd_pow (p : ℤ) (by omega : k ≤ k + s + 1)).trans (cp σ k)
  have tz := fun σ => PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub _ p (cq σ)
  have up : ∀ {k n : ℕ} {a b : ℤ}, n ≤ k + s + 1 → ((p ^ (k + s + 1) : ℕ) : ℤ) ∣ a - b → (a : ZMod (p ^ n)) = b := fun l o => ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 ((Int.natCast_dvd_natCast.2 (pow_dvd_pow p l)).trans o)).symm
  have z0 : ζ ∈ Z 0 := (hZ _ _).2 (by simp)
  refine ⟨fun σ => PadicInt.ofIntSeq _ (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub _ p (cq σ)), y 0 ζ, by simpa using hy 0 ζ, fun n => ?_, fun σ o => ⟨⟨_, (hc 0 σ o ζ z0).trans (by rw [o]), (tz σ _).trans ?_⟩, fun τ w => PadicInt.ext_of_toZModPow.1 fun n => ?_⟩⟩
  · have fx : ∀ x : SenTheoryCharts.Qb p, ∀ᶠ σ : padicAbsGaloisGroup p in 𝓝 1, σ x = x := fun x => (stabilizer_isOpen_of_isIntegral x).mem_nhds (one_mem _)
    filter_upwards [fx ζ, (eventually_all_finset (Z n)).2 fun x _ => (fx x).and (fx (y n x))] with σ o w
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, tz, he, if_pos o, Int.cast_sum]
    exact Finset.sum_eq_zero fun x m => (up (by omega) (dvd_sub_of_primitiveRoot_zpow_mul_eq (pr n x m) (p0 _) (y0 n x m) (b := 0) (by simpa [w x m] using (hc n σ o x m).symm))).trans Int.cast_zero
  · have : ∀ k, (e σ k : ZMod (p ^ (s + 1))) = e σ 0 := fun k => k.rec rfl fun k ih => (up (by omega) (by simpa using cp σ k)).trans ih
    rw [this, he, if_pos o, show Z 0 = {ζ} from Finset.ext fun x => by simp [hZ], Finset.sum_singleton]
  have v : (τ * σ) ζ = ζ := (congrArg τ o).trans w
  rw [map_add, tz, tz, tz, he, he, he, if_pos o, if_pos w, if_pos v, ← sm σ o n (c n τ), ← Int.cast_add, ← Finset.sum_add_distrib]
  refine up (k := n) (by omega) ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun x m => dvd_sub_of_primitiveRoot_zpow_mul_eq (pr n _ ((st _ v n x).1 m)) (p0 _) (y0 n _ ((st _ v n x).1 m)) ?_
  rw [← hc n _ v x m, AlgEquiv.mul_apply, hc n σ o x m, map_mul, map_zpow₀, hc n τ w _ ((st σ o n x).1 m), zpow_add₀ ((pr n _ ((st _ v n x).1 m)).ne_zero (p0 _)), mul_left_comm, mul_assoc]
  rfl
omit h
theorem exists_norm_pow_eq_norm_prime_zpow_of_fixed (H : Subgroup (padicAbsGaloisGroup p)) {n} (d : H.index ∣ n) (n0 : n ≠ 0) {t : SenTheoryCharts.Qb p} (t0 : t ≠ 0) (o : ∀ σ ∈ H, σ t = t) : ∃ k : ℤ, ‖t‖ ^ n = ‖(p : SenTheoryCharts.Qb p)‖ ^ k := by
  obtain ⟨m, rfl⟩ := d
  obtain ⟨w, a, b⟩ := exists_fixed_norm_eq_pow_relIndex ⊤ H (H.relIndex_top_right ▸ left_ne_zero_of_mul n0) fun σ _ => o σ
  obtain ⟨k, e⟩ := ne_disc (norm_ne_zero_iff.1 (b ▸ pow_ne_zero _ (norm_ne_zero_iff.2 t0))) fun σ _ => a σ trivial
  exact ⟨k * m, by rw [pow_mul, ← H.relIndex_top_right, ← b, e, zpow_mul, zpow_natCast]⟩
omit hp in
theorem padicCharacterExistence_holds : PadicCharacterExistence := by
  intro p hp _ U
  have ij := zpow_right_injective₀ (norm_prime_algClosure_pos (p := p)) norm_p_Qb_lt_one.ne
  obtain ⟨s, hs⟩ : ∃ s, U.toSubgroup.index = s := ⟨_, rfl⟩
  have s0 : s ≠ 0 := hs ▸ U.toSubgroup.relIndex_top_right ▸ relIndex_ne_zero_of_isOpen_galois U.isOpen ⊤
  have n0 := pow_ne_zero (s + 1) hp.1.ne_zero
  have : NeZero (p ^ (s + 1)) := ⟨n0⟩
  obtain ⟨ζ, h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (SenTheoryCharts.Qb p) (p ^ (s + 1))
  have z1 : 1 - ζ ≠ 0 := sub_ne_zero.2 (h.ne_one (Nat.one_lt_pow s.succ_ne_zero hp.1.one_lt)).symm
  obtain ⟨δ, d1, d2⟩ : ∃ δ ∈ U, δ ζ ≠ ζ := by
    by_contra! o
    obtain ⟨k, e⟩ := exists_norm_pow_eq_norm_prime_zpow_of_fixed U.toSubgroup hs.dvd s0 z1 fun σ m => by rw [map_sub, map_one, o σ m]
    have := ij (a₁ := s) (a₂ := k * (p ^ (s + 1)).totient) (by beta_reduce; rw [zpow_mul, ← e, zpow_natCast, zpow_natCast, pow_right_comm, norm_one_sub_primitiveRoot_pow_totient₂ h])
    exact (Nat.le_of_dvd s0.bot_lt ((Nat.totient_prime_pow_succ hp.1 s ▸ Dvd.intro _ rfl : p ^ s ∣ _).trans (Int.natCast_dvd_natCast.1 (Dvd.intro_left _ this.symm)))).not_gt (Nat.lt_pow_self hp.1.one_lt)
  obtain ⟨E, y, y1, c, e⟩ := exists_kummer_class_one_sub_primitiveRoot h
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U.isOpen.inter (stabilizer_isOpen_of_isIntegral ζ)) ⟨U.one_mem, one_mem _⟩
  have pw : ∀ σ, σ ζ = ζ → ∀ n : ℕ, E (σ ^ n) = n * E σ := fun σ o n => n.rec (by simpa using (e 1 rfl).2 1 rfl) fun n ih => by
    rw [pow_succ, (e σ o).2 _ ((MulAction.stabilizer (padicAbsGaloisGroup p) ζ).pow_mem o n), ih]; push_cast; ring
  refine ⟨N, .mk' (fun σ => ofAdd (E σ)) fun a b => congrArg ofAdd ((e _ (hN b.2).2).2 _ (hN a.2).2), fun _ m => (hN m).1, continuous_of_continuousAt_one _ ?_, δ, d1, by_contra fun o => d2 ?_⟩
  · rw [ContinuousAt, map_one]
    refine (show Tendsto E (𝓝 1) (𝓝 0) from Metric.tendsto_nhds.2 fun ε l => (PadicInt.exists_pow_neg_lt p l).elim fun n u => (c n).mono fun σ v => ?_).comp continuous_subtype_val.continuousAt
    exact (dist_zero_right _).trans_lt (((PadicInt.norm_le_pow_iff_mem_span_pow _ n).2 (Ideal.mem_span_singleton.2 v)).trans_lt u)
  obtain ⟨χ, -, hχ⟩ := h.eq_pow_of_pow_eq_one (h.map_of_injective δ.injective).pow_eq_one
  have y0 : y ≠ 0 := fun z => z1 (by rw [← y1, z, zero_pow n0])
  obtain ⟨k, w⟩ := exists_norm_pow_eq_norm_prime_zpow_of_fixed (h.autToPow ℚ_[p]).ker (n := (p ^ (s + 1)).totient) (by rw [Subgroup.index_ker, ← ZMod.card_units_eq_totient, ← Nat.card_eq_fintype_card]; exact Subgroup.card_subgroup_dvd_card _) (Nat.totient_pos.2 n0.bot_lt).ne'
    (div_ne_zero ((map_ne_zero δ).2 y0) (pow_ne_zero χ y0)) fun σ m => by
      have u : σ ζ = ζ := by rw [← h.autToPow_spec ℚ_[p] σ, show h.autToPow ℚ_[p] σ = 1 from m, Units.val_one, ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod _ h.pow_eq_one, pow_one]
      have v : (δ⁻¹ * σ * δ) ζ = ζ := δ.symm_apply_eq.2 (show σ (δ ζ) = δ ζ by rw [← hχ, map_pow, u])
      have i0 : N.toSubgroup.index ≠ 0 := N.toSubgroup.relIndex_top_right ▸ relIndex_ne_zero_of_isOpen_galois N.isOpen ⊤
      have : E (σ ^ _) = E ((δ⁻¹ * σ * δ) ^ _) := not_not.1 fun n => o ⟨⟨_, N.toSubgroup.pow_index_mem σ⟩, ⟨_, N.toSubgroup.pow_index_mem _⟩, by simpa using (conj_pow (a := δ⁻¹)).symm, n⟩
      rw [pw _ u, pw _ v, mul_right_inj' (Nat.cast_ne_zero.2 i0)] at this
      obtain ⟨⟨a, a1, a2⟩, b, b1, b2⟩ := And.intro (e _ u).1 (e _ v).1
      obtain ⟨j, rfl⟩ : ∃ j, b = a + (p ^ (s + 1) : ℕ) * j := ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (a2.symm.trans (this ▸ b2))).imp fun j o => eq_add_of_sub_eq' o
      rw [zpow_add₀ (h.ne_zero n0), zpow_mul, zpow_natCast, h.pow_eq_one, one_zpow, mul_one] at b1
      rw [map_div₀, map_pow, a1, show σ (δ y) = _ from δ.symm_apply_eq.1 b1, map_mul, map_zpow₀, ← hχ, mul_pow, ← zpow_natCast, ← zpow_natCast (_ ^ _), zpow_comm, mul_div_mul_left _ _ (zpow_ne_zero _ (zpow_ne_zero _ (h.ne_zero n0)))]
  have := ij (a₁ := 1 - χ) (a₂ := k * (p ^ (s + 1) : ℕ)) (by
    beta_reduce
    rw [zpow_mul, ← w, zpow_natCast, pow_right_comm, ← norm_pow, div_pow, ← map_pow, pow_right_comm, y1, norm_div, div_pow, map_sub, map_one, norm_one_sub_primitiveRoot_pow_totient₂ (h.map_of_injective δ.injective), norm_pow, pow_right_comm, norm_one_sub_primitiveRoot_pow_totient₂ h, zpow_sub₀ norm_prime_algClosure_pos.ne', zpow_one, zpow_natCast])
  rw [← hχ, ← zpow_natCast, show (χ : ℤ) = 1 - (p ^ (s + 1) : ℕ) * k by linear_combination -this, zpow_sub₀ (h.ne_zero n0), zpow_mul, zpow_natCast, h.pow_eq_one]
  simp
end ProPGrothendieck.CurvesOverTowers
