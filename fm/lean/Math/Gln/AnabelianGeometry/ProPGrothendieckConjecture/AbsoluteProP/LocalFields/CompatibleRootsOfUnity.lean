import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFields.RootOfUnityCharacters
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFields.InertiaFixedRoots

namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open PadicInt Multiplicative
variable {p : ℕ} [hp : Fact p.Prime]
theorem s0_seq (z : (Qb p)ˣ) : ∃ a : ℕ → (Qb p)ˣ, a 0 = z ∧ ∀ n, a (n + 1) ^ p = a n := by
  choose r hr using exists_units_pow_eq (p := p) p hp.out.ne_zero
  exact ⟨fun n => r^[n] z, rfl, fun n => by simp only [Function.iterate_succ_apply', hr]⟩
theorem pow_prime_pow_eq_of_compatible {a : ℕ → (Qb p)ˣ} (h : ∀ n, a (n + 1) ^ p = a n) (n : ℕ) : a n ^ p ^ n = a 0 := by
  induction n with
  | zero => simp
  | succ n i => rw [pow_succ', pow_mul, h, i]
theorem s0_zeta : ∃ ζ : ℕ → (Qb p)ˣ, ∀ n, orderOf (ζ n) = p ^ n ∧ ζ (n + 1) ^ p = ζ n := by
  obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qb p) p
  have h := hξ.isUnit_unit hp.out.ne_zero
  obtain ⟨a, a0, ha⟩ := s0_seq (hξ.isUnit hp.out.ne_zero).unit
  refine ⟨fun n => n.casesOn 1 a, fun n => ?_⟩
  cases n with
  | zero => exact ⟨by simp, (congrArg (· ^ p) a0).trans h.pow_eq_one⟩
  | succ n =>
    refine ⟨orderOf_eq_prime_pow (x := a n) ?_ ?_, ha n⟩
    · rw [pow_prime_pow_eq_of_compatible ha, a0]; exact h.ne_one hp.out.one_lt
    · rw [pow_succ, pow_mul, pow_prime_pow_eq_of_compatible ha, a0, h.pow_eq_one]
theorem s0_ex : ∃ e : ℕ → AddChar ℤ_[p] (Qb p)ˣ, (∀ n x, e n x ^ p ^ n = 1) ∧ (∀ n x y, e n x = e n y → toZModPow n x = toZModPow n y) ∧ (∀ n (g : G0 p) x, g • e n x = e n (ch g * x)) ∧
    ∀ a : ℕ → (Qb p)ˣ, a 0 = 1 → (∀ n, a (n + 1) ^ p = a n) → ∃ x, ∀ n, e n x = a n := by
  obtain ⟨ζ, h⟩ := s0_zeta (p := p)
  have o : ∀ n, ζ n ^ p ^ n = 1 := fun n => (h n).1 ▸ pow_orderOf_eq_one _
  have q : ∀ n a b : ℕ, ζ n ^ a = ζ n ^ b ↔ (a : ZMod (p ^ n)) = b := fun n a b => by rw [pow_eq_pow_iff_modEq, (h n).1, ZMod.natCast_eq_natCast_iff]
  let e : ℕ → AddChar ℤ_[p] (Qb p)ˣ := fun n => (AddChar.zmodChar (p ^ n) (o n)).compAddMonoidHom (toZModPow n).toAddMonoidHom
  have d : ∀ n x, e n x = ζ n ^ (toZModPow n x).val := fun _ _ => rfl
  refine ⟨e, fun n x => by rw [d, pow_right_comm, o, one_pow], fun n x y k => by simpa using (q n _ _).1 k, fun n g x => ?_, fun a a0 ha => ?_⟩
  · have : g • ζ n = ζ n ^ (toZModPow n (ch g)).val := Units.ext <| (cyclotomicCharacter.spec p g.toRingEquiv (ζ n).1 (by simpa using congrArg Units.val (o n))).trans (Units.val_pow_eq_pow_val _ _).symm
    rw [d, d, smul_pow', this, ← pow_mul, q]
    simp
  · have : ∀ n, ∃ i, ζ n ^ i = a n := fun n =>
      let ⟨i, _, k⟩ := (IsPrimitiveRoot.iff_orderOf.2 (h n).1).eq_pow_of_mem_rootsOfUnity (ξ := a n) ((pow_prime_pow_eq_of_compatible ha n).trans a0); ⟨i, k⟩
    choose i hi using this
    have dv : ∀ n, (p : ℤ) ^ n ∣ (i (n + 1) : ℤ) - i n := fun n => by
      have : ζ n ^ i n = ζ n ^ i (n + 1) := by rw [hi, ← ha, ← hi, pow_right_comm, (h n).2]
      exact_mod_cast ((ZMod.natCast_eq_natCast_iff _ _ _).1 ((q n _ _).1 this)).dvd
    refine ⟨ofIntSeq _ (isCauSeq_padicNorm_of_pow_dvd_sub (fun n => (i n : ℤ)) p dv), fun n => ?_⟩
    rw [d, toZModPow_ofIntSeq_of_pow_dvd_sub (fun n => (i n : ℤ)) p dv, ← hi, q]
    simp
theorem continuous_of_toZModPow_eventually_eq {X : Type} [TopologicalSpace X] (k : X → ℤ_[p]) (h : ∀ n x, ∀ᶠ y in nhds x, toZModPow n (k y) = toZModPow n (k x)) : Continuous k := by
  refine continuous_iff_continuousAt.2 fun x => Metric.continuousAt_iff'.2 fun ε hε => ?_
  obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt p hε
  refine (h n x).mono fun y e => lt_of_le_of_lt ?_ hn
  rw [dist_eq_norm, norm_le_pow_iff_mem_span_pow, ← ker_toZModPow, RingHom.mem_ker, map_sub, e, sub_self]
theorem norm_pow_prime_pow_sub_one_le₄ {H : Subgroup (G0 p)} {π : Qb p} (u : IsUniformizerOfFixedField H π) {z : Qb p} (f : IsFixedBySubgroup₅ H z) (r : ‖z - 1‖ < 1) (m : ℕ) : ‖z ^ p ^ m - 1‖ ≤ ‖π‖ ^ m := by
  obtain ⟨-, u0, u1, u2⟩ := u
  have c := norm_pos_iff.2 u0
  have d : ∀ x, IsFixedBySubgroup₅ H x → ‖x‖ < 1 → ‖x‖ ≤ ‖π‖ := fun x a b => by
    obtain rfl | x0 := eq_or_ne x 0
    · simp
    obtain ⟨k, e⟩ := u2 x x0 a
    rw [e, zpow_lt_one_iff_right_of_lt_one₀ c u1] at b
    exact e.trans_le ((zpow_le_zpow_right_of_le_one₀ c u1.le b).trans_eq (zpow_one _))
  have s := d _ (fun g o => by rw [map_sub, map_one, f g o]) r
  induction m with
  | zero => simpa using r.le
  | succ m i =>
    have a := (norm_pow_sub_one_and_geom_sum_le r.le (p ^ m)).1
    rw [pow_succ, pow_mul, ← mul_geom_sum, norm_mul, pow_succ]
    refine mul_le_mul i ?_ (norm_nonneg _) (pow_nonneg c.le _)
    rw [← sub_add_cancel (∑ _ ∈ _, _) (p : Qb p)]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((norm_pow_sub_one_and_geom_sum_le (a.trans r.le) p).2.trans (a.trans s)) (d _ (fun g _ => map_natCast g p) norm_natCast_p_lt_one))
theorem s0_near (l1 : L1) {z : Qb p} {m : ℕ} (h : ‖z ^ p ^ m - 1‖ < 1) : ‖z - 1‖ < 1 := by
  have h1 : ‖z ^ p ^ m‖ = 1 := by
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := z ^ p ^ m - 1) (y := 1) (by rw [norm_one]; exact h.ne)
    rwa [sub_add_cancel, norm_one, max_eq_right h.le] at this
  have h2 : ‖z‖ = 1 := by rwa [norm_pow, pow_eq_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero _ hp.out.ne_zero)] at h1
  obtain ⟨ζ, ⟨⟨n, hn, e⟩, k⟩, -⟩ := (l1 p).2.1 z h2
  have z0 : z ≠ 0 := by rintro rfl; simp at h2
  have k1 : ‖ζ / z - 1‖ < 1 := by rwa [div_sub_one z0, norm_div, h2, div_one, norm_sub_rev]
  have k2 := (norm_pow_sub_one_and_geom_sum_le k1.le (p ^ m)).1.trans_lt k1
  rw [div_pow, div_sub_one (pow_ne_zero _ z0), norm_div, h1, div_one, norm_sub_rev] at k2
  have k3 : ζ ^ p ^ m = 1 := ((l1 p).2.1 _ h1).unique ⟨⟨n, hn, by rw [pow_right_comm, e, one_pow]⟩, k2⟩ ⟨⟨1, hp.out.not_dvd_one, one_pow _⟩, h⟩
  rw [← sub_add_sub_cancel z ζ 1]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt k (norm_sub_one_lt_one_of_pow_prime_pow_eq_one₁₀ k3))
theorem s0_of : L1 → L2 → S0 := by
  classical
  intro l1 l2 p hp G oG l _ θ y lc su fx hn y1 hy
  have y2 : ‖y - 1‖ < 1 := hy.trans_lt (pow_lt_one₀ (norm_nonneg _) norm_natCast_p_lt_one two_ne_zero)
  have y0 : y ≠ 0 := by rintro rfl; simp at y2
  lift y to (Qb p)ˣ using y0.isUnit
  have eq : ∀ g h : G, θ g = θ h → g • y = h • y := fun g h e => by
    have : (h⁻¹ * g) • y = y := Units.ext (fx _ ⟨h⁻¹ * g, by simp [e], rfl⟩)
    rwa [mul_smul, inv_smul_eq_iff] at this
  choose w hw using fun c : ZMod l => su (ofAdd c)
  have pr : ∏ c, w c • y = 1 := by
    apply Units.ext
    rw [Units.coe_prod, Units.val_one, ← hn, ← finprod_eq_prod_of_fintype, nm]
    have mem : ∀ g : G, g ∈ (θ.ker.map G.subtype).subgroupOf G ↔ θ g = 1 := fun g => by simp [Subgroup.mem_subgroupOf]
    refine finprod_eq_of_bijective (fun c => ((w c : G) : G ⧸ (θ.ker.map G.subtype).subgroupOf G)) ⟨fun c d e => ?_, fun c => ⟨(θ c.out).toAdd, ?_⟩⟩ fun c => ?_
    · have := (mem _).1 (QuotientGroup.eq.1 e)
      rwa [map_mul, map_inv, hw, hw, inv_mul_eq_one] at this
    · refine (QuotientGroup.eq.2 ((mem _).2 ?_)).trans (QuotientGroup.out_eq' c)
      simp [hw]
    · obtain ⟨k, e⟩ := QuotientGroup.mk_out_eq_mul ((θ.ker.map G.subtype).subgroupOf G) (w c)
      exact congrArg Units.val (eq _ _ (by rw [e, map_mul, (mem _).1 k.2, mul_one]))
  obtain ⟨α, α0, αs, αp⟩ : ∃ α : ZMod l → ℕ → (Qb p)ˣ, (∀ c, α c 0 = w c • y) ∧ (∀ c n, α c (n + 1) ^ p = α c n) ∧ ∀ n, ∏ c, α c n = 1 := by
    choose a a0 as using fun c => s0_seq (w c • y)
    refine ⟨fun c n => a c n / if c = 0 then ∏ d, a d n else 1, fun c => by simp [a0, pr], fun c n => ?_, fun n => by simp⟩
    by_cases h : c = 0 <;> simp [h, div_pow, ← Finset.prod_pow, as]
  obtain ⟨e, e1, e2, e3, e4⟩ := s0_ex (p := p)
  have ext : ∀ x y, (∀ n, e n x = e n y) → x = y := fun x y h => ext_of_toZModPow.1 fun n => e2 n x y (h n)
  choose κ hκ using fun (g : G) c => e4 (fun n => g • α (c - (θ g).toAdd) n / α c n)
    (by rw [α0, α0, smul_smul, eq _ (w c) (by simp [hw]), div_self']) fun n => by rw [div_pow, ← smul_pow', αs, αs]
  refine ⟨κ, ⟨continuous_pi fun c => continuous_of_toZModPow_eventually_eq _ fun n g => ?_, fun g => ext _ _ fun n => ?_, fun g h c => ext _ _ fun n => ?_, fun v => ?_⟩, fun g hg k => funext fun c => ext _ _ fun n => ?_⟩
  · have a := ((f3_lc (α (c - (θ g).toAdd) n)).comp_continuous (continuous_subtype_val (p := (· ∈ G)))).eventually_eq g
    filter_upwards [a, lc.eventually_eq g] with h a b
    exact e2 n _ _ (by rw [hκ, hκ, b]; exact congrArg (· / _) a)
  · have : ∀ s : Finset (ZMod l), e n (∑ c ∈ s, κ g c) = ∏ c ∈ s, e n (κ g c) := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s h i => rw [Finset.sum_insert h, Finset.prod_insert h, AddChar.map_add_eq_mul, i]
    rw [this, AddChar.map_zero_eq_one]
    simp only [hκ]
    rw [Finset.prod_div_distrib, αp, ← Finset.smul_prod', show ∏ c, α (c - (θ g).toAdd) n = 1 from ((Equiv.subRight (θ g).toAdd).prod_comp (α · n)).trans (αp n), smul_one, div_one]
  · rw [AddChar.map_add_eq_mul, ← e3, hκ, hκ, hκ, map_mul, toAdd_mul, ← sub_sub, mul_smul, smul_div', mul_comm]
    exact (div_mul_div_cancel ..).symm
  · by_contra! hc
    obtain ⟨π, -, un⟩ := l2 p (θ.ker.map G.subtype) (oG.isOpenMap_subtype_val _ (lc {1}))
    have : ∀ n, ‖y.1 - 1‖ ≤ ‖π‖ ^ n := fun n => by
      have a : (α 0 n / e n (v 0)).1 ^ p ^ n = y := by
        rw [← Units.val_pow_eq_pow_val, div_pow, e1, div_one, pow_prime_pow_eq_of_compatible (αs 0), α0, eq _ 1 (by simp [hw]), one_smul]
      rw [← a] at y2 ⊢
      refine norm_pow_prime_pow_sub_one_le₄ un ?_ (s0_near l1 y2) n
      rintro _ ⟨⟨g, hg, rfl⟩, -⟩
      have b := hκ g 0 n
      rw [hc, AddChar.map_sub_eq_div, ← e3, show θ g = 1 from hg, toAdd_one, sub_zero, eq_comm, div_eq_div_iff_div_eq_div] at b
      exact congrArg Units.val ((smul_div' g.1 _ _).trans b)
    obtain ⟨n, k⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 (sub_ne_zero.2 y1)) un.2.2.1
    exact (this n).not_gt k
  · rw [hκ, Pi.zero_apply, AddChar.map_zero_eq_one, show θ g = 1 from hg, toAdd_one, sub_zero, div_eq_one]
    exact Units.ext (k (w c) _ n (by rw [← Units.val_pow_eq_pow_val, pow_prime_pow_eq_of_compatible (αs c), α0]; rfl))
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
