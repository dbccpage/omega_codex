import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.GluingOfFilledLevels.RamifiedCovers

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Dyadic.Gluing

open Filter Topology MulAction Forms.Rigidity Descent

open scoped Pointwise

variable {p : ℕ} {k G : Type} [Field k] [Group G]

namespace Inertia

section orders

variable {F E : Type} [Field F] [Field E] [Algebra k F] [Algebra k E] [Algebra F E] [IsScalarTower k F E]
  [Algebra.IsAlgebraic F E]

variable (E) in
theorem exists_under_eq (v : Place k F) : ∃ w : Place k E, w.under F = v :=
  (v.exists_over (IsScalarTower.toAlgHom k F E)).imp fun _ h => Place.ext (SetLike.ext h)

variable [IsFunctionField k F] (w : Place k E) {f g : F}

theorem ord_eq_iff (hf : f ≠ 0) (hg : g ≠ 0) : (w.under F).ord f = (w.under F).ord g ↔
    w.ring.valuation (algebraMap F E f) = w.ring.valuation (algebraMap F E g) := by
  refine Iff.trans ?_ (Universal.isEquiv_comap (w.under F).valuation w.ring (algebraMap F E)
    fun _ => (w.under F).valuation_le_one_iff).eq_iff
  rw [Place.valuation_eq_exp _ hf, Place.valuation_eq_exp _ hg, WithZero.exp_inj, neg_inj]

theorem dvd_ord_iff (hf : f ≠ 0) {n : ℕ} : (n : ℤ) ∣ (w.under F).ord f ↔
    ∃ u : F, w.ring.valuation (algebraMap F E f) = w.ring.valuation (algebraMap F E u) ^ n := by
  simp only [← map_pow]
  refine ⟨fun ⟨a, ha⟩ => ?_, fun ⟨u, hu⟩ => ⟨(w.under F).ord u, ?_⟩⟩
  · obtain ⟨t, ht⟩ := (w.under F).exists_ord_eq_one
    have t0 := Place.ne_zero_of_ord_ne_zero _ (ne_zero_of_eq_one ht)
    exact ⟨t ^ a, (ord_eq_iff w hf (pow_ne_zero n (zpow_ne_zero a t0))).1 (by simp [Place.ord_zpow, ht, ha])⟩
  · rwa [← Place.ord_pow, ord_eq_iff w hf fun h => hf (by simpa [h] using hu)]

end orders

section eigenfunctions

variable {E : Type} [Field E] [Algebra k E] [MulSemiringAction G E] [SMulCommClass G k E] {γ : G} {y : E}

theorem pow_smul_eq {c : k} (h : γ • y = c • y) (n : ℕ) : γ ^ n • y = c ^ n • y := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_smul, ih, smul_comm, h, pow_succ, mul_smul]

theorem smul_eq_self_iff {c : k} (y0 : y ≠ 0) : c • y = y ↔ c = 1 := by
  simpa using (smul_left_injective k y0).eq_iff (a := c) (b := 1)

theorem exists_ring_eq_smul (w : Place k E) (σ : G) : ∃ w' : Place k E, σ • w.ring = w'.ring :=
  (w.exists_over (MulSemiringAction.toAlgHom k E σ)).imp fun _ h => smul_valuationSubring_eq_iff.2 fun y => (h y).symm

variable (k) in
open Polynomial in
theorem exists_eigenfunction [IsAlgClosed k] [CharZero k] {m : ℕ} (hm : m ≠ 0) (h : γ ^ m • y = y) (ne : γ • y ≠ y) :
    ∃ (c : k) (z : E), c ^ m = 1 ∧ c ≠ 1 ∧ z ≠ 0 ∧ γ • z = c • z := by
  by_contra! none
  let T := DistribMulAction.toModuleEnd k E γ
  have injective : ∀ z, aeval T (∑ i ∈ Finset.range m, X ^ i : k[X]) z = 0 → z = 0 := by
    rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic (monic_geom_sum_X (R := k) hm)]
    refine Multiset.prod_induction (fun q : k[X] => ∀ z, aeval T q z = 0 → z = 0) _
      (fun a b ha hb z hz => hb z (ha _ (by rwa [map_mul] at hz))) (by simp)
      (Multiset.forall_mem_map_iff.2 fun c hc z hz => by_contra fun z0 => ?_)
    have root : ∑ i ∈ Finset.range m, c ^ i = 0 := by simpa using isRoot_of_mem_roots hc
    refine none c z (by rw [← sub_eq_zero, ← geom_sum_mul, root, zero_mul]) (fun one => by simp [one, hm] at root) z0 ?_
    simpa [T, sub_eq_zero] using hz
  have := injective (aeval T (X - 1 : k[X]) y) <| by
    rw [← Module.End.mul_apply, ← map_mul, geom_sum_mul, map_sub, aeval_X_pow, map_one, ← map_pow]
    exact sub_eq_zero.2 h
  exact ne (by simpa [T, sub_eq_zero] using this)

end eigenfunctions

variable [TopologicalSpace G] (Z : RamifiedCover p k G) {w w' : Place k Z.E} {γ δ : G}

theorem exists_root_pow [NeZero p] (n : ℕ) (f : Z.E)
    (h : ∀ w : Place k Z.E, ∃ u, w.ring.valuation f = w.ring.valuation u ^ p ^ n) : ∃ r, f = r ^ p ^ n := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ, pow_mul] at h ⊢
    obtain ⟨g, rfl⟩ := Z.exists_root f fun w => (h w).elim fun u hu => ⟨u ^ p ^ n, by rwa [map_pow]⟩
    simp only [map_pow, pow_left_inj₀ zero_le zero_le (NeZero.ne p)] at h
    exact (ih g h).imp fun _ => congrArg (· ^ p)

theorem exists_level (s : List Z.E) (h : ∀ y ∈ s, γ • y = y) :
    ∃ U : OpenSubgroup G, γ ∈ U ∧ ∀ y ∈ s, y ∈ Z.level U.toSubgroup := by
  refine ⟨⟨⨅ y ∈ s, stabilizer G y, ?_⟩, ?_, fun y hy => Z.mem_level.2 fun _ hσ => ?_⟩
  · change IsOpen ((⨅ y ∈ s, stabilizer G y : Subgroup G) : Set G)
    simpa only [Subgroup.coe_iInf, Set.mem_ofPred_eq] using s.finite_toSet.isOpen_biInter fun y _ => Z.isOpen y
  · exact Subgroup.mem_iInf.2 fun y => Subgroup.mem_iInf.2 (h y)
  · exact Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hσ y) hy

variable [IsTopologicalGroup G] [CompactSpace G]

theorem isGalois_level (U : OpenSubgroup G) : IsGalois (Z.level U.toSubgroup) Z.E ∧
    ∀ σ : Gal(Z.E/Z.level U.toSubgroup), ∃ γ ∈ U, ∀ y, γ • y = σ y := by
  have := Levels.compactSpace_openSubgroup U
  let ρ := MulSemiringAction.toRingAut U.toSubgroup Z.E
  let _ := MulSemiringAction.compHom Z.E (QuotientGroup.kerLift ρ)
  have : IsGaloisGroup (U.toSubgroup ⧸ ρ.ker) (Z.level U.toSubgroup) Z.E :=
    { faithful := ⟨fun h => QuotientGroup.kerLift_injective ρ (RingEquiv.ext h)⟩
      commutes := ⟨QuotientGroup.forall_mk.2 fun γ c y => (smul_mul' γ c.1 y).trans (congrArg (· * γ • y) (c.2 γ))⟩
      isInvariant := ⟨fun y h => ⟨⟨y, fun γ => h γ⟩, rfl⟩⟩ }
  have isOpen (y : Z.E) : IsOpen (stabilizer (U.toSubgroup ⧸ ρ.ker) y : Set (U.toSubgroup ⧸ ρ.ker)) :=
    (QuotientGroup.isQuotientMap_mk _).isOpen_preimage.1 ((Z.isOpen y).preimage continuous_subtype_val)
  refine ⟨Levels.isGalois _ isOpen, fun σ => ?_⟩
  obtain ⟨γ, h⟩ := (Levels.toAlgAut_bijective (Z.level U.toSubgroup) isOpen).2.comp QuotientGroup.mk_surjective σ
  exact ⟨γ, γ.2, AlgEquiv.congr_fun h⟩

theorem exists_separating (h : γ • w.ring = w.ring) (ne : w.ring ≠ w'.ring) :
    ∃ y : Z.E, γ • y = y ∧ ¬(y ∈ w.ring ↔ y ∈ w'.ring) := by
  have closed : IsClosed (stabilizer G w.ring : Set G) := by
    let _ : TopologicalSpace Z.E := ⊥
    have : DiscreteTopology Z.E := ⟨rfl⟩
    have : ContinuousSMul G Z.E := continuousSMul_iff_stabilizer_isOpen.2 Z.isOpen
    convert isClosed_iInter fun y : Z.E => (isClosed_discrete {z | y ∈ w.ring ↔ z ∈ w.ring}).preimage
      (f := fun σ : G => σ • y) (by fun_prop) using 1
    ext σ
    simp [smul_valuationSubring_eq_iff]
  by_contra! same
  obtain ⟨σ, hσ, e⟩ := exists_smul_eq Z.isOpen closed fun y hy => same y (hy γ h)
  exact ne (hσ.symm.trans e)

variable [TotallyDisconnectedSpace G]

theorem exists_pow_smul_eq (hG : IsProPGroup p G) (γ : G) (y : Z.E) : ∃ n, γ ^ p ^ n • y = y := by
  obtain ⟨M, hM⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (Z.isOpen y) (one_mem _)
  exact (hG M γ).imp fun n hn => hM ((QuotientGroup.eq_one_iff (γ ^ p ^ n)).1 hn)

variable [Fact p.Prime]

theorem valuation_smul (hG : IsProPGroup p G) (h : γ • w.ring = w.ring) (y : Z.E) :
    w.ring.valuation (γ • y) = w.ring.valuation y := by
  have equiv (a b : Z.E) : w.ring.valuation a ≤ w.ring.valuation b ↔ w.ring.valuation (γ • a) ≤ w.ring.valuation (γ • b) :=
    Universal.isEquiv_comap w.ring.valuation w.ring (MulSemiringAction.toRingHom G Z.E γ)
      (fun z => (w.ring.valuation_le_one_iff z).trans (smul_valuationSubring_eq_iff.1 h z)) a b
  let _ := Preorder.lift w.ring.valuation
  have mono : Monotone fun z : Z.E => γ • z := fun a b => (equiv a b).1
  obtain ⟨n, hn⟩ := exists_pow_smul_eq Z hG γ y
  obtain le | le := le_total (w.ring.valuation (γ • y)) (w.ring.valuation y)
  · exact le.antisymm (show y ≤ γ • y by simpa [hn] using mono.antitone_iterate_of_map_le le (NeZero.one_le (n := p ^ n)))
  · exact le.antisymm' (show γ • y ≤ y by simpa [hn] using mono.monotone_iterate_of_le_map le (NeZero.one_le (n := p ^ n)))

variable [IsAlgClosed k]

theorem smul_root_of_dvd {U : OpenSubgroup G} (mem : γ ∈ U) (h : γ • w.ring = w.ring) {f : Z.level U.toSubgroup} (f0 : f ≠ 0)
    {r : Z.E} (hr : f.1 = r ^ p) (dvd : (p : ℤ) ∣ (w.under (Z.level U.toSubgroup)).ord f) : γ • r = r := by
  obtain ⟨u, hu⟩ := (dvd_ord_iff w f0).1 dvd
  rw [IntermediateField.algebraMap_apply, hr, map_pow, pow_left_inj₀ zero_le zero_le (NeZero.ne p)] at hu
  exact Z.smul_root h (NeZero.pos p) (hr ▸ Z.mem_level.1 f.2 γ mem) (Z.mem_level.1 u.2 γ mem) hu

theorem exists_unramified_level (hG : IsProPGroup p G) (free : γ ∉ Z.ramified) {ζ : k} {y : Z.E} (hζ : ζ ^ p = 1)
    (hy : γ • y = ζ • y) : ∃ U : OpenSubgroup G, γ ∈ U ∧ y ^ p ∈ Z.level U.toSubgroup ∧
      ∀ w : Place k Z.E, ∃ u : Z.level U.toSubgroup, w.ring.valuation y = w.ring.valuation u := by
  obtain ⟨M, hM⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    ((Z.isOpen y).inter (Z.isClosed_ramified.isOpen_compl.preimage (continuous_const_mul γ))) ⟨one_mem _, by simpa⟩
  let U : OpenSubgroup G :=
    ⟨(Subgroup.zpowers (γ : G ⧸ M.toSubgroup)).comap (QuotientGroup.mk' _), isLocallyConstant_mk M _⟩
  have power (σ : G) (hσ : σ ∈ U) : ∃ i : ℕ, (γ : G ⧸ M.toSubgroup) ^ i = σ ∧ σ • y = ζ ^ i • y := by
    obtain ⟨i, hi⟩ : ∃ i : ℕ, (γ : G ⧸ M.toSubgroup) ^ i = σ := mem_powers_iff_mem_zpowers.2 hσ
    have : ((γ ^ i)⁻¹ * σ) • y = y := (hM (QuotientGroup.eq.1 hi)).1
    exact ⟨i, hi, by rwa [mul_smul, inv_smul_eq_iff, pow_smul_eq hy] at this⟩
  obtain ⟨_, onto⟩ := isGalois_level Z U
  have := Z.isFunctionField U
  refine ⟨U, Subgroup.mem_zpowers _, Z.mem_level.2 fun σ hσ => ?_,
    Universal.exists_valuation_eq (Z.level U.toSubgroup) fun w τ hτ => ?_⟩
  · obtain ⟨i, -, e⟩ := power σ hσ
    rw [smul_pow', e, smul_pow, pow_right_comm, hζ, one_pow, one_smul]
  obtain ⟨σ, hσ, eq⟩ := onto τ
  obtain ⟨i, hi, e⟩ := power σ hσ
  obtain coprime | ⟨j, rfl⟩ := Nat.coprime_or_dvd_of_prime (Fact.out : p.Prime) i
  · have fix : σ ∈ stabilizer G w.ring := by simpa [smul_valuationSubring_eq_iff, eq] using hτ
    obtain ⟨j, hj⟩ := exists_pow_eq_self_of_coprime ((hG M).orderOf_coprime coprime γ).symm
    rw [hi, ← QuotientGroup.mk_pow] at hj
    exact ((hM (QuotientGroup.eq.1 hj.symm)).2 ⟨w, by simpa using pow_mem fix j⟩).elim
  · rw [← eq, e, pow_mul, hζ, one_pow, one_smul]

variable [CharZero k]

theorem exists_kummer (hG : IsProPGroup p G) (ne : ¬∀ y : Z.E, γ • y = y) :
    ∃ (ζ : k) (y : Z.E), IsPrimitiveRoot ζ p ∧ y ≠ 0 ∧ γ • y = ζ • y := by
  obtain ⟨z, hz⟩ := not_forall.1 ne
  obtain ⟨n, hn⟩ := exists_pow_smul_eq Z hG γ z
  obtain ⟨c, y, pow, c1, y0, hy⟩ := exists_eigenfunction k (NeZero.ne _) hn hz
  clear hn
  induction n generalizing c y with
  | zero => exact (c1 (by simpa using pow)).elim
  | succ n ih =>
    by_cases one : c ^ p = 1
    · exact ⟨c, y, IsPrimitiveRoot.iff_orderOf.2 (orderOf_eq_prime one c1), y0, hy⟩
    · exact ih (c ^ p) (y ^ p) (by rwa [← pow_mul, ← pow_succ']) one (pow_ne_zero p y0) (by rw [smul_pow', hy, smul_pow])

end Inertia

namespace RamifiedCover

open Inertia

variable [Fact p.Prime] [IsAlgClosed k] [CharZero k] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] (Z : RamifiedCover p k G)

theorem mem_ramified_of_pow (divisible : JacobiansAreDivisible k) (hG : IsProPGroup p G) {γ : G} {n : ℕ} (hn : 0 < n)
    (h : ∀ y : Z.E, γ ^ n • y = y) : γ ∈ Z.ramified := by
  have prime : p.Prime := Fact.out
  by_contra free
  obtain ⟨ζ, y, hζ, y0, hy⟩ := exists_kummer Z hG (γ := γ) fun trivial => free <| by
    obtain ⟨_, ht⟩ := (trdeg_ne_zero_iff.1 (Z.trdeg ▸ one_ne_zero)).transcendental
    exact (Place.exists_notMem ht).imp fun w _ => by simp [smul_valuationSubring_eq_iff, trivial]
  obtain ⟨U, mem, level, unramified⟩ := exists_unramified_level Z hG free hζ.pow_eq_one hy
  let f : Z.level U.toSubgroup := ⟨y ^ p, level⟩
  have f0 : f ≠ 0 := Subtype.coe_ne_coe.1 (pow_ne_zero p y0)
  obtain ⟨D, hD⟩ : ∃ D : Divisor k (Z.level U.toSubgroup), ∀ v, p * D v = v.ord f := by
    refine ⟨(principalDivisor k f).mapRange (· / (p : ℤ)) (Int.zero_ediv _), fun v => Int.mul_ediv_cancel' ?_⟩
    obtain ⟨w, rfl⟩ := exists_under_eq Z.E v
    exact (dvd_ord_iff w f0).2 ((unramified w).imp fun u hu => by simp [f, hu])
  have degree : D.degree = 0 := by
    have : p • D = principalDivisor k f := Finsupp.ext hD
    simpa [prime.ne_zero] using congrArg Finsupp.degree this
  obtain ⟨g, g0, hg⟩ := divisible _ D (p ^ n) (NeZero.pos _) degree
  obtain ⟨r, hr⟩ := exists_root_pow Z n (y / g) fun w => by
    obtain ⟨u, hu⟩ := (dvd_ord_iff w (div_ne_zero f0 (pow_ne_zero p g0)) (n := p ^ n * p)).1 <| by
      rw [div_eq_mul_inv, Place.ord_mul _ f0 (by simp [g0]), Place.ord_inv, Place.ord_pow, ← hD, Nat.cast_mul]
      exact (hg (w.under _)).elim fun a ha => ⟨-a, by linear_combination -p * ha⟩
    exact ⟨u, (pow_left_inj₀ zero_le zero_le prime.ne_zero).1 (by simpa [f, pow_mul, div_pow] using hu)⟩
  have r0 : r ≠ 0 := ne_zero_pow (NeZero.ne (p ^ n)) (hr ▸ div_ne_zero y0 (by simpa using g0))
  have pow : (γ • r / r) ^ p ^ n = algebraMap k Z.E ζ := by
    rw [div_pow, ← smul_pow', div_eq_iff (pow_ne_zero _ r0), ← hr, smul_div₀', hy, Z.mem_level.1 g.2 γ mem,
      Algebra.smul_def, mul_div_assoc]
  obtain ⟨c, hc⟩ : γ • r / r ∈ Set.range (algebraMap k Z.E) := by_contra fun hc =>
    transcendental_iff_notMem_range.2 hc (.of_pow (NeZero.pos (p ^ n)) (pow ▸ isAlgebraic_algebraMap ζ))
  rw [← hc, ← map_pow, (algebraMap k Z.E).injective.eq_iff] at pow
  rw [eq_div_iff r0, ← Algebra.smul_def] at hc
  have le := orderOf_le_of_pow_eq_one hn ((smul_eq_self_iff r0).1 ((pow_smul_eq hc.symm n).symm.trans (h r)))
  rw [orderOf_eq_prime_pow (p := p) (n := n) (pow ▸ hζ.ne_one prime.one_lt)
    (by rw [pow_succ, pow_mul, pow, hζ.pow_eq_one])] at le
  exact (n.lt_succ_self.trans (Nat.lt_pow_self prime.one_lt)).not_ge le

variable [FaithfulSMul G Z.E]

theorem exists_valuation_eq_pow (hG : IsProPGroup p G) {w : Place k Z.E} {γ : G}
    (h : γ • w.ring = w.ring) (infinite : ¬IsOfFinOrder γ) (f : Z.E) :
    ∃ u, w.ring.valuation f = w.ring.valuation u ^ p := by
  obtain rfl | f0 := eq_or_ne f 0
  · exact ⟨0, by simp [NeZero.ne p]⟩
  obtain ⟨n, hn⟩ := exists_pow_smul_eq Z hG γ f
  obtain ⟨ζ, y, hζ, y0, hy⟩ := exists_kummer Z hG (γ := γ ^ p ^ n) fun trivial =>
    infinite (isOfFinOrder_iff_pow_eq_one.2 ⟨_, NeZero.pos _, faithfulSMul_iff.1 ‹_› _ trivial⟩)
  obtain ⟨U, -, level⟩ := exists_level Z (γ := 1) [f, y] (by simp)
  lift f to Z.level U.toSubgroup using level f (by simp)
  lift y to Z.level U.toSubgroup using level y (by simp)
  have f0' : f ≠ 0 := by simpa using f0
  suffices (p : ℤ) ∣ (w.under _).ord f from ((dvd_ord_iff w f0').1 this).elim fun u hu => ⟨_, hu⟩
  have power (a : ℤ) : γ ^ p ^ n • y.1 ^ a = ζ ^ a • y.1 ^ a := by
    rw [smul_zpow₀', hy, Algebra.smul_def, Algebra.smul_def, mul_zpow, map_zpow₀]
  rw [← hζ.zpow_eq_one_iff_dvd, ← smul_eq_self_iff (zpow_ne_zero ((w.under _).ord f) y0), ← power]
  refine Z.smul_root (u := f.1 ^ (w.under _).ord y) ((stabilizer G w.ring).pow_mem h _) (NeZero.pos p) ?_
    (by rw [smul_zpow₀', hn]) ?_
  · rw [← zpow_natCast (_ : Z.E), ← zpow_mul, power, (hζ.zpow_eq_one_iff_dvd _).2 (dvd_mul_left _ _), one_smul]
  · exact (ord_eq_iff w (zpow_ne_zero _ (Subtype.coe_ne_coe.1 y0 : y ≠ 0)) (zpow_ne_zero _ f0')).1
      (by rw [Place.ord_zpow, Place.ord_zpow, mul_comm])

theorem commute_of_smul_eq (hG : IsProPGroup p G) {w : Place k Z.E} {γ δ : G} (hγ : γ • w.ring = w.ring)
    (hδ : δ • w.ring = w.ring) : Commute γ δ := by
  by_contra ne
  obtain ⟨ζ, y, hζ, y0, hy⟩ := exists_kummer Z hG (γ := (δ * γ)⁻¹ * (γ * δ)) fun trivial =>
    ne (inv_mul_eq_one.1 (faithfulSMul_iff.1 ‹_› _ trivial)).symm
  rw [mul_smul, inv_smul_eq_iff, smul_comm, mul_smul, mul_smul] at hy
  have tame {σ τ : G} (hσ : σ • w.ring = w.ring) (hτ : τ • w.ring = w.ring) :
      w.ring.valuation (σ • τ • y - σ • y * τ • y / y) < w.ring.valuation y := by
    have := Z.valuation_sub_lt_one hσ (y := τ • y / y) <| w.ring.mem_of_valuation_le_one _ <| by
      rw [map_div₀, valuation_smul Z hG hτ]
      exact div_self_le_one _
    rwa [smul_div₀', div_sub' ((smul_ne_zero_iff_ne σ).2 y0), map_div₀, valuation_smul Z hG hσ,
      div_lt_one₀ (w.ring.valuation.pos_iff.2 y0), ← mul_div_assoc] at this
  have : w.ring.valuation.IsTrivialOn k := .of_le_one _ fun c => w.ring.valuation_le_one ⟨_, w.algebraMap_mem c⟩
  refine (w.ring.valuation.map_sub_lt (tame hγ hδ) (tame hδ hγ)).ne ?_
  rw [mul_comm, sub_sub_sub_cancel_right, hy, Algebra.smul_def, ← sub_one_mul, map_mul, valuation_smul Z hG hδ,
    valuation_smul Z hG hγ, ← map_one (algebraMap k Z.E), ← map_sub,
    Valuation.IsTrivialOn.eq_one _ (sub_ne_zero.2 (hζ.ne_one (Fact.out : p.Prime).one_lt)), one_mul]

theorem ring_eq_of_smul_eq (divisible : JacobiansAreDivisible k) (hG : IsProPGroup p G)
    (nonabelian : ∀ U : OpenSubgroup G, ∃ x ∈ U, ∃ y ∈ U, ¬Commute x y) {w w' : Place k Z.E} {γ : G}
    (h : γ • w.ring = w.ring) (h' : γ • w'.ring = w'.ring) (infinite : ¬IsOfFinOrder γ) : w.ring = w'.ring := by
  by_contra ne
  obtain ⟨a, ha, a_ne⟩ := exists_separating Z h ne
  obtain ⟨σ, hσ, moves⟩ : ∃ σ : G, σ • a = a ∧ σ • w.ring ≠ w.ring := by
    by_contra! fix
    obtain ⟨x, hx, y, hy, hxy⟩ := nonabelian ⟨stabilizer G a, Z.isOpen a⟩
    exact hxy (Z.commute_of_smul_eq hG (fix x hx) (fix y hy))
  obtain ⟨w'', conjugate⟩ := exists_ring_eq_smul w σ
  have a_eq : a ∈ w.ring ↔ a ∈ w''.ring := by simpa only [hσ] using smul_valuationSubring_eq_iff.1 conjugate a
  obtain ⟨b, hb, b_ne⟩ := exists_separating Z h (conjugate ▸ moves.symm)
  obtain ⟨ζ, y, hζ, y0, hy⟩ := exists_kummer Z hG (γ := γ) fun trivial =>
    infinite (faithfulSMul_iff.1 ‹_› _ trivial ▸ .one)
  obtain ⟨U, mem, level⟩ := exists_level Z (γ := γ) [a, b, y ^ p] (by simp [ha, hb, hy, smul_pow, hζ.pow_eq_one])
  let under (v : Place k Z.E) := v.under (Z.level U.toSubgroup)
  have agree {v v' : Place k Z.E} (e : under v = under v') (z : Z.E) (hz : z ∈ Z.level U.toSubgroup) :
      z ∈ v.ring ↔ z ∈ v'.ring := SetLike.ext_iff.1 (congrArg Place.ring e) ⟨z, hz⟩
  have ne₁ : under w ≠ under w' := fun e => a_ne (agree e a (level a (by simp)))
  have ne₂ : under w'' ≠ under w' := fun e => a_ne (a_eq.trans (agree e a (level a (by simp))))
  have ne₃ : under w'' ≠ under w := fun e => b_ne (agree e.symm b (level b (by simp)))
  let g : Z.level U.toSubgroup := ⟨y ^ p, level _ (by simp)⟩
  have g0 : g ≠ 0 := Subtype.coe_ne_coe.1 (pow_ne_zero p y0)
  obtain ⟨f, f0, hf⟩ := divisible _ (.single (under w'') ((under w).ord g) - .single (under w) ((under w).ord g)) p
    (NeZero.pos p) (by simp [Finsupp.sum_sub_index])
  obtain ⟨r, hr⟩ := Z.exists_root f fun v => by
    by_cases! orbit : ∃ τ : G, τ • w.ring = v.ring
    · obtain ⟨τ, hτ⟩ := orbit
      exact Z.exists_valuation_eq_pow hG (γ := τ * γ * τ⁻¹) (by simp [← hτ, mul_smul, h])
        (fun finite => infinite ((isConj_iff.2 ⟨τ, rfl⟩).symm.isOfFinOrder finite)) _
    have away {v' : Place k Z.E} (τ : G) (hτ : τ • w.ring = v'.ring) : under v' ≠ under v := fun e => by
      obtain ⟨ρ, -, hρ⟩ := exists_smul_eq Z.isOpen U.isClosed fun z hz => agree e z (Z.mem_level.2 hz)
      exact orbit (ρ * τ) (by rw [mul_smul, hτ, hρ])
    have : (p : ℤ) ∣ (under v).ord f := by simpa [away σ conjugate, away 1 (one_smul _ _)] using hf (under v)
    exact ((dvd_ord_iff v f0).1 this).elim fun u hu => ⟨_, hu⟩
  have r0 : r ≠ 0 := ne_zero_pow (NeZero.ne p) (hr ▸ by simpa using f0)
  have at_w' : γ • r = r := smul_root_of_dvd Z mem h' f0 hr (by simpa [ne₁, ne₂] using hf (under w'))
  have at_w : γ • (r * y) = r * y := smul_root_of_dvd Z mem h (mul_ne_zero f0 g0) (by simp [g, hr, mul_pow])
    (by simpa [ne₃, Place.ord_mul _ f0 g0] using hf (under w))
  rw [smul_mul', at_w', mul_right_inj' r0, hy, smul_eq_self_iff y0] at at_w
  exact hζ.ne_one (Fact.out : p.Prime).one_lt at_w

theorem stabilizer_eq_centralizer (divisible : JacobiansAreDivisible k) (hG : IsProPGroup p G)
    (nonabelian : ∀ U : OpenSubgroup G, ∃ x ∈ U, ∃ y ∈ U, ¬Commute x y) {w : Place k Z.E} {γ : G}
    (h : γ • w.ring = w.ring) (infinite : ¬IsOfFinOrder γ) : stabilizer G w.ring = Subgroup.centralizer {γ} := by
  ext δ
  rw [Subgroup.mem_centralizer_singleton_iff]
  refine ⟨fun hδ => Z.commute_of_smul_eq hG hδ h, fun comm => ?_⟩
  obtain ⟨w', e⟩ := exists_ring_eq_smul w δ
  exact e.trans (Z.ring_eq_of_smul_eq divisible hG nonabelian (by rw [← e, ← mul_smul, ← comm, mul_smul, h]) h infinite)

end RamifiedCover

end MainClauses.AnabelianReciprocity.ProP.Dyadic.Gluing
