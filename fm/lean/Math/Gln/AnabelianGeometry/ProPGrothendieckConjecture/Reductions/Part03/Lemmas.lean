import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Part03.Statements.Part03
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.KummerCharacters.RayCharacters.Part15
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.ConstantFieldExtension.CentralElementRoots
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.ConstantFieldExtension.UnramifiedKummer

open private smul_mem_ideal_pow smul_eq_self_of_smul_sub_mem_sq_of_pow_eq_one from AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Places.Part06
noncomputable section
namespace ProPGrothendieck.GrothendieckReductions.M.T
open NumberField ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.KummerCharacters₂.E ProPGrothendieck.FourPuncturedLine.Z PadicInt Polynomial
open scoped Pointwise
theorem exists_tame_inertia_character {B G : Type} [CommRing B] [Group G] [MulSemiringAction G B] {Q : Ideal B} [IsDedekindDomain B] [hQ : Q.IsMaximal] (z : Q ≠ ⊥) : ∃ c : Q.inertia G →* B ⧸ Q, ∀ g, c g = 1 → ∀ x ∈ Q, g.1 • x - x ∈ Q ^ 2 := by
  have hk : ∀ g : Q.inertia G, ∀ x ∈ Q, g.1 • x ∈ Q := fun g x m => by simpa using add_mem (show _ ∈ Q from g.2 x) m
  have mm : ∀ a ∈ Q, ∀ b ∈ Q, a * b ∈ Q ^ 2 := fun a u b v => sq Q ▸ Ideal.mul_mem_mul u v
  obtain ⟨π, a, b⟩ := Q.exists_mem_pow_notMem_pow_succ z hQ.ne_top 1
  have ex : ∀ x ∈ Q, ∃ d, ∃ e ∈ Q ^ 2, π * d + e = x := fun x m => Ideal.exists_mul_add_mem_pow_succ z π x a b (by simpa using m)
  rw [pow_one] at a
  choose c r hr e using fun g => ex _ (hk g π a)
  have A : ∀ g : Q.inertia G, ∀ x ∈ Q, g.1 • x - c g * x ∈ Q ^ 2 := fun g x m => by
    obtain ⟨d, s, o, rfl⟩ := ex x m
    exact Set.mem_of_eq_of_mem (by rw [smul_add, smul_mul', ← e]; ring) (sub_mem (add_mem (add_mem (mm _ (hk g π a) _ (g.2 d)) (Ideal.mul_mem_left _ d (hr g))) (smul_mem_ideal_pow g.1 (hk g) _ _ o)) (Ideal.mul_mem_left _ (c g) o))
  have u : ∀ g d, g.1 • π - d * π ∈ Q ^ 2 → Ideal.Quotient.mk Q (c g) = Ideal.Quotient.mk Q d := fun g d o => Ideal.Quotient.eq.2
    ((Ideal.IsPrime.mul_mem_pow Q (Set.mem_of_eq_of_mem (by ring) (sub_mem o (A g π a)))).resolve_right b)
  exact ⟨⟨⟨fun g => Ideal.Quotient.mk Q (c g), u 1 1 (by simp)⟩, fun g h => u _ (c g * c h) (Set.mem_of_eq_of_mem (by rw [Subgroup.coe_mul, mul_smul]; ring) (add_mem (A g _ (hk h π a)) (Ideal.mul_mem_left _ (c g) (A h π a))))⟩,
    fun g o x m => Set.mem_of_eq_of_mem (by ring) (add_mem (A g x m) (mm _ (Ideal.Quotient.eq.1 (o.trans (map_one _).symm)) x m))⟩
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] [CharZero K] {w : Ideal (𝓞 K)} (m : w.IsMaximal) (pw : (p : 𝓞 K) ∉ w)
include m pw
theorem eq_of_prime_pow_roots_of_unity_sub_mem {n : ℕ} {x y : 𝓞 K} (a : x ^ p ^ n = 1) (b : y ^ p ^ n = 1) (h : x - y ∈ w) : x = y := by_contra fun o => by
  have e := congrArg (Ideal.Quotient.mk w) (congrArg (· * y) ((mul_eq_zero.1 (((Commute.all x y).geom_sum₂_mul _).trans (sub_eq_zero.2 (a.trans b.symm)))).resolve_right (sub_ne_zero.2 o)))
  simp only [map_mul, map_sum, map_pow, Ideal.Quotient.eq.2 h, geom_sum₂_self, mul_assoc, pow_sub_one_mul (NeZero.ne (p ^ n))] at e
  exact pw (m.isPrime.mem_of_pow_mem n (Ideal.Quotient.eq_zero_iff_mem.1 (by rw [← map_pow, b, map_one, mul_one] at e; simpa using e)))
theorem inertia_fixes_prime_pow_root_of_unit {g : K ≃ₐ[ℚ] K} (i : g ∈ w.inertia (K ≃ₐ[ℚ] K)) {n u : ℕ} (o : (u : 𝓞 K) ∉ w) {x : K} (e : x ^ p ^ n = u) : g x = x := by
  obtain ⟨c, a, b⟩ := FourPuncturedLine.exists_rootOfUnity_apply_eq_mul₂ (a := g) (y := x) (NeZero.ne (p ^ n)) (by rw [e, map_natCast])
  obtain ⟨x, rfl⟩ : ∃ y : 𝓞 K, y.1 = x := ⟨⟨x, IsIntegral.of_pow (NeZero.pos _) (e.symm ▸ isIntegral_natCast u)⟩, rfl⟩
  obtain ⟨c, rfl⟩ : ∃ y : 𝓞 K, y.1 = c := ⟨⟨c, IsIntegral.of_pow (NeZero.pos _) (a ▸ isIntegral_one)⟩, rfl⟩
  rw [b, eq_of_prime_pow_roots_of_unity_sub_mem m pw (Subtype.ext a) (one_pow _) ((m.isPrime.mem_or_mem (Set.mem_of_eq_of_mem (show (c - 1) * x = g • x - x from Subtype.ext ((sub_one_mul c.1 x.1).trans (congrArg (· - x.1) b.symm))) (i x))).resolve_right fun h =>
    o (Set.mem_of_eq_of_mem (show (u : 𝓞 K) = x ^ p ^ n from Subtype.ext e.symm) (w.pow_mem_of_mem h _ (NeZero.pos (p ^ n)))))]
  exact one_mul _
theorem exists_inertia_cyclic_up_to_prime_to_p {k : Type} [Field k] [NumberField k] [Algebra k K] [IsAlgClosure k K] {U} (u : U ∈ nhds (1 : K ≃ₐ[k] K)) : ∃ s : w.inertia (K ≃ₐ[k] K), ∀ g, ∃ (j n : ℕ), ¬ p ∣ n ∧ ((g * (s ^ j)⁻¹) ^ n).1 ∈ U := by
  obtain ⟨L, _, _, hL⟩ := (krullTopology_mem_nhds_one_iff_of_normal k K _).1 u
  have : NumberField L := .of_module_finite k L
  have : IsGalois k L := ⟨⟩
  let Q := w.comap (algebraMap (𝓞 L) (𝓞 K))
  have hQ : Q.IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal w
  have z : Q ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hQ (RingOfIntegers.not_isField L)
  obtain ⟨c, h⟩ := exists_tame_inertia_character (G := L ≃ₐ[k] L) z
  let r := ((AlgEquiv.restrictNormalHom L).comp (w.inertia (K ≃ₐ[k] K)).subtype).codRestrict _ fun g => (thIS k K L w m).le ⟨g, g.2, rfl⟩
  have := Ring.HasFiniteQuotients.finiteQuotient z
  obtain ⟨⟨_, s, rfl⟩, o⟩ := IsCyclic.exists_monoid_generator (α := (c.comp r).toHomUnits.range)
  refine ⟨s, fun g => (o ⟨_, g, rfl⟩).imp fun j e => ?_⟩
  have := h (r (g * (s ^ j)⁻¹)) (congrArg Units.val (show (c.comp r).toHomUnits _ = 1 by rw [map_mul, map_inv, map_pow, mul_inv_eq_one]; exact congrArg Subtype.val e.symm))
  generalize g * _ = g at this
  obtain ⟨a, n, hn, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos (r g).1).ne' p hp.out.ne_one
  have h3 := smul_eq_self_of_smul_sub_mem_sq_of_pow_eq_one _ (pow_mem (r g).2 n) (tw_wild _ (r g).2 this n) (p ^ a) (fun H => pw (by simpa [Q] using hQ.isPrime.mem_of_pow_mem (r := (p : 𝓞 L)) a (by rwa [Nat.cast_pow] at H)))
    (by rw [← pow_mul, mul_comm, ← e, pow_orderOf_eq_one])
  refine ⟨n, hn, hL ((IntermediateField.restrictNormalHom_ker L).le ((map_pow _ g.1 n).trans (AlgEquiv.ext fun x => ?_)))⟩
  obtain ⟨u, v, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L) x
  rw [map_div₀, map_div₀]
  exact congrArg₂ (· / ·) (congrArg (algebraMap (𝓞 L) L) (h3 u)) (congrArg (algebraMap (𝓞 L) L) (h3 v))
variable [IsAlgClosure ℚ K]
omit m pw hp in
theorem isCompact_inertia_and_stabilizer (w : Ideal (𝓞 K)) : IsCompact (w.inertia (K ≃ₐ[ℚ] K) : Set (K ≃ₐ[ℚ] K)) ∧ IsCompact {d : K ≃ₐ[ℚ] K | d • w = w} := by
  have := isProfiniteGroup_galoisGroup ℚ K
  let : TopologicalSpace (𝓞 K) := ⊥
  have : DiscreteTopology (𝓞 K) := ⟨rfl⟩
  have := gal_cont ℚ K
  simp only [SetLike.ext_iff, Ideal.mem_pointwise_smul_iff_inv_smul_mem, Set.setOf_forall]
  exact ⟨((Set.setOf_forall _).symm.subst (isClosed_iInter fun x => (isClosed_discrete {y | y - x ∈ w}).preimage (continuous_id.smul continuous_const)) : IsClosed {g : K ≃ₐ[ℚ] K | ∀ x, g • x - x ∈ w}).isCompact,
    (isClosed_iInter fun x => (isClosed_discrete {y | y ∈ w ↔ x ∈ w}).preimage (continuous_inv.smul continuous_const)).isCompact⟩
omit pw hp [IsAlgClosure ℚ K] in
theorem span_prime_eq_comap {l : ℕ} (h : l.Prime) (a : (l : 𝓞 K) ∈ w) : Ideal.span {(l : 𝓞 ℚ)} = w.comap (algebraMap _ _) :=
  (Ideal.IsPrime.isMaximal ((Ideal.span_singleton_prime (Nat.cast_ne_zero.2 h.ne_zero)).2 (by simpa using (MulEquiv.prime_iff Rat.ringOfIntegersEquiv.symm).2 (Nat.prime_iff_prime_int.1 h))) (by simp [h.ne_zero])).eq_of_le
    (Ideal.comap_ne_top _ m.ne_top) ((Ideal.span_singleton_le_iff_mem _).2 (by simpa))
omit pw hp in
theorem exists_smul_eq_of_maximal_over_same_prime {l : ℕ} (h : l.Prime) (a : (l : 𝓞 K) ∈ w) {v : Ideal (𝓞 K)} (n : v.IsMaximal) (b : (l : 𝓞 K) ∈ v) : ∃ g : K ≃ₐ[ℚ] K, v = g • w := gal_trans ℚ K w v ((span_prime_eq_comap m h a).symm.trans (span_prime_eq_comap n h b))
omit m pw in
theorem map_root_system_eq_pow_cyclotomic_appr {ε : ℕ → K} (ep : IsCompatiblePrimitiveRootSystem₅ p ε) (g : K ≃ₐ[ℚ] K) (n) : g (ε n) = ε n ^ (cy p ℚ K g).1.appr n := by
  have := IsAlgClosure.isAlgClosed ℚ (K := K)
  exact (cyclotomicCharacter.spec p g.toRingEquiv _ (ep n).1.pow_eq_one).trans ((primitiveRoot_pow_eq_pow_iff_zmod₄ (ep n).1).2 (ZMod.natCast_zmod_val _))
omit m pw in
theorem prime_pow_dvd_sub_iff_toZModPow_eq (a b : ℤ_[p]) (n) : (p ^ n : ℤ_[p]) ∣ a - b ↔ toZModPow n a = toZModPow n b := by rw [← Ideal.mem_span_singleton, ← ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero]
omit m pw in
theorem mem_of_isClosed_of_forall_prime_pow_dvd_sub {S : Set ℤ_[p]} (c : IsClosed S) {a} (h : ∀ n, ∃ b ∈ S, (p ^ n : ℤ_[p]) ∣ a - b) : a ∈ S := (Metric.mem_of_closed' c).2 fun r o => (exists_pow_neg_lt p o).elim fun n u => (h n).imp fun b v =>
  ⟨v.1, (dist_eq_norm a b).trans_lt (((toZModPow_eq_iff_norm_sub_le₃ n a b).1 ((prime_pow_dvd_sub_iff_toZModPow_eq ..).1 v.2)).trans_lt u)⟩
omit m pw hp in
theorem tameInertiaDenseFrobenius_holds : TameInertiaDenseFrobenius := by
  intro p hp K _ _ _ l w ε l1 lp m lw ep
  have := IsAlgClosure.isAlgClosed ℚ (K := K)
  have := Fact.mk l1
  have pw : (p : 𝓞 K) ∉ w := fun o => (Nat.Coprime.cast (R := 𝓞 K) ((Nat.coprime_primes l1 hp.out).2 lp)).elim fun a ⟨b, e⟩ => m.ne_top ((Ideal.eq_top_iff_one _).2 (e ▸ add_mem (w.mul_mem_left _ lw) (w.mul_mem_left _ o)))
  have fx : ∀ g ∈ w.inertia (K ≃ₐ[ℚ] K), ∀ n x, x ^ p ^ n = 1 → g x = x := fun g i n x e => inertia_fixes_prime_pow_root_of_unit m pw i (u := 1) (by simpa using (Ideal.ne_top_iff_one _).1 m.ne_top) (by simpa)
  obtain ⟨t, h⟩ := exists_compatible_prime_pow_roots₂ (p := p) (l : K)
  have t0 : ∀ n, t n ≠ 0 := fun n => ne_zero_pow (NeZero.ne _) ((h n).1.trans_ne (NeZero.ne _))
  obtain ⟨κ, kc, k⟩ := exists_continuous_kummer_exponent (k := ℚ) ep h t0 (by simp)
  have un : ∀ g n (j : ℕ), g (t n) = ε n ^ j * t n → toZModPow n (κ g) = j := fun g n j d => (primitiveRoot_pow_eq_pow_iff_zmod₄ (ep n).1).1 (mul_right_cancel₀ (t0 n) ((k g n).symm.trans d))
  let f : w.inertia (K ≃ₐ[ℚ] K) →* Multiplicative ℤ_[p] := .mk' (κ ·) fun g g' => ext_of_toZModPow.1 fun n => (un _ n _ (by
    rw [Subgroup.coe_mul, AlgEquiv.mul_apply, k g', map_mul, map_pow, fx g g.2 n _ (ep n).1.1, k g, mul_left_comm, ← mul_assoc, ← pow_add])).trans ((Nat.cast_add ..).trans (map_add (toZModPow n) (κ g) (κ g')).symm)
  refine ⟨?_, fun ψ c a τ g u e => ?_, fun a => ⟨fun ⟨d, o, e⟩ n => ?_, fun o => ?_⟩⟩
  · obtain ⟨g, i, o⟩ : ∃ g ∈ w.inertia (K ≃ₐ[ℚ] K), IsUnit (κ g) := by
      by_contra! o
      refine hp.out.not_dvd_one (pow_one p ▸ Int.natCast_dvd_natCast.1 ((dvd_padicValRat_of_inertia_fixes_root l1 (x := l) (NeZero.ne _) ((h 1).1.trans (map_natCast _ l).symm) fun v a b g j => ?_).trans (padicValRat.self l1.one_lt).dvd))
      obtain ⟨s, rfl⟩ := exists_smul_eq_of_maximal_over_same_prime m l1 lw a b
      obtain ⟨g, i, rfl⟩ := (gal_inertia w s).le j
      refine s.eq_symm_apply.1 ((FourPuncturedLine.apply_eq_mul_of_pow_eq (z := s.symm (t 1)) (NeZero.ne (p ^ 1)) (fx g i 1) (by rw [← map_pow, (h 1).1, map_natCast]) (k g 1)).trans ?_)
      rw [(primitiveRoot_pow_eq_pow_iff_zmod₄ (ep 1).1 (j := 0)).2 (((prime_pow_dvd_sub_iff_toZModPow_eq _ 0 1).1 (by simpa [← norm_lt_one_iff_dvd] using not_isUnit_iff.1 (o g i))).trans (by simp)), pow_zero, one_mul]
    obtain ⟨τ, i, e⟩ := mem_of_isClosed_of_forall_prime_pow_dvd_sub (a := 1) ((isCompact_inertia_and_stabilizer w).1.image kc).isClosed fun n => ⟨_, ⟨_, pow_mem i _, map_pow f ⟨g, i⟩ (o.unit⁻¹.1.appr n)⟩, 
      ((Ideal.mem_span_singleton.1 (appr_spec n o.unit⁻¹.1)).mul_right (κ g)).trans (show _ = 1 - o.unit⁻¹.1.appr n • κ g by simp [sub_mul]).dvd⟩
    exact ⟨τ, i, fun n x u => FourPuncturedLine.apply_eq_mul_of_pow_eq (NeZero.ne _) (fx τ i n) (u.trans (h n).1.symm) (by rw [k, e, (primitiveRoot_pow_eq_pow_iff_zmod₄ (ep n).1 (j := 1)).2 (by simp [natCast_appr_eq_toZModPow]), pow_one])⟩
  · have tq : ∀ x : AuxiliaryCoefficientType p, ∃ J : ℕ, (p : ℤ_[p]) ^ J • x = 0 := by
      rintro ⟨x⟩
      obtain ⟨J, o⟩ := pow_unbounded_of_one_lt ‖x‖ (Nat.one_lt_cast.2 hp.out.one_lt : (1 : ℝ) < p)
      exact ⟨J, (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_one.2 ⟨⟨p ^ J * x, by simpa using inv_mul_le_one_of_le₀ o.le (by positivity)⟩, by simp [Algebra.smul_def]; rfl⟩)⟩
    have := isCompact_iff_compactSpace.1 (isCompact_inertia_and_stabilizer w).1
    have := c.range_finite.to_subtype
    choose J o using tq
    obtain ⟨n, b⟩ := Finite.exists_le fun x : Set.range ψ => J x
    replace b : ∀ g (x y : ℤ_[p]), toZModPow n x = toZModPow n y → x • ψ g = y • ψ g := fun g x y e => ((pow_dvd_pow _ (b ⟨_, g, rfl⟩)).trans ((prime_pow_dvd_sub_iff_toZModPow_eq ..).2 e)).elim fun z e => sub_eq_zero.1 (by rw [← sub_smul, e, mul_comm, mul_smul, o, smul_zero])
    obtain ⟨U, v, v'⟩ := (mem_nhds_subtype ..).1 ((c.eventually_eq 1).and (((isLocallyConstant_toZModPow₉ n).comp_continuous (kc.comp continuous_subtype_val)).eventually_eq 1))
    obtain ⟨s, y⟩ := exists_inertia_cyclic_up_to_prime_to_p m pw v
    let F : w.inertia (K ≃ₐ[ℚ] K) →* Multiplicative (AuxiliaryCoefficientType p) := .mk' ψ a
    replace y : ∀ g, ∃ j : ℕ, ψ g = (j : ℤ_[p]) • ψ s ∧ toZModPow n (κ g) = j * toZModPow n (κ s) := fun g => (y g).imp fun j ⟨N, z, y⟩ => by
      have i : IsUnit (N : ℤ_[p]) := isUnit_iff.2 (norm_natCast_eq_one_iff.2 (hp.out.coprime_iff_not_dvd.2 z))
      have y1 : (F _).toAdd = (F 1).toAdd := (v' y).1
      have y2 : toZModPow n (f _).toAdd = toZModPow n (f 1).toAdd := (v' y).2
      simp only [map_pow, map_mul, map_inv, map_one, toAdd_pow, toAdd_mul, toAdd_inv, toAdd_one, ← Nat.cast_smul_eq_nsmul ℤ_[p], i.smul_eq_zero, smul_eq_mul, map_zero, (i.map _).mul_right_eq_zero, map_add, map_neg, add_neg_eq_zero] at y1 y2
      exact ⟨y1, y2.trans (congrArg (· * _) (map_natCast ..))⟩
    obtain ⟨i, i1, i2⟩ := y τ
    obtain ⟨j, j1, j2⟩ := y g
    rw [un _ n 1 (by simpa using (e n _ (h n).1).1)] at i2
    rw [un _ n _ (e n _ (h n).1).2, natCast_appr_eq_toZModPow] at j2
    rw [i1, j1, smul_smul]
    exact b _ _ _ (by rw [map_mul, j2, map_natCast, map_natCast, mul_assoc, mul_comm _ (i : ZMod (p ^ n)), ← i2, Nat.cast_one, mul_one])
  · classical
    let := Ideal.Quotient.field w
    have : CharP (𝓞 K ⧸ w) l := (CharP.charP_iff_prime_eq_zero l1).2 (Ideal.Quotient.eq_zero_iff_mem.2 lw)
    let x : 𝓞 K := ⟨ε n, (ep n).1.isIntegral (NeZero.pos _)⟩
    have x1 : x ^ p ^ n = 1 := Subtype.ext (ep n).1.1
    let D := Ideal.quotientMap w (MulSemiringAction.toRingHom _ _ d) fun y u => o.le (Ideal.smul_mem_pointwise_smul d y w u)
    obtain ⟨S, s⟩ := (((isOfFinOrder_iff_pow_eq_one.2 ⟨_, NeZero.pos _, x1⟩).finite_powers.image (Ideal.Quotient.mk w)).subset (t := Set.range fun k => Ideal.Quotient.mk w (x ^ l ^ k)) (by rintro _ ⟨k, rfl⟩; exact ⟨_, ⟨_, rfl⟩, rfl⟩)).exists_finset
    have b : (∏ y ∈ S, (X - C y)).map (frobenius _ l) = ∏ y ∈ S, (X - C y) := by
      simp only [Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
      rw [← Finset.prod_image (f := fun y => X - C y) (frobenius (𝓞 K ⧸ w) l).injective.injOn, Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun y u => (s _).2 (((s y).1 u).elim fun k e => ⟨k + 1, by
        simp [← e, frobenius_def, pow_succ, pow_mul]⟩)) (Finset.card_image_of_injective _ (frobenius (𝓞 K ⧸ w) l).injective).ge]
    have c := (congrArg (eval (D (Ideal.Quotient.mk w x))) (Polynomial.ext (p := (∏ y ∈ S, (X - C y)).map D) (q := ∏ y ∈ S, (X - C y)) fun i => ((mem_bot_iff_intCast l _).1 ((Subfield.mem_bot_iff_pow_eq_self _ l).2 ((coeff_map _ i).symm.trans (congrArg (coeff · i) b)))).elim fun z e => by
      rw [coeff_map D, ← e, map_intCast])).symm.trans (eval_map_apply ..)
    rw [eval_prod, eval_prod, Finset.prod_eq_zero (f := fun j => eval (Ideal.Quotient.mk w x) (X - C j)) ((s _).2 ⟨0, rfl⟩) (by simp), map_zero, Finset.prod_eq_zero_iff] at c
    obtain ⟨y, u, c⟩ := c
    refine ((s y).1 u).imp fun k z => (prime_pow_dvd_sub_iff_toZModPow_eq ..).2 (((primitiveRoot_pow_eq_pow_iff_zmod₄ (ep n).1 (j := l ^ k)).1 (e ▸ (map_root_system_eq_pow_cyclotomic_appr ep d n).symm.trans (congrArg Subtype.val (eq_of_prime_pow_roots_of_unity_sub_mem m pw (x := d • x) (by rw [← smul_pow', x1, smul_one]) (by rw [pow_right_comm, x1, one_pow])
      (Ideal.Quotient.eq.1 (Eq.trans (show D (Ideal.Quotient.mk w x) = y by simpa [sub_eq_zero] using c) z.symm)))))).trans (by simp))
  obtain ⟨φ, fb⟩ := exists_frobenius_of_isMaximal (K := ℚ) w m
  have N : Ideal.absNorm (w.comap (algebraMap (𝓞 ℚ) (𝓞 K))) = l := by rw [← span_prime_eq_comap m l1 lw, Ideal.absNorm_span_natCast, RingOfIntegers.rank, Module.finrank_self, pow_one]
  obtain ⟨d, u, v⟩ := mem_of_isClosed_of_forall_prime_pow_dvd_sub (a := a) ((isCompact_inertia_and_stabilizer w).2.image (Units.continuous_val.comp (cyclotomicCharacter.continuous p ℚ K))).isClosed fun n => (o n).elim fun k e =>
    ⟨_, ⟨φ ^ k, pow_mem (show φ ∈ MulAction.stabilizer _ w from tw_stab (N ▸ l1.pos) fb) k, (congrArg Units.val (map_pow (cy p ℚ K) φ k)).trans (by rw [Units.val_pow_eq_pow_val, cyclotomic_frobenius_eq_absNorm₂ m pw fb, N])⟩, e⟩
  exact ⟨d, u, Units.ext v⟩
end ProPGrothendieck.GrothendieckReductions.M.T
