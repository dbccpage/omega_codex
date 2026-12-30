import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Assembly.PadicLogarithm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.KummerCharacters.GeometricKummerMoments

noncomputable section
namespace ProPGrothendieck.KummerCharacters₂
open PadicInt Polynomial Filter Finset
variable {p : ℕ} [Fact p.Prime]
theorem toZModPow_eq_iff_pow_dvd_sub₄ {N : ℕ} {a b : ℤ_[p]} : toZModPow N a = toZModPow N b ↔ (p : ℤ_[p]) ^ N ∣ a - b := by
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, ker_toZModPow, Ideal.mem_span_singleton]
theorem tendsto_zero_of_pow_dvd {x : ℕ → ℤ_[p]} (h : ∀ N, (p : ℤ_[p]) ^ N ∣ x N) : Tendsto x atTop (nhds 0) :=
  squeeze_zero_norm (fun N => let ⟨c, e⟩ := h N; by rw [e, norm_mul, norm_pow]; exact mul_le_of_le_one_right (by positivity) c.2)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) ((norm_lt_one_iff_dvd _).2 dvd_rfl))
theorem exists_teichmuller_char_injective_mod_p (p : ℕ) [Fact p.Prime] : ∃ ω : (ZMod p)ˣ →* ℤ_[p], ∀ a b, (p : ℤ_[p]) ∣ ω a - ω b → a = b := by
  obtain ⟨ω, i⟩ : ∃ ω : (ZMod p)ˣ →* ℤ_[p], ∀ a, ω a = 1 → a = 1 := ⟨((WittVector.equiv p).toMonoidHom.comp (WittVector.teichmuller p)).comp (Units.coeHom _), fun a e => Units.ext (by
    simpa using congrArg (·.coeff 0) ((WittVector.equiv p).injective (e.trans (map_one _).symm)))⟩
  refine ⟨ω, fun a b h => mul_inv_eq_one.1 (i _ (by_contra fun n => ?_))⟩
  replace h : (p : ℤ_[p]) ∣ ω (a * b⁻¹) - 1 := by simpa [sub_mul, ← map_mul] using h.mul_right (ω b⁻¹)
  have := dvd_sum (s := range (p - 1)) fun i _ => h.trans (sub_one_dvd_pow_sub_one _ i)
  rw [sum_sub_distrib, (mul_eq_zero.1 ((geom_sum_mul _ _).trans (by rw [← map_pow, ZMod.units_pow_card_sub_one_eq_one, map_one, sub_self]))).resolve_right (sub_ne_zero.2 n)] at this
  exact prime_p.not_dvd_one (by simpa [Nat.cast_pred (Fact.out : p.Prime).pos] using this.add (dvd_refl _))
theorem X_pow_sub_C_eq_prod_of_injective {F ι : Type} [Field F] [Fintype ι] {n : ℕ} (n0 : n ≠ 0) (c : Fintype.card ι = n) {x : ι → F} (i : x.Injective) {y : F} (h : ∀ t, x t ^ n = y) : X ^ n - C y = ∏ t, (X - C (x t)) :=
  eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C _ _) (monic_X_pow_sub_C _ n0) (Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C i) fun t => by simp [dvd_iff_isRoot, h])
    (by rw [natDegree_X_pow_sub_C, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]; simp [c])
theorem pow_dvd_one_add_pow_sub_iff_modEq (hp : p ≠ 2) {N i j : ℕ} : (p : ℤ_[p]) ^ (N + 1) ∣ (1 + p) ^ i - (1 + p) ^ j ↔ i ≡ j [MOD p ^ N] := by
  have := ZMod.orderOf_one_add_prime Fact.out hp N
  rw [← toZModPow_eq_iff_pow_dvd_sub₄, ← this, ← (isOfFinOrder_iff_pow_eq_one.2 ⟨_, pow_pos (Fact.out : p.Prime).pos N, this ▸ pow_orderOf_eq_one _⟩).pow_eq_pow_iff_modEq]; simp
theorem dvd_one_add_pow_sub_one (i : ℕ) : (p : ℤ_[p]) ∣ (1 + p) ^ i - 1 := by simpa using sub_one_dvd_pow_sub_one (1 + p : ℤ_[p]) i
theorem sum_zmod_pow_eq_sum_units_add_sum_nonunits (hp : p ≠ 2) {ω : (ZMod p)ˣ →* ℤ_[p]} (h : ∀ a b, (p : ℤ_[p]) ∣ ω a - ω b → a = b) {N : ℕ} {M : Type} [AddCommMonoid M] (F : ZMod (p ^ (N + 1)) → M) :
    ∑ a, F a = ∑ i ∈ range (p ^ N), ∑ η, F (toZModPow (N + 1) (ω η * (1 + p) ^ i)) + ∑ b : ZMod (p ^ N), F (toZModPow (N + 1) (p * b.val)) := by
  have u := fun η => (Group.isUnit η).map ω
  have t : ∀ η i, (p : ℤ_[p]) ∣ ω η * (1 + p) ^ i - ω η := fun η i => by simpa [mul_sub] using (dvd_one_add_pow_sub_one i).mul_left (ω η)
  have d : (p : ℤ_[p]) ∣ p ^ (N + 1) := dvd_pow_self _ (by simp)
  have n : ∀ η i y, ¬ (p : ℤ_[p]) ^ (N + 1) ∣ ω η * (1 + p) ^ i - p * y := fun η i y e => prime_p.not_isUnit (isUnit_of_dvd_unit (by simpa using ((d.trans e).add (dvd_mul_right _ y)).sub (t η i)) (u η))
  rw [sum_range, ← Fintype.sum_prod_type', ← ((Fintype.bijective_iff_injective_and_card (Sum.elim (fun x : Fin (p ^ N) × (ZMod p)ˣ => toZModPow (N + 1) (ω x.2 * (1 + p : ℤ_[p]) ^ x.1.1))
    fun b : ZMod (p ^ N) => toZModPow (N + 1) (p * b.val : ℤ_[p]))).2 ⟨?_, ?_⟩).sum_comp, Fintype.sum_sum_type]
  · rfl
  · rintro (⟨i, a⟩ | a) (⟨j, b⟩ | b) e <;> replace e := toZModPow_eq_iff_pow_dvd_sub₄.1 e
    · obtain rfl := h a b (by simpa using ((d.trans e).sub (t a i)).add (t b j))
      rw [← mul_sub, (u a).dvd_mul_left, pow_dvd_one_add_pow_sub_iff_modEq hp] at e
      rw [show i = j from Fin.ext (e.eq_of_lt_of_lt i.2 j.2)]
    · exact (n _ _ _ e).elim
    · exact (n _ _ _ (dvd_sub_comm.1 e)).elim
    · rw [← mul_sub, pow_succ', mul_dvd_mul_iff_left prime_p.ne_zero, ← toZModPow_eq_iff_pow_dvd_sub₄] at e
      simpa using e
  · simp [Nat.totient_prime (Fact.out : p.Prime), pow_succ, ← Nat.mul_succ, Nat.sub_add_cancel (Fact.out : p.Prime).pos]
theorem exists_quotient_tendsto_zero_sub_prod_mul (s : Finset ℤ_[p]) (F : ℕ → ℤ_[p][X]) (h : ∀ z ∈ s, Tendsto (fun N => (F N).eval z) atTop (nhds 0)) : ∃ Q : ℕ → ℤ_[p][X], ∀ l : ℤ_[p][X] →ₗ[ℤ_[p]] ℤ_[p],
    Tendsto (fun N => l (F N - (∏ z ∈ s, (X - C z)) * Q N)) atTop (nhds 0) := by
  classical
  induction s using Finset.induction_on generalizing F with
  | empty => exact ⟨F, by simp⟩
  | insert a s n i =>
    have e := fun N => mul_divByMonic_eq_iff_isRoot.2 (show IsRoot (F N - C ((F N).eval a)) a by simp)
    obtain ⟨Q, q⟩ := i (fun N => (F N - C ((F N).eval a)) /ₘ (X - C a)) fun z m => tendsto_zero_iff_norm_tendsto_zero.2 (by
      have y : ‖z - a‖ ≠ 0 := by simpa [sub_eq_zero] using fun e : z = a => n (e ▸ m)
      convert ((h z (by simp [m])).sub (h a (by simp))).norm.const_mul ‖z - a‖⁻¹ using 2 with N
      · rw [eq_inv_mul_iff_mul_eq₀ y, ← norm_mul]; simpa using congrArg (‖eval z ·‖) (e N)
      simp)
    refine ⟨Q, fun l => ?_⟩
    convert (q (l.comp (LinearMap.mulLeft _ (X - C a)))).add ((h a (by simp)).mul_const (l 1)) using 2 with N
    · rw [← smul_eq_mul _ (l 1), ← map_smul, LinearMap.comp_apply, ← map_add, LinearMap.mulLeft_apply, mul_sub, e, prod_insert n, smul_eq_C_mul]; congr 1; ring
    simp
theorem eq_zero_of_pow_dvd_sum_coeff {Z : Set ℤ_[p]} (z : Z.Infinite) (z1 : ∀ x ∈ Z, (p : ℤ_[p]) ∣ x - 1) (A : ℕ → ℕ → ℤ_[p]) (h : ∀ x ∈ Z, ∀ N, (p : ℤ_[p]) ^ N ∣ ∑ i ∈ range (p ^ N), A N i * x ^ i) (M : ℕ)
    {a : ℤ_[p]} (e : ∀ D, ∑ t ∈ range (p ^ D), A (D + M) (p ^ M * t) = a) : a = 0 := by
  have pp := pow_pos (Fact.out : p.Prime).pos M
  obtain ⟨l, l1⟩ : ∃ l : ℤ_[p][X] →ₗ[ℤ_[p]] ℤ_[p], ∀ i c, l (monomial i c) = if p ^ M ∣ i then c else 0 :=
    ⟨lsum fun i => if p ^ M ∣ i then .id else 0, fun i c => by rw [lsum_apply, sum_monomial_index] <;> split_ifs <;> rfl⟩
  refine ext_of_toZModPow.1 fun r => toZModPow_eq_iff_pow_dvd_sub₄.2 (Ideal.mem_span_singleton.1 ?_)
  obtain ⟨s, s1, s2⟩ := z.exists_subset_card_eq (r + p ^ M * r)
  obtain ⟨Q, q⟩ := exists_quotient_tendsto_zero_sub_prod_mul s (fun D => ∑ i ∈ range (p ^ (D + M)), monomial i (A (D + M) i)) fun x m => by
    simpa [eval_finsetSum, Function.comp_def] using (tendsto_zero_of_pow_dvd (h x (s1 m))).comp (tendsto_add_atTop_nat M)
  refine (IsNoetherianRing.isClosed_ideal _).mem_of_tendsto ((q l).const_sub a) (.of_forall fun D => ?_)
  rw [map_sub, map_sum, show ∑ _ ∈ _, _ = a by
    simp only [l1, ← sum_filter, ← e D]
    exact (sum_nbij (p ^ M * ·) (by simp [pow_add, mul_comm (p ^ D), pp]) (mul_right_injective₀ pp.ne').injOn (by
      rintro _ m; obtain ⟨m, t, rfl⟩ := mem_filter.1 m; exact ⟨t, by simpa [pow_add, mul_comm (p ^ D), pp] using m, rfl⟩) fun _ _ => rfl).symm, sub_sub_cancel]
  let π := Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p][X]) ^ r, X ^ p ^ M - 1})
  have a1 : π p ^ r = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (.inl rfl))
  have a2 : π (X - 1) ^ (p ^ M * r) = 0 := by
    obtain ⟨w, y⟩ := exists_add_pow_prime_pow_eq (Fact.out : p.Prime) (X - 1 : ℤ_[p][X]) 1 M
    rw [pow_mul, ← map_pow π _ (p ^ M), show (X - 1) ^ _ = X ^ p ^ M - 1 + (p : ℤ_[p][X]) * -((X - 1) * w) by rw [sub_add_cancel] at y; rw [y]; ring, map_add,
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (.inr rfl)), zero_add, map_mul, mul_pow, a1, zero_mul]
  have := Ideal.prod_mem_prod (s := s) (I := fun _ => Ideal.span {π p} ⊔ Ideal.span {π (X - 1)}) (x := fun z => π (X - C z)) fun z m => by
    obtain ⟨c, y⟩ := z1 z (s1 m)
    rw [show X - C z = (p : ℤ_[p][X]) * -C c + (X - 1) by rw [sub_eq_iff_eq_add.1 y]; simp; ring, map_add, map_mul]
    exact Submodule.add_mem_sup (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)) (Ideal.mem_span_singleton_self _)
  rw [prod_const, s2, ← map_prod] at this
  obtain ⟨u, v, y⟩ := Ideal.mem_span_pair.1 (Ideal.mul_mem_right (Q D) _ (Ideal.Quotient.eq_zero_iff_mem.1 (by
    simpa only [Ideal.span_singleton_pow, a1, a2, Ideal.span_singleton_zero, sup_idem, Ideal.mem_bot] using Ideal.sup_pow_add_le_pow_sup_pow this)))
  have b : ∀ v, l (v * (X ^ p ^ M - 1)) = 0 := fun v => v.induction_on' (fun _ _ a b => by rw [add_mul, map_add, a, b, add_zero]) fun i c => by simp [mul_sub, monomial_mul_X_pow, l1]
  rw [← y, map_add, b, add_zero, ← C_eq_natCast, ← C_pow, mul_comm, ← smul_eq_C_mul, map_smul]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
theorem exists_int_valued_preserving_relations {ι : Type} [Fintype ι] (v : ι → ℤ_[p]) : ∃ r : ℤ_[p] → ℤ, (∀ o, v o = 1 → 0 < r 1) ∧ ∀ l : ι → ℤ, ∑ i, l i • v i = 0 → ∑ i, l i * r (v i) = 0 := by
  obtain ⟨φ, e⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero (α := ℚ_[p]))
  obtain ⟨b, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) fun i => φ (v i)
  have t : ∀ i, ((b.1 * b.1 * φ (v i)).num : ℚ) = b.1 * b.1 * φ (v i) := fun i => let ⟨c, y⟩ := h i; by
    rw [mul_assoc, ← zsmul_eq_mul (φ _), ← y, eq_intCast, ← Int.cast_mul, Rat.num_intCast]
  refine ⟨fun x => (b.1 * b.1 * φ x).num, fun _ _ => by simp [e, nonZeroDivisors.ne_zero b.2], fun l y => Int.cast_injective (α := ℚ) ?_⟩
  have := congrArg (fun x => b.1 * b.1 * φ (Coe.ringHom x)) y
  simp only [map_sum, map_zsmul, map_zero, mul_zero, mul_sum] at this
  rw [Int.cast_zero, ← this, Int.cast_sum]
  exact sum_congr rfl fun i _ => by rw [Int.cast_mul, t, zsmul_eq_mul, mul_left_comm]; rfl
theorem false_of_prod_one_sub_sq_eq {F : Type} [Field F] [CharZero F] (Z : ℕ → AddChar ℤ_[p] F) (z : ∀ N a, Z N a = 1 ↔ (p : ℤ_[p]) ^ N ∣ a) (ω : (ZMod p)ˣ →* ℤ_[p]) (r : ℤ_[p] → ℤ) (r1 : 0 < r 1) (r2 : 0 < r (-1))
    (h : ∀ N (t : ℕ), (∏ η, (1 - Z (N + 1) ((1 + p * t) * ω η)) ^ (r (ω η)).toNat) ^ 2 = (∏ η, (1 - Z (N + 1) ((1 + p * t) * ω η)) ^ (-r (ω η)).toNat) ^ 2) : False := by
  classical
  have k : ∀ T : AddMonoidAlgebra F ℤ_[p], (∀ N (t : ℕ), AddMonoidAlgebra.lift F F _ ((Z (N + 1)).mulShift (1 + p * t)).toMonoidHom T = 0) → T = 0 := fun T y => by
    ext x
    obtain ⟨N, n⟩ := ((eventually_all_finset T.coeff.support).2 fun a _ => show ∀ᶠ N in atTop, (p : ℤ_[p]) ^ N ∣ a - x → a = x from (em (a = x)).elim (fun e => .of_forall fun _ _ => e) fun e =>
      let ⟨N, n⟩ := not_forall.1 (mt ext_of_toZModPow.1 e); (eventually_ge_atTop N).mono fun _ l d => (n (toZModPow_eq_iff_pow_dvd_sub₄.2 ((pow_dvd_pow _ l).trans d))).elim).exists
    have := sum_eq_zero (s := range (p ^ N)) fun t _ => mul_eq_zero_of_left (y N t) (Z (N + 1) (-((1 + p * t) * x)))
    simp only [AddMonoidAlgebra.lift_apply, Finsupp.sum, sum_mul, smul_eq_mul, mul_assoc, AddChar.toMonoidHom_apply, toAdd_ofAdd, AddChar.mulShift_apply, ← AddChar.map_add_eq_mul] at this
    rw [sum_comm, sum_eq_single x (fun a m e => ?_) fun m => by simp [Finsupp.notMem_support_iff.1 m]] at this
    · simpa [(Fact.out : p.Prime).ne_zero] using this
    simp only [show ∀ t : ℕ, (1 + p * t) * a + -((1 + p * t) * x) = (a - x) + t • (p * (a - x)) from fun t => by rw [nsmul_eq_mul]; ring, AddChar.map_add_eq_mul, AddChar.map_nsmul_eq_pow, ← mul_sum]
    rw [(mul_eq_zero.1 ((geom_sum_mul (Z (N + 1) (p * (a - x))) (p ^ N)).trans (sub_eq_zero.2 (by rw [← AddChar.map_nsmul_eq_pow, z]; exact ⟨a - x, by simp [pow_succ, mul_assoc]⟩)))).resolve_right
      (sub_ne_zero.2 fun q => e (n a m (by rwa [z, pow_succ', mul_dvd_mul_iff_left prime_p.ne_zero] at q))), mul_zero, mul_zero]
  let ψ : ℤ_[p] →+ _ := (Submodule.span ℚ {(1 : ℚ_[p])}).mkQ.toAddMonoidHom.comp Coe.ringHom.toAddMonoidHom
  have := congrArg (AddMonoidAlgebra.mapDomainRingHom F ψ) (sub_eq_zero.1 (k ((∏ η, (1 - .single (ω η) 1) ^ (r (ω η)).toNat) ^ 2 - (∏ η, (1 - .single (ω η) 1) ^ (-r (ω η)).toNat) ^ 2)
    fun N t => by simpa [sub_eq_zero] using h N t))
  simp only [map_pow, map_prod, map_sub, map_one, AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single] at this
  rw [prod_eq_zero (mem_univ 1) (by rw [map_one, show ψ 1 = 0 from (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_span_singleton_self _), ← AddMonoidAlgebra.one_def, sub_self,
    zero_pow (by omega)]), zero_pow two_ne_zero, eq_comm, pow_eq_zero_iff two_ne_zero, prod_eq_zero_iff] at this
  obtain ⟨η, -, e⟩ := this
  rw [pow_eq_zero_iff', sub_eq_zero, AddMonoidAlgebra.one_def, AddMonoidAlgebra.single_left_inj one_ne_zero] at e
  obtain ⟨q, w⟩ := Submodule.mem_span_singleton.1 ((Submodule.Quotient.mk_eq_zero _).1 e.1.symm)
  replace w : (q : ℚ_[p]) = ω η := by rwa [Rat.smul_one_eq_cast] at w
  have : q ^ (p - 1) = 1 := Rat.cast_injective (α := ℚ_[p]) (by rw [Rat.cast_pow, w, ← PadicInt.coe_pow, ← map_pow, ZMod.units_pow_card_sub_one_eq_one]; simp)
  rcases (pow_eq_one_iff_of_ne_zero (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt).ne').1 this with rfl | ⟨rfl, -⟩
  · rw [show ω η = 1 from Subtype.ext (by simpa using w.symm)] at e; omega
  · rw [show ω η = -1 from Subtype.ext (by simpa using w.symm)] at e; omega
theorem exists_mem_inf_ker_pair_eq {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] (χ : G →* ℤ_[p]ˣ) (D : Subgroup G) (c : IsClosed (D ⊓ χ.ker).carrier) (s : ∀ u, ∃ σ ∈ D, χ σ = u) (n n' : ℕ)
    (w : G → ℤ_[p] × ℤ_[p]) (w1 : ContinuousOn w χ.ker) (w2 : ∀ g ∈ χ.ker, ∀ h ∈ χ.ker, w (g * h) = w g + w h)
    (w3 : ∀ σ, ∀ g ∈ χ.ker, w (σ * g * σ⁻¹) = (χ σ ^ (n + 1) * (w g).1, χ σ ^ (n' + 1) * (w g).2))
    (w4 : ∀ g ∈ χ.ker, (w g).1 - (w g).2 ∈ Ideal.span (Set.range fun b : ℤ_[p]ˣ => b.1 ^ n - b ^ n')) {d} (m : d ∈ D ⊓ χ.ker) {u v : ℤ_[p]ˣ} (e : w d = (u.1, v.1)) :
    ∀ g ∈ χ.ker, ∃ d ∈ D ⊓ χ.ker, w d = w g := fun g y => by
  let I : AddSubmonoid (ℤ_[p] × ℤ_[p]) := ⟨⟨w '' (D ⊓ χ.ker).carrier, by rintro _ _ ⟨a, i, rfl⟩ ⟨b, j, rfl⟩; exact ⟨_, (D ⊓ χ.ker).mul_mem i j, w2 a i.2 b j.2⟩⟩, 1, (D ⊓ χ.ker).one_mem, by
    simpa using w2 1 (one_mem _) 1 (one_mem _)⟩
  let J : Submodule ℤ_[p] _ := ⟨I, fun t x i => denseRange_natCast.induction_on (p := fun t => t • x ∈ I) t ((c.isCompact.image_of_continuousOn (w1.mono fun _ => And.right)).isClosed.preimage
    (by fun_prop)) fun k => by simpa only [Nat.cast_smul_eq_nsmul] using I.nsmul_mem i k⟩
  have a : (u.1, v.1) ∈ J := ⟨d, m, e⟩
  have := (Submodule.span_le (p := J.comap (.inl _ _ _))).2 (by
    rintro _ ⟨b, rfl⟩
    obtain ⟨σ, i, rfl⟩ := s b
    convert J.smul_mem (χ σ * u)⁻¹.1 (sub_mem (show _ ∈ J from ⟨_, ⟨D.mul_mem (D.mul_mem i m.1) (D.inv_mem i), χ.normal_ker.conj_mem _ m.2 _⟩, w3 σ d m.2⟩) (J.smul_mem (χ σ ^ (n' + 1)) a)) using 1
    refine iff_of_eq (congrArg (· ∈ J) (Prod.ext ((Units.eq_inv_mul_iff_mul_eq _).2 ?_) (by simp [e])))
    simp [e]; ring) (sub_mem (w4 g y) (Ideal.mul_mem_left _ ((w g).2 * v⁻¹.1) (w4 d m.2)))
  convert J.add_mem this (J.smul_mem ((w g).2 * v⁻¹.1) a) using 1
  exact iff_of_eq (congrArg (· ∈ J) (Prod.ext (by simp [e, mul_sub]) (by simp)))
end ProPGrothendieck.KummerCharacters₂
end
noncomputable section
namespace ProPGrothendieck.KummerCharacters₂
open PadicInt Polynomial Finset NumberField ProPGrothendieck.MeasureValuedCocycles
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω]
def IsCompatibleRootCharacterSystem (Z : ℕ → AddChar ℤ_[p] Ω) : Prop := ∀ N, (∀ a, Z N a = 1 ↔ (p : ℤ_[p]) ^ N ∣ a) ∧ (∀ a, Z (N + 1) (p * a) = Z N a) ∧ ∀ ξ, ξ ^ p ^ N = 1 → ∃ a, Z N a = ξ
theorem exists_zc_eq_root_pow_toZModPow {ε : ℕ → Ω} (h : AbsoluteGrothendieck.CurveSurfaceGroup.Eps p ε) : ∃ Z, IsCompatibleRootCharacterSystem Z ∧ ∀ N (a : ℤ_[p]), Z N a = ε N ^ (toZModPow N a).val := by
  refine ⟨fun N => (AddChar.zmodChar _ (h N).1.pow_eq_one).compAddMonoidHom (toZModPow N).toAddMonoidHom, fun N => ⟨fun a => ?_, fun a => ?_, fun ξ e => ?_⟩, fun _ _ => rfl⟩
  · exact ((AddChar.zmodChar_primitive_of_primitive_root _ (h N).1).zmod_char_eq_one_iff _ _).trans (by simpa using toZModPow_eq_iff_pow_dvd_sub₄ (a := a) (b := 0))
  · rw [← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
    show (_ ^ _) ^ _ = ε N ^ (toZModPow N a).val
    rw [pow_right_comm, (h N).2, ← cast_toZModPow N _ N.le_succ, ← ZMod.natCast_val, ZMod.val_natCast, ← pow_eq_pow_mod _ (h N).1.pow_eq_one]; rfl
  · obtain ⟨i, l, rfl⟩ := (h N).1.eq_pow_of_pow_eq_one e
    exact ⟨i, show ε N ^ (toZModPow N (i : ℤ_[p])).val = _ by rw [map_natCast, ZMod.val_cast_of_lt l]⟩
variable {Y : ℕ → AddChar ℤ_[p] Ω} (y : IsCompatibleRootCharacterSystem Y)
include y
theorem rootSystem_pow_prime_pow_eq_one (N a) : Y N a ^ p ^ N = 1 := by rw [← AddChar.map_nsmul_eq_pow, (y N).1]; simp
theorem compatibleRoot_eq_iff_pow_dvd_sub {N a b} : Y N a = Y N b ↔ (p : ℤ_[p]) ^ N ∣ a - b := by
  rw [← (y N).1, AddChar.map_sub_eq_div, div_eq_one_iff_eq ((Y N).val_isUnit b).ne_zero]
theorem compatibleRoot_add_pow (D N a) : Y (D + N) a ^ p ^ D = Y N a := D.rec (by simp) fun D i => by
  rw [pow_succ', pow_mul, ← AddChar.map_nsmul_eq_pow _ p, nsmul_eq_mul, Nat.succ_add, (y _).2.1, i]
variable [CharZero Ω] [IsAlgClosure ℚ Ω]
theorem galois_apply_rootSystem_eq_cyclotomic_mul (σ : Ω ≃ₐ[ℚ] Ω) (N a) : σ (Y N a) = Y N (cy p ℚ Ω σ * a) := by
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed ℚ
  refine (cyclotomicCharacter.spec p (MulSemiringAction.toRingAut _ _ σ) _ (rootSystem_pow_prime_pow_eq_one y N a)).trans ?_
  rw [← AddChar.map_nsmul_eq_pow, compatibleRoot_eq_iff_pow_dvd_sub y, ← toZModPow_eq_iff_pow_dvd_sub₄]; simp [cy]
omit y in
variable (Y) in
def HasKummerCocycleValue (g : Ω ≃ₐ[ℚ] Ω) (u : Ω) (c : ℤ_[p]) : Prop := ∀ j r, r ^ p ^ j = u → g r = Y j c * r
theorem apply_eq_mul_of_pow_eq_of_cyclotomic_eq_one {g : Ω ≃ₐ[ℚ] Ω} (g1 : cy p ℚ Ω g = 1) {j : ℕ} {r s c : Ω} (r0 : r ≠ 0) (e : s ^ p ^ j = r ^ p ^ j) (h : g r = c * r) : g s = c * s := by
  obtain ⟨a, w⟩ := (y j).2.2 (s / r) (by rw [div_pow, e, div_self (pow_ne_zero _ r0)])
  rw [← div_mul_cancel₀ s r0, ← w, map_mul, h, galois_apply_rootSystem_eq_cyclotomic_mul y, g1, Units.val_one, one_mul, mul_left_comm]
omit y in
theorem exists_ne_zero_prime_pow_root (j : ℕ) {u : Ω} (h : u ≠ 0) : ∃ r ≠ 0, r ^ p ^ j = u :=
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed ℚ
  have n := pow_pos (Fact.out : p.Prime).pos j
  (IsAlgClosed.exists_pow_nat_eq u n).imp fun _ e => ⟨fun z => h (by rw [← e, z, zero_pow n.ne']), e⟩
theorem existsUnique_ku_of_fixed {g : Ω ≃ₐ[ℚ] Ω} (g1 : cy p ℚ Ω g = 1) {u} (u0 : u ≠ 0) (e : g u = u) : ∃! c, HasKummerCocycleValue Y g u c := by
  choose r r0 h using fun j => exists_ne_zero_prime_pow_root (p := p) j u0
  have cl : ∀ j, IsClosed {c | Y j c * r j = g (r j)} := fun j => IsLocallyConstant.isClosed_fiber ((IsLocallyConstant.iff_eventually_eq _).2 fun a =>
    ((isLocallyConstant_toZModPow₉ j).eventually_eq a).mono fun b e => by rw [(compatibleRoot_eq_iff_pow_dvd_sub y).2 (toZModPow_eq_iff_pow_dvd_sub₄.1 e)]) _
  obtain ⟨c, m⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _ (fun j c m => (apply_eq_mul_of_pow_eq_of_cyclotomic_eq_one y g1 (pow_ne_zero p (r0 _)) (by rw [h, ← pow_mul, ← pow_succ', h]) (by
    rw [map_pow, ← m, mul_pow, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, (y j).2.1])).symm) (fun j => ((y j).2.2 (g (r j) / r j) (by rw [div_pow, ← map_pow, h, e, div_self u0])).imp
      fun c w => (eq_div_iff (r0 j)).1 w) (cl 0).isCompact cl
  exact existsUnique_of_exists_of_unique ⟨c, fun j s w => apply_eq_mul_of_pow_eq_of_cyclotomic_eq_one y g1 (r0 j) (w.trans (h j).symm) (Set.mem_iInter.1 m j).symm⟩ fun a b s t => ext_of_toZModPow.1 fun j =>
    toZModPow_eq_iff_pow_dvd_sub₄.2 ((compatibleRoot_eq_iff_pow_dvd_sub y).1 (mul_right_cancel₀ (r0 j) ((s j _ (h j)).symm.trans (t j _ (h j)))))
theorem hasKummerCocycleValue_prod {g : Ω ≃ₐ[ℚ] Ω} (g1 : cy p ℚ Ω g = 1) {ι : Type} (s : Finset ι) {u : ι → Ω} {c : ι → ℤ_[p]} (u0 : ∀ i, u i ≠ 0) (h : ∀ i, HasKummerCocycleValue Y g (u i) (c i)) (a : ι → ℤ) :
    HasKummerCocycleValue Y g (∏ i ∈ s, u i ^ a i) (∑ i ∈ s, a i • c i) := fun j x e => by
  choose r r0 w using fun i => exists_ne_zero_prime_pow_root (p := p) j (u0 i)
  refine apply_eq_mul_of_pow_eq_of_cyclotomic_eq_one y g1 (r := ∏ i ∈ s, r i ^ a i) (prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (r0 i)) (e.trans ?_) ?_
  · exact (prod_congr rfl fun i _ => by rw [← w i, ← zpow_natCast, ← zpow_natCast, zpow_comm]).trans (prod_pow _ _ _)
  · rw [show Y j (∑ i ∈ s, a i • c i) = (Y j).toMonoidHom (.ofAdd (∑ i ∈ s, a i • c i)) from rfl, ofAdd_sum, map_prod, map_prod, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by rw [map_zpow₀, h i j _ (w i), mul_zpow, ← AddChar.map_zsmul_eq_zpow]; rfl
theorem fixes_galois_div_pow_of_cyclotomic_kernel (T : Subgroup (Ω ≃ₐ[ℚ] Ω)) {σ} (m : σ ∈ T) {c j : ℕ} (e : (cy p ℚ Ω σ).1 = c) {r : Ω} (r0 : r ≠ 0) (a : ∀ τ ∈ T, τ (r ^ p ^ j) = r ^ p ^ j)
    (b : ∀ τ ∈ T, cy p ℚ Ω τ = 1 → τ r = r) : ∀ τ ∈ T, τ (σ r / r ^ c) = σ r / r ^ c := fun τ n => by
  obtain ⟨x, w⟩ := (y j).2.2 (τ r / r) (by rw [div_pow, ← map_pow, a τ n, div_self (pow_ne_zero _ r0)])
  have := congrArg (σ * τ :) (b ((σ * τ)⁻¹ * (τ * σ)) (mul_mem (inv_mem (mul_mem m n)) (mul_mem n m)) (by rw [map_mul, map_inv, map_mul, map_mul, mul_comm (cy p ℚ Ω σ), inv_mul_cancel]))
  rw [← AlgEquiv.mul_apply, mul_inv_cancel_left, AlgEquiv.mul_apply, AlgEquiv.mul_apply] at this
  rw [map_div₀, map_pow, this, ← (eq_div_iff r0).1 w, map_mul, galois_apply_rootSystem_eq_cyclotomic_mul y, e, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ ((Y j).val_isUnit x).ne_zero)]
theorem torsion_isOfFinOrder_prod_zpow_of_relations (L : IntermediateField ℚ Ω) [FiniteDimensional ℚ L] {σ} (m : σ ∈ L.fixingSubgroup) {c : ℕ} (e : (cy p ℚ Ω σ).1 = c) (c1 : c ≠ 1) {ι : Type} [Fintype ι] (u : ι → (𝓞 L)ˣ)
    (v : ι → ℤ_[p]) (h : ∀ g, cy p ℚ Ω g = 1 → ∃ k : ι → ℤ_[p], (∀ i, HasKummerCocycleValue Y g ((u i).1 : L) (k i)) ∧ ∑ i, v i * k i = 0) (r : ι → ℤ)
    (w : ∀ l : ι → ℤ, ∑ i, l i • v i = 0 → ∑ i, l i * r i = 0) : IsOfFinOrder (∏ i, u i ^ r i) := by
  have : NumberField L := {}
  let f : (𝓞 L)ˣ →* Ω := ((algebraMap L Ω).comp (algebraMap (𝓞 L) L)).toMonoidHom.comp (Units.coeHom _)
  have f0 := fun x => ((Group.isUnit x).map f).ne_zero
  have : ∀ l : Additive (𝓞 L)ˣ →ₗ[ℤ] ℤ, l (.ofMul (∏ i, u i ^ r i)) = 0 := fun l => by
    have s : ∀ a : ι → ℤ, l (.ofMul (∏ i, u i ^ a i)) = ∑ i, l (.ofMul (u i)) * a i := fun a => by simp [mul_comm]
    refine (s r).trans (w _ (mul_left_cancel₀ (sub_ne_zero.2 (Nat.cast_ne_one.2 c1)) (ext_of_toZModPow.1 fun j => ?_)))
    obtain ⟨ρ, r0, q⟩ := exists_ne_zero_prime_pow_root (p := p) j (f0 (∏ i, u i ^ ((toZModPow j (v i)).val : ℤ)))
    have fx : ∀ τ ∈ L.fixingSubgroup, τ (ρ ^ p ^ j) = ρ ^ p ^ j := fun τ n => q ▸ n _
    have t := (InfiniteGalois.fixedField_fixingSubgroup L).le fun τ => fixes_galois_div_pow_of_cyclotomic_kernel y _ m e r0 fx (fun g _ g1 => by
      obtain ⟨k, k1, k2⟩ := h g g1
      rw [hasKummerCocycleValue_prod y g1 univ (fun i => f0 (u i)) k1 _ j ρ (by simpa only [map_prod, map_zpow] using q), (compatibleRoot_eq_iff_pow_dvd_sub y).2 (toZModPow_eq_iff_pow_dvd_sub₄.1 (_ : _ = toZModPow j 0)), AddChar.map_zero_eq_one, one_mul]
      simp [← k2]) τ.1 τ.2
    have s' := congrArg (Int.cast (R := ZMod (p ^ j))) (s fun i => (toZModPow j (v i)).val)
    generalize ∏ i, u i ^ ((toZModPow j (v i)).val : ℤ) = x at q s'
    have z : (⟨_, t⟩ : L) ^ p ^ j = (x / x ^ c).1 := Subtype.ext (show (σ ρ / ρ ^ c) ^ p ^ j = f (x / x ^ c) by rw [div_pow, ← map_pow, fx σ m, pow_right_comm, q, _root_.map_div, map_pow])
    have n := pow_pos (Fact.out : p.Prime).pos j
    obtain ⟨U, a⟩ := (isUnit_pow_iff (M := 𝓞 L) (a := (⟨_, IsIntegral.of_pow n (z ▸ RingOfIntegers.isIntegral_coe _)⟩ : 𝓞 L)) n.ne').1 ⟨x / x ^ c, Subtype.ext z.symm⟩
    have := congrArg (fun x => (l (.ofMul x) : ZMod (p ^ j))) (Units.ext (Subtype.ext (by rw [Units.val_pow_eq_pow_val, a]; exact z)) : U ^ p ^ j = x / x ^ c)
    simp only [ofMul_pow, ofMul_div, map_sub, map_nsmul, nsmul_eq_mul, Int.cast_mul, Int.cast_sub, Int.cast_natCast, ZMod.natCast_self, zero_mul, s'] at this
    simpa [sub_mul, sub_eq_zero, eq_comm (a := (0 : ZMod _)), eq_comm (a := _ * _)] using this
  obtain ⟨a, e⟩ := (Submodule.Quotient.mk_eq_zero (Submodule.torsion ℤ _)).1 ((Module.forall_dual_apply_eq_zero_iff ℤ _).1 fun φ => this (φ.comp (Submodule.mkQ _)))
  exact isOfFinOrder_iff_zpow_eq_one.2 ⟨a, nonZeroDivisors.ne_zero a.2, e⟩
omit y in
theorem exists_decomposition_moves_root_inv_prime (w : Ideal (𝓞 Ω)) (hw : w.IsMaximal) (m : (p : 𝓞 Ω) ∈ w) {z : Ω} (e : z ^ p * p = 1) : ∃ g : Ω ≃ₐ[ℚ] Ω, g • w = w ∧ g z ≠ z := by
  obtain ⟨τ, o⟩ := ((padic_log_lemma_five_holds p Ω).2.2 w hw m).1
  obtain ⟨g, rfl⟩ := (padic_log_lemma_five_holds p Ω).2.1 ((algebraMap (PadicAlgCl p) ℂ_[p]).comp (IsAlgClosed.lift : Ω →ₐ[ℚ] PadicAlgCl p)) τ
  rw [RingHom.comp_assoc] at o
  generalize RingHom.comp _ (g : Ω →+* Ω) = ι at o
  obtain ⟨b, -, h⟩ := CuspidalExtension.exists_continuous_galois_restriction₂ (L := ℚ) (L' := ℚ_[p]) ι fun c => ⟨c, by simp⟩
  by_contra! n
  obtain ⟨q, a⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ_[p]) (ι z)).2 fun s => (h s z).symm.trans (congrArg ι (n _ (Ideal.ext fun x => by
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, o, o, ← map_inv]
    exact iff_of_eq (congrArg (· < 1) ((PadicComplex.norm_extends p _).trans (((congrArg norm (h s⁻¹ x)).trans (spectralNorm_eq_of_equiv s⁻¹ _).symm).trans (PadicComplex.norm_extends p _).symm))))))
  replace e : q ^ p * p = 1 := (algebraMap _ (PadicAlgCl p)).injective (by simpa [a] using congrArg ι e)
  have := congrArg Padic.valuation e
  rw [Padic.valuation_mul (left_ne_zero_of_mul_eq_one e) (right_ne_zero_of_mul_eq_one e), Padic.valuation_pow, Padic.valuation_p, Padic.valuation_one] at this
  exact (Nat.prime_iff_prime_int.1 Fact.out).not_dvd_one ⟨-q.valuation, by linarith⟩
end ProPGrothendieck.KummerCharacters₂
