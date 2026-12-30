import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.CharacterExtension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Assembly.Reciprocity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Cocycles.Part06

noncomputable section
namespace ProPGrothendieck.RestrictedRamification
open NumberField MulAction Multiplicative ProPGrothendieck.MeasureValuedCocycles
open scoped Pointwise nonZeroDivisors
def clE {n : ℕ} {N : Type} [Field N] (e : Multiplicative (ZMod n) →* Nˣ) : Prop := Function.Injective e ∧ ∀ z : N, z ^ n = 1 → ∃ a, e a = z
theorem cl_e (p : ℕ) [Fact p.Prime] (N : Type) [Field N] [IsAlgClosed N] [CharZero N] : ∃ e : ∀ j, Multiplicative (ZMod (p ^ j)) →* Nˣ, ∀ j, clE (e j) ∧
    ∀ a, e j ((ZMod.castHom (pow_dvd_pow p j.le_succ) (ZMod (p ^ j))).toAddMonoidHom.toMultiplicative a) = e (j + 1) a ^ p := by
  have : ∀ m (x : N), ∃ y, IsPrimitiveRoot x (p ^ m) → IsPrimitiveRoot y (p ^ (m + 1)) ∧ y ^ p = x := fun m x => by
    obtain ⟨w, o⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot N (p ^ (m + 1))
    refine (em (IsPrimitiveRoot x (p ^ m))).elim (fun a => ?_) fun a => ⟨0, (a · |>.elim)⟩
    obtain rfl | m0 := eq_or_ne m 0
    · exact ⟨w, fun _ => ⟨o, by simpa [show x = 1 by simpa using a.1] using o.1⟩⟩
    obtain ⟨i, -, c, e⟩ := (o.pow (NeZero.pos _) (pow_succ' p m)).isPrimitiveRoot_iff.1 a
    exact ⟨w ^ i, fun _ => ⟨o.pow_of_coprime i (((Nat.coprime_pow_right_iff m0.bot_lt ..).1 c).pow_right _), by rw [← e, pow_right_comm]⟩⟩
  choose f g using this
  obtain ⟨ζ, h, k⟩ : ∃ ζ : ℕ → N, (∀ m, IsPrimitiveRoot (ζ m) (p ^ m)) ∧ ∀ m, ζ (m + 1) ^ p = ζ m :=
    have : ∀ m, IsPrimitiveRoot (Nat.rec 1 f m : N) (p ^ m) := Nat.rec (by simp) fun m o => (g m _ o).1
    ⟨Nat.rec 1 f, this, fun m => (g m _ (this m)).2⟩
  refine ⟨fun j => (AddChar.zmodChar _ (h j).1).toMonoidHom.toHomUnits, fun j => ⟨⟨fun a b e => ZMod.val_injective _ ((h j).pow_inj (ZMod.val_lt _) (ZMod.val_lt _) (congrArg Units.val e)), fun z o => ?_⟩,
    fun a => Units.ext ?_⟩⟩
  · obtain ⟨i, -, rfl⟩ := (h j).eq_pow_of_pow_eq_one o
    exact ⟨ofAdd i, AddChar.zmodChar_apply' (h j).1 i⟩
  · change ζ j ^ (ZMod.cast a.toAdd : ZMod (p ^ j)).val = (ζ (j + 1) ^ a.toAdd.val) ^ p
    rw [pow_right_comm, k, ZMod.cast_eq_val, ZMod.val_natCast, ← pow_eq_pow_mod _ (h j).1]
section
variable {G G' A : Type} [Group G] [Group G'] [CommGroup A] {H : Subgroup G} [H.FiniteIndex] (φ : H →* A)
theorem cl_t0 (t : G ⧸ H → G) (ht : ∀ q, (t q : G ⧸ H) = q) (g : G) [Fintype (G ⧸ H)] :
    φ.transfer g = ∏ q, φ ⟨(t q)⁻¹ * (g * t (g⁻¹ • q)), QuotientGroup.eq.1 (by rw [← smul_eq_mul, ← Quotient.smul_mk, ht, ht, smul_inv_smul])⟩ := by
  rw [φ.transfer_def ⟨_, Subgroup.isComplement_range_left ht⟩]
  refine Finset.prod_congr (by convert rfl) fun q _ => congrArg φ (Subtype.ext ?_)
  simp only [Subgroup.smul_apply_eq_smul_apply_inv_smul, Subgroup.IsComplement.leftQuotientEquiv_apply ht, smul_eq_mul]
theorem cl_t1 {H' : Subgroup G'} [H'.FiniteIndex] (φ' : H' →* A) (f : G →* G') (s : Function.Surjective f) (h : ∀ x, x ∈ H ↔ f x ∈ H') (k : ∀ x : H, φ x = φ' ⟨f x, (h x).1 x.2⟩) :
    φ.transfer = φ'.transfer.comp f := by
  ext g
  let ε : G ⧸ H ≃ G' ⧸ H' := .ofBijective (Quotient.map' f fun a b o => QuotientGroup.leftRel_apply.2 (by simpa using (h _).1 (QuotientGroup.leftRel_apply.1 o)))
    ⟨by rintro ⟨a⟩ ⟨b⟩ o; exact QuotientGroup.eq.2 ((h _).2 (by simpa using QuotientGroup.eq.1 o)), by rintro ⟨a⟩; obtain ⟨a, rfl⟩ := s a; exact ⟨(a : G ⧸ H), rfl⟩⟩
  have a : ∀ (x : G) q, ε (x • q) = f x • ε q := by rintro x ⟨q⟩; exact congrArg QuotientGroup.mk (map_mul f x q)
  have := Fintype.ofFinite (G ⧸ H)
  have := Fintype.ofFinite (G' ⧸ H')
  rw [cl_t0 φ _ Quotient.out_eq', MonoidHom.comp_apply, cl_t0 φ' (fun q => f (ε.symm q).out) fun q => (congrArg ε (ε.symm q).out_eq').trans (ε.apply_symm_apply q)]
  refine Fintype.prod_equiv ε _ _ fun q => (k _).trans (congrArg φ' (Subtype.ext ?_))
  simp only [← map_inv, ← a, ε.symm_apply_apply, map_mul]
theorem cl_t2 (U : Subgroup G) [n : U.Normal] (h : ∀ x : H, x.1 ∈ U → φ x = 1) : U ≤ φ.transfer.ker := fun g o => by
  have := Fintype.ofFinite (Quotient (orbitRel (Subgroup.zpowers g) (G ⧸ H)))
  rw [MonoidHom.mem_ker, MonoidHom.transfer_eq_prod_quotient_orbitRel_zpowers_quot]
  exact Finset.prod_eq_one fun q _ => h _ (n.conj_mem' _ (pow_mem o _) _)
end
section
variable {m n : ℕ} {F N : Type} [Field F] [Field N] [Algebra F N]
theorem exists_kummer_character₄ [Algebra.IsAlgebraic F N] {e : Multiplicative (ZMod n) →* Nˣ} (he : clE e) (u : ∀ z : N, z ^ n = 1 → z ∈ Set.range (algebraMap F N)) {y : N} (y0 : y ≠ 0) {ν} (h : y ^ n = algebraMap F N ν) :
    ∃ φ ∈ ContinuousCharactersModN n (N ≃ₐ[F] N), ∀ τ, φ τ = 1 ↔ τ y = y := by
  choose a ha using fun τ : N ≃ₐ[F] N => he.2 (τ y / y) (by rw [div_pow, ← map_pow, h, τ.commutes, ← h, div_self (pow_ne_zero _ y0)])
  let φ : (N ≃ₐ[F] N) →* Multiplicative (ZMod n) := .mk' a fun s t => he.1 (Units.ext (by
    obtain ⟨c, hc⟩ := u (e (a t)) (by rw [← Units.val_pow_eq_pow_val, ← map_pow, show a t ^ n = 1 from congrArg ofAdd (by simp : n • (a t).toAdd = 0), map_one, Units.val_one])
    rw [map_mul, Units.val_mul, ha, ha, AlgEquiv.mul_apply, (div_eq_iff y0).1 (ha t).symm, ← hc, map_mul, s.commutes]
    ring))
  have k : ∀ τ, φ τ = 1 ↔ τ y = y := fun τ => by
    rw [← map_eq_one_iff e he.1, ← Units.val_eq_one]
    exact (ha τ).congr_left.trans (div_eq_one_iff_eq y0)
  exact ⟨φ, Subgroup.isOpen_mono (fun τ o => (k τ).2 o) (stabilizer_isOpen_of_isIntegral (K := F) y), k⟩
variable [NumberField F]
theorem cl_unr (n0 : n ≠ 0) {ν : 𝓞 F} {w : Ideal (𝓞 N)} (mw : w.IsMaximal) (nw : (n : 𝓞 N) ∉ w) {v} (hv : v = w.comap (algebraMap (𝓞 F) (𝓞 N))) (mx : v.IsMaximal) {c B} (nb : ¬ B ≤ v)
    (f : Ideal.span {ν} = v ^ (n * c) * B) {τ : N ≃ₐ[F] N} (h : τ ∈ w.inertia _) {y : N} (hy : y ^ n = algebraMap F N ν) : τ y = y := by
  obtain rfl | y0 := eq_or_ne y 0
  · exact map_zero τ
  obtain ⟨β, b1, b2⟩ := Ideal.exists_mem_pow_notMem_pow_succ v (ringOfIntegers_ne_bot_of_isMaximal mx) mx.ne_top c
  obtain ⟨a, s⟩ := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 b1)
  obtain ⟨γ, g1, g2⟩ := SetLike.not_le_iff_exists.1 fun u : a ≤ v => b2 ((Ideal.span_singleton_le_iff_mem _).1 (s.le.trans (Ideal.mul_mono_right u)))
  obtain ⟨a', s'⟩ := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 g1)
  have K : Ideal.span {β ^ n} * (B * a' ^ n) = Ideal.span {ν * γ ^ n} := by
    rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_pow, ← Ideal.span_singleton_pow, s, s', f]; ring
  obtain ⟨ε, u⟩ := Ideal.span_singleton_le_span_singleton.1 (K.ge.trans Ideal.mul_le_left)
  have b0 : β ≠ 0 := fun o => b2 (o ▸ zero_mem _)
  rw [u, ← Ideal.span_singleton_mul_span_singleton] at K
  have K := mul_left_cancel₀ (by simpa using fun o => (b0 o).elim) K
  have b3 : algebraMap F N β ≠ 0 := by simpa using b0
  have r : (y * algebraMap F N γ / algebraMap F N β) ^ n = (algebraMap (𝓞 F) (𝓞 N) ε : N) := by
    rw [div_pow, div_eq_iff (pow_ne_zero _ b3), mul_pow, hy]
    have := congrArg ((algebraMap F N).comp (algebraMap (𝓞 F) F)) (u.trans (mul_comm _ _))
    rwa [map_mul, map_mul, map_pow, map_pow] at this
  have z : (τ y / y) ^ n = 1 := by rw [div_pow, ← map_pow, hy, τ.commutes, ← hy, div_self (pow_ne_zero _ y0)]
  let ρ : 𝓞 N := ⟨y * algebraMap F N γ / algebraMap F N β, .of_pow n0.bot_lt (by rw [r]; exact RingOfIntegers.isIntegral_coe _)⟩
  let ζ : 𝓞 N := ⟨τ y / y, .of_pow n0.bot_lt (by rw [z]; exact isIntegral_one)⟩
  have gr : τ • ρ = ζ * ρ := RingOfIntegers.ext (by
    change τ (_ * _ / _) = τ y / y * (_ * _ / _)
    rw [map_div₀, map_mul, τ.commutes, τ.commutes]
    field_simp)
  refine (div_eq_one_iff_eq y0).1 (congrArg (fun x : 𝓞 N => (x : N)) (rootOfUnity_eq_of_sub_mem_prime mw.isPrime n0 nw (z := ζ) (RingOfIntegers.ext z) (one_pow n) ((mw.isPrime.mem_or_mem (by
    rw [sub_mul, one_mul, ← gr]; exact h ρ)).resolve_right fun o => ?_)))
  have : ε ∈ v := by rw [hv, Ideal.mem_comap, ← show ρ ^ n = _ from RingOfIntegers.ext r]; exact w.pow_mem_of_mem o _ n0.bot_lt
  exact (mx.isPrime.mul_le.1 (K.le.trans ((Ideal.span_singleton_le_iff_mem _).2 this))).elim nb fun o => g2 ((Ideal.span_singleton_le_iff_mem _).1 (s'.le.trans (Ideal.mul_le_right.trans (mx.isPrime.le_of_pow_le o))))
omit [NumberField F] in
theorem cl_ne [CharZero F] (m0 : m ≠ 0) {ν : 𝓞 F} {I} (h : IsPrimeToPart m ν I) : ν ≠ 0 := by
  obtain ⟨c, J, k, e, j⟩ := h
  rintro rfl
  exact mul_ne_zero c.1 (fun z : J = ⊥ => pow_ne_zero k (Nat.cast_ne_zero.2 m0) (z.le j)) (e.symm.trans (by simp))
theorem cl_pt {ν : 𝓞 F} (h : ν ≠ 0) : ∃ I, IsPrimeToPart m ν I := by
  have s0 : Ideal.span {ν} ≠ ⊥ := by simpa using h
  simp only [IsPrimeToPart]
  generalize Ideal.span {ν} = A at s0
  induction A using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (s0 rfl).elim
  | h₂ A u => exact ⟨⊤, idealCoprime_top m, ⊤, 0, by simp [Ideal.isUnit_iff.1 u], trivial⟩
  | h₃ A q a0 p ih =>
    obtain ⟨I, c, J, k, rfl, j⟩ := ih a0
    by_cases s : (m : 𝓞 F) ∈ q
    · exact ⟨I, c, q * J, k + 1, mul_left_comm _ _ _, pow_succ' (m : 𝓞 F) k ▸ Ideal.mul_mem_mul s j⟩
    · exact ⟨q * I, idealCoprime_mul_iff.2 ⟨(idealCoprime_iff_notMem_of_isMaximal ((Ideal.isPrime_of_prime p).isMaximal p.ne_zero)).2 s, c⟩, J, k, (mul_assoc _ _ _).symm, j⟩
end
end ProPGrothendieck.RestrictedRamification
