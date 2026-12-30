import Gln.AnabelianGeometry.ProPGrothendieckConjecture.NumberFieldCase.Counting.Part04
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.NumberFieldCase₂.H
open NumberField ProPGrothendieck.MeasureValuedCocycles
open scoped Pointwise
variable {l : ℕ} [Fact l.Prime] {K : Type} [Field K] [NumberField K]
variable {Ω : Type} [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] {d : Ideal (𝓞 K) → Multiplicative (ZMod l)}
theorem multiplicative_zmod_pow_eq_one (a : Multiplicative (ZMod l)) : a ^ l = 1 := by simpa using pow_card_eq_one' (x := a)
theorem om_eq_one_of_span_eq_mul_pow (c0 : C0 l d) {I b : Ideal (𝓞 K)} {ν : 𝓞 K} (c : IsNonzeroCoprimeIdeal l I) (h : b ≠ ⊥) (e : Ideal.span {ν} = I * b ^ l) : om d I = 1 := by
  obtain ⟨a, β, a1, a2⟩ := exists_coprime_mul_eq_span_singleton (l := l) b h
  obtain ⟨a', γ, b1, b2⟩ := exists_coprime_mul_eq_span_singleton (l := l) a a1.1
  have f : Ideal.span {β ^ l} * (I * a' ^ l) = Ideal.span {ν * γ ^ l} := by
    rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_pow, ← Ideal.span_singleton_pow, ← a2, ← b2, e]; ring
  obtain ⟨x, g⟩ := Ideal.span_singleton_le_span_singleton.1 (f.ge.trans Ideal.mul_le_left)
  rw [g, ← Ideal.span_singleton_mul_span_singleton] at f
  have f := mul_left_cancel₀ (by rw [← Ideal.span_singleton_pow, ← a2]; exact pow_ne_zero _ (mul_ne_zero a1.1 h)) f
  have := c0 x (f ▸ idealCoprime_mul_iff.2 ⟨c, idealCoprime_pow b1 l⟩)
  rwa [← f, idealExtension_mul₂ d c.1 (idealCoprime_pow b1 l).1, idealExtension_pow, multiplicative_zmod_pow_eq_one, mul_one] at this
theorem relNorm_induction_on_maximal (E : IntermediateField K Ω) [NumberField E] (T : Ideal (𝓞 K) → Prop) (t1 : T ⊤) (tm : ∀ I J, T I → T J → T (I * J)) (I : Ideal (𝓞 E)) (h : I ≠ ⊥)
    (o : ∀ w : Ideal (𝓞 Ω), w.IsMaximal → I ≤ w.comap (algebraMap _ _) → T (Ideal.relNorm (𝓞 K) (w.comap (algebraMap (𝓞 E) _)))) : T (Ideal.relNorm (𝓞 K) I) := by
  have : IsAlgClosure E Ω := ⟨IsAlgClosure.isAlgClosed K, inferInstance⟩
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (h rfl).elim
  | h₂ I u => rw [Ideal.isUnit_iff.1 u, Ideal.relNorm_top]; exact t1
  | h₃ I q a b i =>
    have := (Ideal.isPrime_of_prime b).isMaximal b.ne_zero
    obtain ⟨w, m, rfl⟩ := gal_over E Ω q
    rw [map_mul]
    exact tm _ _ (o w m Ideal.mul_le_left) (i a fun w m e => o w m (Ideal.mul_le_right.trans e))
theorem exists_character_trivial_on_inertia_above [IsTotallyComplex K] (ky : RayCharacterExistence) (c0 : C0 l d) {ζ : Ω} (z : IsPrimitiveRoot ζ l) (U : Subgroup (Ω ≃ₐ[K] Ω)) (o : IsOpen (U : Set (Ω ≃ₐ[K] Ω))) (u : ∀ g ∈ U, g ζ = ζ) :
    ∃ ψ : U →* Multiplicative (ZMod l), IsOpen (ψ.ker.map U.subtype : Set (Ω ≃ₐ[K] Ω)) ∧ (∀ (g : U) q k, q.IsMaximal → (l : 𝓞 Ω) ∉ q → actsAsFrobeniusPow g.1 q k → ψ g = d (q.comap (algebraMap _ _)) ^ k) ∧
      ((∀ g ∈ U, ∀ w k, w.IsMaximal → (l : 𝓞 Ω) ∈ w → actsAsFrobeniusPow g w k → l ∣ k) → ∀ (g : U) (w : Ideal (𝓞 Ω)), w.IsMaximal → (l : 𝓞 Ω) ∈ w → g.1 ∈ w.inertia _ → ψ g = 1) := by
  obtain ⟨E, _, rfl⟩ := exists_finiteDimensional_fixingSubgroup_eq U o
  have : NumberField E := NumberField.of_module_finite K E
  have : IsAlgClosure E Ω := ⟨IsAlgClosure.isAlgClosed K, inferInstance⟩
  have : IsTotallyComplex E := isTotallyComplex_of_algebra K E
  have m : ζ ∈ E := (InfiniteGalois.fixedField_fixingSubgroup E).le fun g => u g g.2
  have mx := fun (w : Ideal (𝓞 Ω)) (_ : w.IsMaximal) => CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := 𝓞 K) w
  have n0 : ∀ {I : Ideal (𝓞 E)}, I ≠ ⊥ → Ideal.relNorm (𝓞 K) I ≠ ⊥ := fun a => mt Ideal.relNorm_eq_bot_iff.1 a
  have eo : ∀ {I : Ideal (𝓞 E)}, I ≠ ⊥ → om (fun q => om d (Ideal.relNorm (𝓞 K) q)) I = om d (Ideal.relNorm (𝓞 K) I) :=
    idealExtension_eq_of_map_mul _ (by rw [Ideal.relNorm_top, idealExtension_top₂]) fun I J a b => by rw [map_mul, idealExtension_mul₂ d (n0 a) (n0 b)]
  have cp : ∀ I : Ideal (𝓞 E), IsNonzeroCoprimeIdeal l I → IsNonzeroCoprimeIdeal l (Ideal.relNorm (𝓞 K) I) := fun I c => relNorm_induction_on_maximal E _ (idealCoprime_top l) (fun _ _ a b => idealCoprime_mul_iff.2 ⟨a, b⟩) I c.1 fun w a b => by
    obtain ⟨f, e, -⟩ := exists_residueDegree_actsAsFrobeniusPow E w a
    have := (idealCoprime_iff.1 c).2 _ (CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal w) b
    rw [Ideal.mem_comap, map_natCast] at this
    exact e ▸ idealCoprime_pow ((idealCoprime_iff_notMem_of_isMaximal (mx w a)).2 (by rwa [Ideal.mem_comap, map_natCast])) f
  obtain ⟨ψ, ⟨a, -⟩, b, c⟩ := ky l E ⟨⟨ζ, m⟩, z.of_map_of_injective (f := algebraMap E Ω) (algebraMap E Ω).injective⟩ Ω (fun q => om d (Ideal.relNorm (𝓞 K) q)) fun ν c => by
    have := cp _ c
    rw [eo c.1]; rw [Ideal.relNorm_singleton] at this ⊢; exact c0 _ this
  refine ⟨ψ.comp E.fixingSubgroupEquiv.toMonoidHom, ?_, fun g q k x y t => ?_, fun h g w x y t => (c fun ν I J n e i j => ?_).2 w x y (w.inertia_le_stabilizer (show _ ∈ w.inertia (Ω ≃ₐ[E] Ω) from t))⟩
  · obtain ⟨F, _, f⟩ := (krullTopology_mem_nhds_one_iff E Ω _).1 (a.mem_nhds ψ.ker.one_mem)
    have : FiniteDimensional K (F.restrictScalars K) := Module.Finite.trans (R := K) E F
    exact Subgroup.isOpen_mono (H₁ := (F.restrictScalars K).fixingSubgroup) (fun g o => ⟨⟨g, fun x => o ⟨x.1, F.algebraMap_mem x⟩⟩, f fun x => o x, rfl⟩) (F.restrictScalars K).fixingSubgroup_isOpen
  · obtain ⟨f, e, e1, e2⟩ := exists_residueDegree_actsAsFrobeniusPow E q x
    obtain ⟨i, rfl⟩ := e2 g g.2 k t
    obtain ⟨g₀, r⟩ := exists_frobenius_of_isMaximal (K := E) q x
    have s := actsAsFrobeniusPow_mul_inv t (actsAsFrobeniusPow_pow ((e1 g₀).1 r) i)
    rw [← map_pow] at s
    have := ((holdsFE E Ω).2 _ l ψ).1 ⟨_, b⟩ q x y (show E.fixingSubgroupEquiv g * (g₀ ^ i)⁻¹ ∈ _ from fun y => by have := s y; rw [pow_zero, pow_one] at this; exact this)
    rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one, map_pow, ← b g₀ q x y r] at this
    simp only [e, idealExtension_pow, om_of_isMaximal d (mx q x), ← pow_mul] at this
    exact this
  · obtain ⟨β, b0, f⟩ := relNorm_induction_on_maximal E (fun I => ∃ b ≠ ⊥, I = b ^ l) ⟨⊤, top_ne_bot, (Ideal.top_pow _ _).symm⟩ (by rintro _ _ ⟨a, x, rfl⟩ ⟨b, y, rfl⟩; exact ⟨a * b, mul_ne_zero x y, (mul_pow _ _ _).symm⟩) J
      (fun z => pow_ne_zero n (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero) (z.le j)) fun w a b => by
        obtain ⟨f, e, e1, -⟩ := exists_residueDegree_actsAsFrobeniusPow E w a
        obtain ⟨g₀, r⟩ := exists_frobenius_of_isMaximal (K := E) w a
        obtain ⟨i, rfl⟩ := h _ (range_galoisRestrictScalars E ▸ ⟨g₀, rfl⟩) w f a (a.isPrime.mem_of_pow_mem n (by simpa using b j)) ((e1 g₀).1 r)
        exact ⟨_, pow_ne_zero i (ringOfIntegers_ne_bot_of_isMaximal (mx w a)), by rw [e, mul_comm, pow_mul]⟩
    rw [eo i.1]
    exact om_eq_one_of_span_eq_mul_pow c0 (cp I i) b0 ((Ideal.relNorm_singleton _ ν).symm.trans (by rw [e, map_mul, f]))
theorem transfer_pow_index_of_conj_invariant {G A : Type} [Group G] [CommGroup A] (U : Subgroup G) [n : U.Normal] [U.FiniteIndex] (ψ : U →* A) (h : ∀ t (x y : U), y.1 = t⁻¹ * x.1 * t → ψ y = ψ x) (g : G) :
    ψ.transfer g ^ U.index = ψ ⟨_, U.pow_index_mem g⟩ ^ U.index := by
  classical
  have := U.fintypeQuotientOfFiniteIndex
  have : Fintype (Quotient (MulAction.orbitRel (Subgroup.zpowers g) (G ⧸ U))) := Fintype.ofFinite _
  rw [MonoidHom.transfer_eq_prod_quotient_orbitRel_zpowers_quot, ← Finset.prod_pow]
  refine (Finset.prod_congr rfl fun q _ => ?_).trans ((Finset.prod_pow_eq_pow_sum _ _ _).trans (congrArg _ (U.index_eq_sum_minimalPeriod g).symm))
  rw [← map_pow, ← map_pow]
  refine h q.out.out _ _ ?_
  have := conj_pow (i := U.index) (a := q.out.out⁻¹) (b := g ^ Function.minimalPeriod (g • ·) q.out)
  rw [inv_inv, ← pow_mul, mul_comm _ U.index, pow_mul] at this
  exact this
theorem exists_open_subgroup_inertia_le_and_dvd : ∃ U : Subgroup (Ω ≃ₐ[K] Ω), IsOpen (U : Set (Ω ≃ₐ[K] Ω)) ∧ ∀ w : Ideal (𝓞 Ω), w.IsMaximal → (l : 𝓞 Ω) ∈ w → w.inertia _ ≤ U ∧ ∀ g ∈ U, ∀ k, actsAsFrobeniusPow g w k → l ∣ k := by
  have := IsAlgClosure.isAlgClosed K (K := Ω)
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have lp : l.Prime := Fact.out
  have p1 : ∀ f, 1 < l ^ (f + 1) := fun f => Nat.one_lt_pow f.succ_ne_zero lp.one_lt
  have p0 : ∀ f, (l ^ (f + 1)) ^ l - 1 ≠ 0 := fun f => Nat.sub_ne_zero_of_lt (Nat.one_lt_pow lp.ne_zero (p1 f))
  have : ∀ f, ∃ y : 𝓞 Ω, IsPrimitiveRoot y ((l ^ (f + 1)) ^ l - 1) := fun f => by
    have : NeZero ((l ^ (f + 1)) ^ l - 1) := ⟨p0 f⟩
    obtain ⟨z, h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω ((l ^ (f + 1)) ^ l - 1)
    obtain ⟨y, rfl, -⟩ := exists_ringOfIntegers_coe_eq_rootOfUnity (p0 f) h.pow_eq_one
    exact ⟨y, h.of_map_of_injective (f := algebraMap (𝓞 Ω) Ω) Subtype.val_injective⟩
  choose y hy using this
  refine ⟨⨅ f : Fin (Module.finrank ℤ (𝓞 K)), MulAction.stabilizer _ (y f : Ω), by rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite fun f => stabilizer_isOpen_of_isIntegral (K := K) _, fun w m o => ?_⟩
  have nm : ∀ f, (((l ^ (f + 1)) ^ l - 1 : ℕ) : 𝓞 Ω) ∉ w := fun f x => m.ne_top ((Ideal.eq_top_iff_one _).2 (by
    rw [Nat.cast_pred (by positivity [lp.pos]), Nat.cast_pow, Nat.cast_pow] at x
    simpa using w.sub_mem (w.pow_mem_of_mem (w.pow_mem_of_mem o _ f.succ_pos) _ lp.pos) x))
  refine ⟨fun g a => Subgroup.mem_iInf.2 fun f => congrArg Subtype.val (rootOfUnity_eq_of_sub_mem_prime m.isPrime (p0 f) (nm f) (by rw [← smul_pow', (hy f).pow_eq_one, smul_one]) (hy f).pow_eq_one (a (y f))), fun g a k t => ?_⟩
  have mx := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := 𝓞 K) w
  obtain ⟨f, f1, e⟩ := (Nat.dvd_prime_pow lp).1 (show Ideal.absNorm (w.comap (algebraMap (𝓞 K) (𝓞 Ω))) ∣ l ^ Module.finrank ℤ (𝓞 K) by
    rw [← Ideal.absNorm_span_natCast]; exact Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 (by rwa [Ideal.mem_comap, map_natCast])))
  obtain _ | f := f
  · exact (mx.ne_top (Ideal.absNorm_eq_one_iff.1 e)).elim
  have s := t (y f)
  rw [e, show g • y f = y f from Subtype.ext (Subgroup.mem_iInf.1 a ⟨f, f1⟩)] at s
  have s := rootOfUnity_eq_of_sub_mem_prime m.isPrime (p0 f) (nm f) (hy f).pow_eq_one (by rw [← pow_mul, mul_comm, pow_mul, (hy f).pow_eq_one, one_pow]) s
  have k1 := Nat.one_le_pow k _ (zero_lt_one.trans (p1 f))
  have h2 := Nat.pow_sub_one_gcd_pow_sub_one (l ^ (f + 1)) l k
  rw [Nat.gcd_eq_left ((hy f).dvd_of_pow_eq_one _ (mul_right_cancel₀ ((hy f).ne_zero (p0 f)) (by rw [← pow_succ, Nat.sub_add_cancel k1, one_mul, ← s])))] at h2
  have := Nat.one_le_pow (l.gcd k) _ (zero_lt_one.trans (p1 f))
  have := p0 f
  exact Nat.pow_right_injective (p1 f) (show (l ^ (f + 1)) ^ l.gcd k = (l ^ (f + 1)) ^ l by omega) ▸ Nat.gcd_dvd_right l k
theorem totallyComplexCharacterExistence_of_rayCharacters (ky : RayCharacterExistence) : TotallyComplexCharacterExistence := by
  intro l _ K Ω _ _ _ _ _ _ d c0
  have := IsAlgClosure.isAlgClosed K (K := Ω)
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have lp : l.Prime := Fact.out
  obtain ⟨ζ, z⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω l
  obtain ⟨U, hU⟩ : ∃ U, U = (z.autToPow K).ker := ⟨_, rfl⟩
  have : U.Normal := hU ▸ inferInstance
  have : U.FiniteIndex := hU ▸ inferInstance
  have u : ∀ g, g ∈ U ↔ g ζ = ζ := fun g => by
    rw [hU, MonoidHom.mem_ker, ← z.autToPow_spec K g]
    exact ⟨fun e => by rw [e, Units.val_one, ZMod.val_one, pow_one], fun e => Units.ext (ZMod.val_injective _ (z.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) (by rw [e, Units.val_one, ZMod.val_one, pow_one])))⟩
  have o : IsOpen (U : Set (Ω ≃ₐ[K] Ω)) := Subgroup.isOpen_mono (fun g => (u g).2) (stabilizer_isOpen_of_isIntegral (K := K) ζ)
  have co : U.index.Coprime l := Nat.Coprime.coprime_dvd_left (show U.index ∣ l - 1 by
    rw [hU, Subgroup.index_ker, ← ZMod.card_units l, ← Nat.card_eq_fintype_card]; exact Subgroup.card_subgroup_dvd_card _) ((Nat.coprime_self_sub_left lp.pos).2 (Nat.coprime_one_left l))
  obtain ⟨c, -, hc⟩ := Nat.exists_mul_mod_eq_one_of_coprime (co.mul_left co) lp.one_lt
  obtain ⟨ψ, a, b, -⟩ := exists_character_trivial_on_inertia_above ky c0 z U o fun g => (u g).1
  obtain ⟨V, v1, v2⟩ := exists_open_subgroup_inertia_le_and_dvd (l := l) (K := K) (Ω := Ω)
  obtain ⟨φ, a', b', c'⟩ := exists_character_trivial_on_inertia_above ky c0 z (U ⊓ V) (o.inter v1) fun g m => (u g).1 m.1
  have eq : ∀ (W : Subgroup (Ω ≃ₐ[K] Ω)) (f f' : W →* Multiplicative (ZMod l)) (N : Subgroup (Ω ≃ₐ[K] Ω)), IsOpen (N : Set (Ω ≃ₐ[K] Ω)) → N ≤ (f.eqLocus f').map W.subtype →
      (∀ (g : W) q k, q.IsMaximal → (l : 𝓞 Ω) ∉ q → actsAsFrobeniusPow g.1 q k → f g = f' g) → ∀ g, f g = f' g := fun W f f' N x y h g => by
    obtain ⟨g', s, e⟩ := le_of_actsAsFrobeniusPow_mem frobenius_generation_holds W _ (Subgroup.isOpen_mono (y.trans (Subgroup.map_subtype_le _)) x) (Subgroup.isOpen_mono y x) l lp.ne_zero (fun g m q k r s t => ⟨⟨g, m⟩, h _ q k r s t, rfl⟩) g.2
    exact Subtype.ext e ▸ s
  have e2 := eq _ (ψ.comp (Subgroup.inclusion inf_le_left)) φ (_ ⊓ _) (a.inter a') (by
      rintro _ ⟨⟨g, x, e⟩, g', y, rfl⟩
      exact ⟨g', ((congrArg ψ (Subtype.ext e.symm)).trans x).trans (Eq.symm y), rfl⟩) fun g q k r s t => (b _ q k r s t).trans (b' g q k r s t).symm
  have iv : ∀ t (x y : U), y.1 = t⁻¹ * x.1 * t → ψ y = ψ x := fun t x y e => by
    rw [show x = MulAut.conjNormal t y from Subtype.ext (by simp [e, mul_assoc])]
    refine eq U ψ (ψ.comp (MulAut.conjNormal t).toMonoidHom) (_ ⊓ (ψ.ker.map U.subtype).comap (MulAut.conj t).toMonoidHom) (a.inter (a.preimage ((continuous_const.mul continuous_id).mul continuous_const))) ?_ (fun g q k r s w => ?_) y
    · rintro _ ⟨⟨g, x, rfl⟩, g', y, e⟩
      exact ⟨g, Eq.trans x (Eq.trans (Eq.symm y) (congrArg ψ (Subtype.ext e))), rfl⟩
    · refine (b g q k r s w).trans ((comap_smul_ideal_ringOfIntegers t q ▸ b _ (t • q) k (Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv _ _ t)) (by rwa [Ideal.mem_pointwise_smul_iff_inv_smul_mem, show t⁻¹ • (l : 𝓞 Ω) = l from map_natCast (MulSemiringAction.toRingHom _ _ t⁻¹) l]) fun y => ?_).symm)
      rw [comap_smul_ideal_ringOfIntegers, Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_sub, smul_pow']
      show t⁻¹ • (t * g.1 * t⁻¹) • y - _ ∈ q
      rw [mul_smul, mul_smul, inv_smul_smul]
      exact w _
  have f : ∀ g, (ψ.transfer ^ (U.index * c)) g = ψ ⟨_, U.pow_index_mem g⟩ ^ (U.index * c) := fun g => by rw [MonoidHom.pow_apply, pow_mul, transfer_pow_index_of_conj_invariant U ψ iv, pow_mul]
  have fd : Fd l (ψ.transfer ^ (U.index * c)) d := fun g q r s t => by
    rw [f, b _ q _ r s (actsAsFrobeniusPow_pow (actsAsFrobeniusPow_one_iff.2 t) _), one_mul, ← pow_mul, ← mul_assoc, pow_eq_pow_mod _ (multiplicative_zmod_pow_eq_one _), hc, pow_one]
  refine ⟨_, ⟨Subgroup.isOpen_mono ?_ a, d, fd⟩, fd, fun w m => (em _).elim (fun s g t => ?_) (((holdsFE K Ω).2 _ l _).1 ⟨d, fd⟩ w m)⟩
  · rintro _ ⟨g, x, rfl⟩
    exact (f _).trans ((congrArg (· ^ _) (ψ.ker.pow_mem x U.index)).trans (one_pow _))
  · have t := pow_mem t U.index
    rw [MonoidHom.mem_ker, f, show ψ ⟨_, U.pow_index_mem _⟩ = 1 from (e2 ⟨_, U.pow_index_mem g, (v2 w m s).1 t⟩).trans (c' (fun g x w k m s => (v2 w m s).2 g x.2 k) _ w m s t), one_pow]
end ProPGrothendieck.NumberFieldCase₂.H
