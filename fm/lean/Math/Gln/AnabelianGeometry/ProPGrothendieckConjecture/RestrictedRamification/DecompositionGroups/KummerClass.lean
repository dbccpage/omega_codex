import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.DecompositionGroups.InertiaFixesRoot
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.RestrictedRamification.B
open NumberField MulAction Multiplicative ProPGrothendieck.MeasureValuedCocycles
open scoped Pointwise IntermediateField
variable {p : ℕ} [hp : Fact p.Prime]
variable (p) in
def invPrimePowClass (n : ℕ) : PadicQuotientModule p := Submodule.Quotient.mk ((p : ℚ_[p]) ^ n)⁻¹
theorem smul_invPrimePowClass_eq_zero_iff (n : ℕ) (l : ℤ_[p]) : l • invPrimePowClass p n = 0 ↔ (p : ℤ_[p]) ^ n ∣ l := by
  have p0 : (p : ℚ_[p]) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero)
  rw [invPrimePowClass, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_one]
  refine exists_congr fun y => ?_
  rw [Algebra.smul_def, eq_mul_inv_iff_mul_eq₀ p0, eq_comm, mul_comm, ← (FaithfulSMul.algebraMap_injective ℤ_[p] ℚ_[p]).eq_iff, map_mul, map_pow, map_natCast]
theorem zsmul_invPrimePowClass_eq_zero_iff (n : ℕ) (i : ℤ) : i • invPrimePowClass p n = 0 ↔ (p : ℤ) ^ n ∣ i := by rw [← Int.cast_smul_eq_zsmul ℤ_[p], smul_invPrimePowClass_eq_zero_iff, PadicInt.pow_p_dvd_int_iff]
theorem smul_eq_toZModPow_val_smul₂ {n : ℕ} {t : PadicQuotientModule p} (h : p ^ n • t = 0) (l : ℤ_[p]) : l • t = (PadicInt.toZModPow n l).val • t := by
  obtain ⟨s, e⟩ := Ideal.mem_span_singleton'.1 ((PadicInt.ker_toZModPow n).le (show PadicInt.toZModPow n (l - ((PadicInt.toZModPow n l).val : ℤ_[p])) = 0 by rw [map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]))
  rw [← Nat.cast_smul_eq_nsmul ℤ_[p], Nat.cast_pow] at h
  rw [← Nat.cast_smul_eq_nsmul ℤ_[p], ← sub_eq_zero, ← sub_smul, ← e, mul_smul, h, smul_zero]
theorem pow_smul_invPrimePowClass (n : ℕ) : p ^ n • invPrimePowClass p n = 0 := by rw [← natCast_zsmul, zsmul_invPrimePowClass_eq_zero_iff, Nat.cast_pow]
theorem exists_eq_nsmul_invPrimePowClass {n : ℕ} {t : PadicQuotientModule p} (h : p ^ n • t = 0) : ∃ i : ℕ, t = i • invPrimePowClass p n := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ t
  obtain ⟨y, e⟩ := Submodule.mem_one.1 ((Submodule.Quotient.mk_eq_zero _).1 ((map_nsmul (Submodule.mkQ _) _ x).trans h))
  refine ⟨_, Eq.trans (congrArg Submodule.Quotient.mk (?_ : _ = y • _)) (smul_eq_toZModPow_val_smul₂ (pow_smul_invPrimePowClass n) y)⟩
  rw [Algebra.smul_def, e, nsmul_eq_mul, Nat.cast_pow, mul_comm, inv_mul_cancel_left₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero))]
theorem torsion_padicQuotientModule_exists_pow_smul_eq_zero (t : PadicQuotientModule p) : ∃ n, p ^ n • t = 0 := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ t
  obtain ⟨n, o⟩ := (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := p))).mul_const x).norm.eventually_le_const (u := 1) (by simp)).exists
  exact ⟨n, (map_nsmul (Submodule.mkQ _) _ x).symm.trans ((Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_one.2 ⟨⟨_, o⟩, by simp; rfl⟩))⟩
theorem exists_injective_addHom_wp_additive_units (N : Type) [Field N] [IsAlgClosed N] {ζ : N} (z : IsPrimitiveRoot ζ p) : ∃ h : PadicQuotientModule p →+ Additive Nˣ, Function.Injective h := by
  let _ : DivisibleBy (Additive Nˣ) ℕ := divisibleByOfSMulRightSurj _ _ fun {k} e x => by
    obtain ⟨y, t⟩ := IsAlgClosed.exists_pow_nat_eq (x.toMul : N) (Nat.pos_of_ne_zero e)
    exact ⟨.ofMul (Units.mk0 y fun s => x.toMul.ne_zero (by rw [← t, s, zero_pow e])), Additive.toMul.injective (Units.ext (by simpa using t))⟩
  let _ : DivisibleBy (Additive Nˣ) ℤ := AddGroup.divisibleByIntOfDivisibleByNat _
  have zu := z.isUnit_unit hp.out.ne_zero
  generalize (z.isUnit hp.out.ne_zero).unit = c at zu
  let f := LinearMap.toSpanSingleton ℤ _ (invPrimePowClass p 1)
  obtain ⟨h, e⟩ := (Module.Baer.of_divisible (Additive Nˣ)).extension_property (f.ker.liftQ f le_rfl) (LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl))
    (f.ker.liftQ (LinearMap.toSpanSingleton ℤ _ (Additive.ofMul c)) fun k s => (zu.zpow_eq_one_iff_dvd k).2 (pow_one (p : ℤ) ▸ (zsmul_invPrimePowClass_eq_zero_iff 1 k).1 s))
  refine ⟨h, (injective_iff_map_eq_zero _).2 fun t o => ?_⟩
  obtain ⟨n, a⟩ := torsion_padicQuotientModule_exists_pow_smul_eq_zero t
  induction n with
  | zero => simpa using a
  | succ n i =>
    obtain ⟨j, b⟩ := exists_eq_nsmul_invPrimePowClass (n := 1) (t := p ^ n • t) (by rw [← mul_nsmul, ← pow_add, a])
    have : h ((j : ℤ) • invPrimePowClass p 1) = (j : ℤ) • Additive.ofMul c := LinearMap.congr_fun e (Submodule.Quotient.mk j)
    rw [natCast_zsmul, ← b, map_nsmul, show h t = 0 from o, nsmul_zero] at this
    exact i (b.trans ((natCast_zsmul _ _).symm.trans ((zsmul_invPrimePowClass_eq_zero_iff 1 j).2 ((pow_one (p : ℤ)).symm ▸ (zu.zpow_eq_one_iff_dvd j).1 this.symm))))
theorem root_fixed_of_characters_trivial {M N : Type} [Field M] [Field N] [Algebra M N] (mu : ∀ k (z : N), z ^ p ^ k = 1 → z ∈ Set.range (algebraMap M N)) {H : Type} [Group H] (i : H →* (N ≃ₐ[M] N)) {y : N} (y0 : y ≠ 0) {n : ℕ}
    (b : ∀ g, i g (y ^ p ^ n) = y ^ p ^ n) (h : ∀ ψ : H →* Multiplicative (ZMod p), (stabilizer _ y).comap i ≤ ψ.ker → ψ = 1) (g) : i g y = y := by
  have c : ∀ g, (i g y / y) ^ p ^ n = 1 := fun g => by rw [div_pow, ← map_pow, b, div_self (pow_ne_zero _ y0)]
  let φ : H →* N := ⟨⟨fun g => i g y / y, by simp [y0]⟩, fun g k => by
    obtain ⟨x, e⟩ := mu n _ (c k)
    change i (g * k) y / y = i g y / y * (i k y / y)
    rw [map_mul, AlgEquiv.mul_apply, ← e, ← (i g).commutes x, e, map_div₀, mul_comm, div_mul_div_cancel₀ ((map_ne_zero _).2 y0)]⟩
  exact (div_eq_one_iff_eq y0).1 (congrArg Units.val (DFunLike.congr_fun (hom_eq_one_of_pow_prime_pow_of_no_zmod_character φ.toHomUnits (fun ψ a => h ψ fun g e => a (Units.ext ((div_eq_one_iff_eq y0).2 e))) n fun g => Units.ext (c g)) g))
theorem isTorsionFree_field_extension (F N : Type) [Field F] [Field N] [Algebra F N] : Module.IsTorsionFree F N := inferInstance
theorem exists_ideal_pow_of_root_of_inertia_eq_bot {K M : Type} (N : Type) [Field K] [Field M] [Field N] [Algebra K M] [Algebra M N] [Algebra K N] [IsScalarTower K M N] [IsAlgClosure K N] [IsGalois K M] (F : IntermediateField K M) [NumberField F] {m e : ℕ}
    (un : ∀ q : Ideal (𝓞 M), q.IsMaximal → (m : 𝓞 M) ∉ q → q.inertia (M ≃ₐ[F] M) = ⊥) {ν : 𝓞 F} (n0 : ν ≠ 0) {b : M} (hb : b ^ e = algebraMap F M ν) : ∃ I, IsPrimeToPart m ν (I ^ e) :=
  have := isTorsionFree_field_extension F N
  have : IsAlgClosure F N := ⟨IsAlgClosure.isAlgClosed K, Algebra.IsAlgebraic.tower_top (K := K) F⟩
  exists_ideal_pow_of_root_unramified_outside N un n0 hb
theorem kummerRootsAndCocycles_of (hMB : ProPGrothendieck.RestrictedRamification.DecompositionGroupsMeetPrimeToP ∧ ProPGrothendieck.RestrictedRamification.CompletionsNoCyclicDegreeP ∧ ProPGrothendieck.RestrictedRamification.ClosedFieldProperties ∧ ProPGrothendieck.RestrictedRamification.LocalPowersAndCharacters ∧ ProPGrothendieck.RestrictedRamification.ReciprocityAllExponents ∧ ProPGrothendieck.RestrictedRamification.CharacterExistenceAllPowers ∧ ProPGrothendieck.RestrictedRamification.LocalCompatibilityAllPowers ∧ ProPGrothendieck.RestrictedRamification.TransferIsIdealExtension ∧ ProPGrothendieck.RestrictedRamification.ChoiceOfBaseField) : KummerRootsAndCocycles := by
  intro p m hp K M N _ _ _ _ _ _ _ _ _ _ p2 pm m0 cs
  obtain ⟨-, mu, cf, -⟩ := hMB.2.2.1 p m K M N p2 pm m0 cs
  have hb := hMB.2.1 p m K M N p2 pm m0 cs
  obtain ⟨⟨ζ, z⟩, -, h3⟩ := cs
  have := IsAlgClosure.isAlgClosed K (K := N)
  have : CharZero N := charZero_of_injective_algebraMap (algebraMap K N).injective
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap K M).injective
  have : IsGalois M N := IsGalois.tower_top_of_isGalois K M N
  have := smulCommClass_galois_ringOfIntegers M N
  have e0 : ∀ n, p ^ n ≠ 0 := fun n => pow_ne_zero n hp.out.ne_zero
  have : ∀ i, HasEnoughRootsOfUnity M (p ^ i) := fun i => by
    obtain ⟨y, a⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot N (p ^ i)
    obtain ⟨y, rfl⟩ := mu i y a.pow_eq_one
    exact ⟨⟨y, a.of_map_of_injective (algebraMap M N).injective⟩, rootsOfUnity.isCyclic _ _⟩
  have ij := FaithfulSMul.algebraMap_injective (𝓞 M) (𝓞 N)
  refine ⟨cyclotomicCharacter.continuous p K M, ker_cyclotomicCharacter_comp_eq_kc p K M, fun F _ ν I n ⟨c, J, k, e, j⟩ => ?_, fun w b n a pw o => ?_, ?_⟩
  · have : IsIntegrallyClosedIn (𝓞 N) N := .of_isIntegralClosure ℤ
    have := IsIntegrallyClosed.of_isIntegrallyClosedIn (𝓞 N) N
    let f := (algebraMap (𝓞 M) (𝓞 N)).comp (algebraMap (𝓞 F) (𝓞 M))
    have fx (g : N ≃ₐ[M] N) (x) : g • f x = f x := smul_algebraMap g (algebraMap (𝓞 F) (𝓞 M) x)
    obtain ⟨b, hb⟩ : ∃ b : 𝓞 N, b ^ p ^ n = f ν := by
      obtain ⟨r, h⟩ := IsAlgClosed.exists_pow_nat_eq ((f ν : 𝓞 N) : N) (Nat.pos_of_ne_zero (e0 n))
      exact ⟨⟨r, .of_pow (Nat.pos_of_ne_zero (e0 n)) (h ▸ RingOfIntegers.isIntegral_coe _)⟩, RingOfIntegers.ext ((map_pow (algebraMap (𝓞 N) N) _ _).trans h)⟩
    obtain ⟨b, rfl⟩ := (isInvariant_galois_ringOfIntegers M N).1 b fun g => by
      rcases eq_or_ne b 0 with rfl | b0
      · exact smul_zero g
      refine RingOfIntegers.ext (root_fixed_of_characters_trivial mu (.id _) (RingOfIntegers.coe_ne_zero_iff.2 b0) (n := n) (fun g => congrArg (algebraMap (𝓞 N) N) (hb ▸ fx g ν : g • b ^ p ^ n = b ^ p ^ n))
        (fun ψ s => h3 ψ (Subgroup.isOpen_mono s (stabilizer_isOpen_of_isIntegral (b : N))) fun q u v g t => s (congrArg (algebraMap (𝓞 N) N) (inertia_smul_root_eq_self u.isPrime (e0 n)
          (fun r => v (q.mem_of_dvd (Nat.cast_dvd_cast pm) (u.isPrime.mem_of_pow_mem n (by simpa using r)))) t b0 (c := f (m ^ k)) (fun r => v (u.isPrime.mem_of_pow_mem k (by simpa using r))) (hb ▸ fx g ν) (S := f '' I) ?_ ?_))) g)
      · rw [hb, show Ideal.span (f '' I) = I.map f from rfl, ← Ideal.map_pow]
        exact Ideal.mem_map_of_mem f (Ideal.mul_le_left (e.le (Ideal.mem_span_singleton_self ν)))
      · rintro _ ⟨x, o, rfl⟩
        rw [← map_mul, ← map_pow, hb, mul_comm, mul_pow]
        exact ⟨fx g _, map_dvd f (Ideal.mem_span_singleton.1 (e.ge (Ideal.mul_mem_mul (Ideal.pow_mem_pow o _) (J.pow_mem_of_mem j _ (Nat.pos_of_ne_zero (e0 n))))))⟩
    exact ⟨b, ij ((map_pow _ _ _).trans hb)⟩
  · have b0 : b ≠ 0 := ne_zero_pow (e0 n) o.1
    exact ⟨b0, fun g s => RingOfIntegers.ext (root_fixed_of_characters_trivial mu (stabilizer (N ≃ₐ[M] N) w).subtype (RingOfIntegers.coe_ne_zero_iff.2 b0) (n := n) (fun g => congrArg (algebraMap (𝓞 N) N) (o.2 g.1 g.2))
      (fun ψ s => (hb w a pw).le (Subgroup.isOpen_mono s ((stabilizer_isOpen_of_isIntegral (b : N)).preimage continuous_subtype_val))) ⟨g, s⟩)⟩
  obtain ⟨h, hi⟩ := exists_injective_addHom_wp_additive_units N (z.map_of_injective (algebraMap M N).injective)
  let j := (algebraMap M N).comp (algebraMap (𝓞 M) M)
  have ji : Function.Injective j := (algebraMap M N).injective.comp RingOfIntegers.coe_injective
  have : ∀ t : Multiplicative (PadicQuotientModule p), ∃ y, j y = (h t.toAdd).toMul := fun t => by
    obtain ⟨n, a⟩ := torsion_padicQuotientModule_exists_pow_smul_eq_zero t.toAdd
    have b : ((h t.toAdd).toMul : N) ^ p ^ n = 1 := by rw [← Units.val_pow_eq_pow_val, ← toMul_nsmul, ← map_nsmul, a, map_zero]; rfl
    obtain ⟨x, c⟩ := mu n _ b
    obtain ⟨y, rfl, -⟩ := exists_ringOfIntegers_coe_eq_rootOfUnity (z := x) (e0 n) ((algebraMap M N).injective (by rw [map_pow, c, b, map_one]))
    exact ⟨y, c⟩
  choose y hy using this
  obtain ⟨ι, ii⟩ : ∃ ι : Multiplicative (PadicQuotientModule p) →* 𝓞 M, Function.Injective ι := ⟨⟨⟨y, ji (by simp [hy])⟩, fun s t => ji (by simp [hy])⟩, fun s t e => hi (Units.ext ((hy s).symm.trans ((congrArg j e).trans (hy t))))⟩
  have pw : ∀ t (n : ℕ), ι (ofAdd t) ^ n = ι (ofAdd (n • t)) := fun t n => (map_pow ι _ n).symm
  have ga : ∀ (g : M ≃ₐ[K] M) t, g • ι (ofAdd t) = ι (ofAdd ((cy p K M g : ℤ_[p]) • t)) := fun g t => by
    obtain ⟨n, a⟩ := torsion_padicQuotientModule_exists_pow_smul_eq_zero t
    rw [smul_eq_toZModPow_val_smul₂ a, ← pw]
    exact RingOfIntegers.ext ((cyclotomicCharacter.spec p (n := n) (MulSemiringAction.toRingAut (M ≃ₐ[K] M) M g) (algebraMap (𝓞 M) M _) (by rw [← map_pow, pw, a]; simp)).trans (map_pow _ _ _).symm)
  refine ⟨ι, ii, fun x n a => ?_, ga, fun Z _ c ⟨c1, c2⟩ n cn => ?_⟩
  · obtain ⟨i, -, e⟩ := (IsPrimitiveRoot.mk (ζ := ι (ofAdd (invPrimePowClass p n))) (by rw [pw, pow_smul_invPrimePowClass]; simp) fun l o => by
      exact_mod_cast (zsmul_invPrimePowClass_eq_zero_iff n l).1 ((natCast_zsmul _ _).trans (ii ((pw _ l).symm.trans (o.trans ι.map_one.symm))))).eq_pow_of_pow_eq_one a
    exact ⟨_, (pw _ i).symm.trans e⟩
  obtain ⟨b, b0, hb⟩ := locallyConstant_cocycle_is_coboundary_on_subgroup Z _ (c1.comp fun t => ((algebraMap (𝓞 M) M).toMonoidHom.comp ι).toHomUnits (ofAdd t)) fun u v =>
    congrArg (algebraMap (𝓞 M) M) (show ι (ofAdd (c (u * v))) = ι (ofAdd (c u)) * u.1 • ι (ofAdd (c v)) by rw [c2, ofAdd_add, map_mul, ga])
  have : Algebra.IsAlgebraic ℚ M := Algebra.IsAlgebraic.trans ℚ K M
  obtain ⟨r, r0, hr⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ M).2 (Algebra.IsAlgebraic.isAlgebraic b)).exists_integral_multiple
  obtain ⟨b, b0, hb⟩ : ∃ b : 𝓞 M, b ≠ 0 ∧ ∀ u : Z, u.1 • b = ι (ofAdd (c u)) * b := ⟨⟨_, hr⟩, fun e => smul_ne_zero r0 b0 (congrArg (algebraMap (𝓞 M) M) e), fun u =>
    RingOfIntegers.ext ((map_zsmul u.1 r b).trans ((congrArg (r • ·) (hb u)).trans (mul_smul_comm _ _ _).symm))⟩
  let F := K⟮((b ^ p ^ n : 𝓞 M) : M)⟯
  have : FiniteDimensional K F := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  have : NumberField F := .of_module_finite K F
  let ν : 𝓞 F := ⟨⟨_, IntermediateField.mem_adjoin_simple_self K _⟩, (CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap F M).injective).1 (b ^ p ^ n).isIntegral_coe⟩
  have e : b ^ p ^ n = algebraMap _ _ ν := RingOfIntegers.ext rfl
  obtain ⟨I, hI⟩ := exists_ideal_pow_of_root_of_inertia_eq_bot N F (cf F).2.1 (ν := ν) (fun o => pow_ne_zero _ b0 (by rw [e, o, map_zero])) (b := b) (map_pow (algebraMap (𝓞 M) M) _ _).symm
  refine ⟨F, inferInstance, ν, I, b, (IntermediateField.le_iff_le _ _).1 (IntermediateField.adjoin_simple_le_iff.2 fun u => congrArg (algebraMap (𝓞 M) M) (?_ : u.1 • b ^ p ^ n = _)), hI, e, hb⟩
  rw [smul_pow', hb, mul_pow, pw, show p ^ n • c u = 0 from congrFun cn u, ofAdd_zero, map_one, one_mul]
end ProPGrothendieck.RestrictedRamification.B
