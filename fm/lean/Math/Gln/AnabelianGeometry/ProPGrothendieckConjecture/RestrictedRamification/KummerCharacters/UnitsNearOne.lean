import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.UnitNormStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.CharacterExtension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Reciprocity.RestrictionOfScalars

noncomputable section
namespace ProPGrothendieck.RestrictedRamification
open NumberField MulAction Multiplicative ProPGrothendieck.MeasureValuedCocycles
open scoped Pointwise
open Finset
theorem exists_injective_zmod_to_zmod_pow (p j : ℕ) [Fact p.Prime] : ∃ ι : Multiplicative (ZMod p) →* Multiplicative (ZMod (p ^ (j + 1))), Function.Injective ι := by
  have pp : p.Prime := Fact.out
  suffices ∃ f : ZMod p →+ ZMod (p ^ (j + 1)), Function.Injective f from this.elim fun f h => ⟨f.toMultiplicative, h⟩
  refine ⟨ZMod.lift p ⟨zmultiplesHom _ ((p ^ j : ℕ) : ZMod (p ^ (j + 1))), by
    rw [zmultiplesHom_apply, natCast_zsmul, nsmul_eq_mul, ← Nat.cast_mul, ← pow_succ', ZMod.natCast_self]⟩, (ZMod.lift_injective p).2 fun n h => ?_⟩
  rw [zmultiplesHom_apply, zsmul_eq_mul, ← Int.cast_natCast, ← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd, pow_succ', Nat.cast_mul] at h
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd n p).2 (Int.dvd_of_mul_dvd_mul_right (by exact_mod_cast pow_ne_zero _ pp.ne_zero) h)
theorem zmod_eq_one_of_pow_eq_one_of_not_dvd {p t : ℕ} [Fact p.Prime] {x : Multiplicative (ZMod p)} (h : ¬ p ∣ t) (e : x ^ t = 1) : x = 1 := by
  have : (t : ZMod p) * x.toAdd = 0 := by rw [← nsmul_eq_mul, ← toAdd_pow, e]; rfl
  exact (mul_eq_zero.1 this).resolve_left (mt (ZMod.natCast_eq_zero_iff t p).1 h)
theorem multiplicative_zmod_pow_self {p : ℕ} (x : Multiplicative (ZMod p)) : x ^ p = 1 := by rw [← toAdd_eq_zero, toAdd_pow]; simp
theorem bijective_pow_fin_of_ne_one {p : ℕ} [Fact p.Prime] {x : Multiplicative (ZMod p)} (h : x ≠ 1) : Function.Bijective fun i : Fin p => x ^ i.1 :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨fun i j e => Fin.ext (pow_injOn_Iio_orderOf (by rw [orderOf_eq_prime (multiplicative_zmod_pow_self x) h]; exact i.2) (by rw [orderOf_eq_prime (multiplicative_zmod_pow_self x) h]; exact j.2) e), by simp⟩
theorem hom_comp_mem_continuousCharactersModN {n n' : ℕ} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (ι : Multiplicative (ZMod n) →* Multiplicative (ZMod n')) {l} (o : l ∈ ContinuousCharactersModN n G) : ι.comp l ∈ ContinuousCharactersModN n' G :=
  Subgroup.isOpen_mono (H₁ := l.ker) (H₂ := (ι.comp l).ker) (fun _ e => (congrArg ι e).trans ι.map_one) o
theorem transfer_eq_apply_pow {p : ℕ} [Fact p.Prime] {G A : Type} [Group G] [CommGroup A] {H : Subgroup G} [H.FiniteIndex] (φ : G →* Multiplicative (ZMod p)) (e : H = φ.ker) (ψ : H →* A) {a : G} (h : φ a ≠ 1) (y : H) (k : y = a ^ p) : ψ.transfer a = ψ y := by
  subst e
  have o : ∀ g : G, ∃ i : ℕ, ((a ^ i : G) : G ⧸ φ.ker) = g := fun g => ((bijective_pow_fin_of_ne_one h).2 (φ g)).elim fun i w => ⟨i, QuotientGroup.eq.2 (by simp [← w])⟩
  have : Subsingleton (Quotient (orbitRel (Subgroup.zpowers a) (G ⧸ φ.ker))) := subsingleton_of_forall_eq ⟦1⟧ fun q => q.inductionOn fun q => q.induction_on fun g => Quotient.sound
    ((o g).elim fun i w => ⟨⟨_, Subgroup.npow_mem_zpowers a i⟩, (congrArg QuotientGroup.mk (mul_one _)).trans w⟩)
  have := Fintype.ofFinite (Quotient (orbitRel (Subgroup.zpowers a) (G ⧸ φ.ker)))
  rw [MonoidHom.transfer_eq_prod_quotient_orbitRel_zpowers_quot, Fintype.prod_subsingleton _ ⟦1⟧]
  generalize (Quotient.out ⟦1⟧ : G ⧸ φ.ker) = q
  have f : ∀ n, a ^ n • q = q ↔ φ a ^ n = 1 := fun n => by rw [← q.out_eq', MulAction.Quotient.smul_mk, QuotientGroup.eq]; simp
  have w : Function.minimalPeriod (a • ·) q = p := Function.minimalPeriod_eq_prime (MulAction.isPeriodicPt_smul_iff.2 ((f p).2 (multiplicative_zmod_pow_self _))) fun z => h (by simpa using (f 1).1 ((pow_one a).symm ▸ z))
  obtain ⟨i, v⟩ := o q.out
  rw [← mul_inv_cancel_comm (ψ ⟨_, QuotientGroup.eq.1 v⟩⁻¹) (ψ y), ← map_inv, ← map_mul, ← map_mul]
  refine congrArg ψ (Subtype.ext ?_)
  simp only [w, k, Subgroup.coe_mul, Subgroup.coe_inv]
  group
theorem transfer_mem_continuousCharactersModN {n : ℕ} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {H : Subgroup G} [H.FiniteIndex] (ψ : H →* Multiplicative (ZMod n)) (o : IsOpen (H : Set G)) (h : ψ ∈ ContinuousCharactersModN n H) : ψ.transfer ∈ ContinuousCharactersModN n G := by
  have u : IsOpen (ψ.ker.map H.subtype : Set G) := o.isOpenMap_subtype_val _ h
  have := Subgroup.quotient_finite_of_isOpen _ u
  have := (ψ.ker.map H.subtype).finiteIndex_of_finite_quotient
  refine Subgroup.isOpen_mono (H₂ := ψ.transfer.ker) (fun g i => ?_) (Subgroup.isOpen_of_isClosed_of_finiteIndex _ (Subgroup.normalCore_isClosed _ (Subgroup.isClosed_of_isOpen _ u)))
  have := Fintype.ofFinite (Quotient (orbitRel (Subgroup.zpowers g) (G ⧸ H)))
  rw [MonoidHom.mem_ker, MonoidHom.transfer_eq_prod_quotient_orbitRel_zpowers_quot]
  exact prod_eq_one fun q _ => ψ.mem_ker.1 <| (Subgroup.mem_map_iff_mem H.subtype_injective).1 (Subgroup.normalCore_le _ (Subgroup.Normal.conj_mem' inferInstance _ (pow_mem i _) _))
section
variable {p m : ℕ} [Fact p.Prime] {K L N : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field N] [Algebra K L] [Algebra L N] [Algebra K N] [IsScalarTower K L N] [IsAlgClosure K N]
variable (p m) in
def Lw (A B : Subgroup (N ≃ₐ[K] N)) : Prop := ∀ j, ∃ s, ∀ ε : (𝓞 N)ˣ, (∀ g ∈ A ⊓ B, g • (ε : 𝓞 N) = ε) → (m : 𝓞 N) ^ s ∣ (ε : 𝓞 N) - 1 →
  ∃ ε₀ η : (𝓞 N)ˣ, (∀ g ∈ A, g • (ε₀ : 𝓞 N) = ε₀) ∧ (∀ g ∈ A ⊓ B, g • (η : 𝓞 N) = η) ∧ (m : 𝓞 N) ^ j ∣ (ε₀ : 𝓞 N) - 1 ∧ ε = ε₀ * η ^ p ^ j
omit [IsAlgClosure K N] in
theorem exists_character_eq_on_ray_class (rm : ReciprocityModPrimePower p m 1 K N) {l} (o : l ∈ ContinuousCharactersModN p (N ≃ₐ[K] N)) {d} (f : Fd m l d) : ∃ k > 0, ∀ I J, I ≠ ⊥ → J ≠ ⊥ → IsRayEquivalent₂ m k I J → om d I = om d J := by
  obtain ⟨ι, i⟩ := exists_injective_zmod_to_zmod_pow p 0
  obtain ⟨r, h⟩ := rm (ι.comp l) (hom_comp_mem_continuousCharactersModN ι o) (fun q => ι (d q)) fun g q a b c => congrArg ι (f g q a b c)
  have z : ∀ a : 𝓞 K, a ≠ 0 → (m : 𝓞 K) ^ (r + 1) ∣ a - 1 → om d (Ideal.span {a}) = 1 := fun a n e => i (by
    rw [← idealExtension_map, map_one]
    exact h a _ ⟨idealCoprime_span_of_dvd_sub_one n ((dvd_pow_self _ r.succ_ne_zero).trans e), ⊤, 0, (Ideal.mul_top _).symm, trivial⟩ fun v _ u => Ideal.mem_of_dvd _ ((pow_dvd_pow _ r.le_succ).trans e) (Ideal.pow_mem_pow u.2 r))
  refine ⟨r + 1, r.succ_pos, fun I J u v ⟨a, b, x, y, n, e⟩ => ?_⟩
  have n' : b ≠ 0 := by rintro rfl; simp [u, n] at e
  have := congrArg (om d) e
  rwa [idealExtension_mul₂ _ u (by simpa using n), idealExtension_mul₂ _ v (by simpa using n'), z a n x, z b n' y, mul_one, mul_one] at this
variable {φ ω : (N ≃ₐ[K] N) →* Multiplicative (ZMod p)} (hL : ∀ g : N ≃ₐ[K] N, (∀ y, g (algebraMap L N y) = algebraMap L N y) ↔ g ∈ φ.ker ⊓ ω.ker) [IsGalois K L]
omit [NumberField K] [NumberField L] [IsAlgClosure K N] in
theorem algebraMap_restrictNormalHom_smul (g : N ≃ₐ[K] N) (y : 𝓞 L) : algebraMap _ (𝓞 N) (AlgEquiv.restrictNormalHom L g • y) = g • algebraMap _ (𝓞 N) y := RingOfIntegers.ext (g.restrictNormal_commutes L y)
include hL
omit [NumberField K] [NumberField L] [IsAlgClosure K N] in
theorem restrictNormalHom_eq_one_iff {g : N ≃ₐ[K] N} : AlgEquiv.restrictNormalHom L g = 1 ↔ φ g = 1 ∧ ω g = 1 :=
  Iff.trans (AlgEquiv.ext_iff.trans (forall_congr' fun y => by rw [← g.restrictNormal_commutes L y, (algebraMap L N).injective.eq_iff]; rfl)) (hL g)
omit [NumberField L] in
theorem commute_pow_eq_one_and_bijective_pow_mul_pow {a t : N ≃ₐ[K] N} (a1 : φ a ≠ 1) (a2 : ω a = 1) (t1 : φ t = 1) (t2 : ω t ≠ 1) {σ τ} (eσ : σ = AlgEquiv.restrictNormalHom L a) (eτ : τ = AlgEquiv.restrictNormalHom L t) :
    Commute σ τ ∧ σ ^ p = 1 ∧ τ ^ p = 1 ∧ Function.Bijective fun i : Fin p × Fin p => σ ^ i.1.1 * τ ^ i.2.1 := by
  have e : ∀ g g', AlgEquiv.restrictNormalHom L g = AlgEquiv.restrictNormalHom L g' ↔ φ g = φ g' ∧ ω g = ω g' := fun g g' => by
    rw [← mul_inv_eq_one, ← map_inv, ← map_mul, restrictNormalHom_eq_one_iff hL]; simp [mul_inv_eq_one]
  subst eσ eτ
  simp only [Commute, SemiconjBy, ← map_pow, ← map_mul]
  refine ⟨(e _ _).2 (by simp [a2, t1]), (restrictNormalHom_eq_one_iff hL).2 (by simp [multiplicative_zmod_pow_self]), (restrictNormalHom_eq_one_iff hL).2 (by simp [multiplicative_zmod_pow_self]), fun i j w => ?_, (AlgEquiv.restrictNormalHom_surjective N).forall.2 fun g => ?_⟩
  · have := (e _ _).1 w
    simp only [map_mul, map_pow, a2, t1, one_pow, mul_one, one_mul] at this
    exact Prod.ext ((bijective_pow_fin_of_ne_one a1).1 this.1) ((bijective_pow_fin_of_ne_one t2).1 this.2)
  obtain ⟨i, u⟩ := (bijective_pow_fin_of_ne_one a1).2 (φ g)
  obtain ⟨j, v⟩ := (bijective_pow_fin_of_ne_one t2).2 (ω g)
  exact ⟨(i, j), (e _ _).2 (by simp [a2, t1, ← u, ← v])⟩
theorem unitsNearOne_lp (m0 : m ≠ 0) {A : Subgroup (N ≃ₐ[K] N)} (lw : Lw p m A ω.ker) (le : φ.ker ≤ A) {a t : N ≃ₐ[K] N} (a1 : a ∈ A ⊓ ω.ker) (t1 : φ t = 1) {σ τ} (eσ : σ = AlgEquiv.restrictNormalHom L a) (eτ : τ = AlgEquiv.restrictNormalHom L t)
    (gn : ∀ g ∈ A ⊓ ω.ker, AlgEquiv.restrictNormalHom L g ∈ Subgroup.zpowers σ) (c : Commute σ τ) (tp : τ ^ p = 1) (k : ℕ) : ∃ s > k, UnitNormsArePrimePowers p m σ τ s k := by
  have pp : p.Prime := Fact.out
  have := IsGalois.tower_top_of_isGalois K L N
  have inj := FaithfulSMul.algebraMap_injective (𝓞 L) (𝓞 N)
  have := charZero_of_injective_algebraMap inj
  have dn : ∀ z : 𝓞 N, (∀ g ∈ φ.ker ⊓ ω.ker, g • z = z) → ∃ y, algebraMap (𝓞 L) _ y = z := fun z h => (isInvariant_galois_ringOfIntegers L N).1 z fun g => h (g.restrictScalars K) ((hL _).1 g.commutes)
  have du : ∀ z : (𝓞 N)ˣ, (∀ g ∈ A ⊓ ω.ker, g • z.1 = z) → ∃ y : (𝓞 L)ˣ, algebraMap _ _ y.1 = z.1 := fun z h => by
    obtain ⟨y, e⟩ := dn z fun g i => h g ⟨le i.1, i.2⟩
    exact ⟨(IsUnit.of_map (algebraMap _ (𝓞 N)) y (e ▸ z.isUnit)).unit, e⟩
  have : Finite (𝓞 L ⧸ Ideal.span {(m : 𝓞 L) ^ k}) := Ideal.finiteQuotientOfFreeOfNeBot _ (by simp [m0])
  obtain ⟨e, u, v, w⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.card_pos (α := (𝓞 L ⧸ Ideal.span {(m : 𝓞 L) ^ k})ˣ)).ne' p pp.ne_one
  obtain ⟨s, h⟩ := lw (k + e + 1)
  refine ⟨k + 1 + s, by omega, fun ε x y => ?_⟩
  obtain ⟨_, _, b, b', ⟨z, r⟩, r'⟩ := h (Units.map (algebraMap (𝓞 L) (𝓞 N)).toMonoidHom ε) (fun g i => (algebraMap_restrictNormalHom_smul g _).symm.trans (congrArg _ ((Subgroup.zpowers_le (H := stabilizer _ ε.1)).2 x (gn g i))))
    (by simpa using map_dvd (algebraMap (𝓞 L) (𝓞 N)) ((pow_dvd_pow _ (Nat.le_add_left s _)).trans y))
  obtain ⟨ε₀, f⟩ := du _ fun g i => b g i.1
  obtain ⟨η, f'⟩ := du _ b'
  obtain ⟨z, rfl⟩ := dn z fun g i => mul_left_cancel₀ (pow_ne_zero (k + e + 1) (Nat.cast_ne_zero.2 m0 : (m : 𝓞 N) ≠ 0)) (by
    have := congrArg (MulSemiringAction.toRingHom _ (𝓞 N) g) r
    rw [map_sub, map_one, map_mul, map_pow, map_natCast] at this
    exact this.symm.trans ((congrArg (· - 1) (b g (le i.1))).trans r))
  replace r : (m : 𝓞 L) ^ k ∣ ε₀.1 - 1 := (pow_dvd_pow _ (by omega : k ≤ k + e + 1)).trans ⟨z, inj (by simpa [f] using r)⟩
  obtain rfl : ε = ε₀ * η ^ p ^ (k + e + 1) := Units.ext (inj (by simpa [f, f'] using congrArg Units.val r'))
  have s0 : σ • ε₀.1 = ε₀ := inj (by rw [eσ, algebraMap_restrictNormalHom_smul, f, b a a1.1])
  have t0 : τ • ε₀.1 = ε₀ := inj (by rw [eτ, algebraMap_restrictNormalHom_smul, f, b t (le t1)])
  have s1 : σ • η.1 = η := inj (by rw [eσ, algebraMap_restrictNormalHom_smul, f', b' a a1])
  obtain ⟨θ, hθ⟩ : IsUnit (∏ i ∈ range p, τ ^ i • η.1) := IsUnit.prod_iff.2 fun i _ => η.isUnit.map (MulSemiringAction.toRingHom _ _ (τ ^ i))
  have s2 : σ • θ.1 = θ := by rw [hθ, smul_prod']; exact prod_congr rfl fun i _ => by rw [← mul_smul, (c.pow_right i).eq, mul_smul, s1]
  have t2 : τ • θ.1 = θ := mul_right_cancel₀ η.ne_zero (by
    have := (prod_range_succ' (fun i => τ ^ i • η.1) p).symm.trans (prod_range_succ _ p)
    simpa only [hθ, smul_prod', ← mul_smul, ← pow_succ', tp, pow_zero, one_smul] using this)
  refine ⟨u, (ε₀ * θ ^ p ^ (k + e)) ^ u, v, by simp [smul_pow', s0, s2], by simp [smul_pow', t0, t2], ?_, ?_⟩
  · have := congrArg Units.val (pow_card_eq_one' (x := Units.map (Ideal.Quotient.mk (Ideal.span {(m : 𝓞 L) ^ k})).toMonoidHom (θ ^ p ^ k)))
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq] at r ⊢
    simpa [r, w, pow_add, pow_mul] using this
  · simp only [Units.val_mul, Units.val_pow_eq_pow_val, smul_mul', smul_pow', prod_mul_distrib, prod_pow, ← hθ, show ∀ i, τ ^ i • ε₀.1 = ε₀ from fun i => (stabilizer _ ε₀.1).pow_mem t0 i, prod_const, card_range]
    ring
end
end ProPGrothendieck.RestrictedRamification
