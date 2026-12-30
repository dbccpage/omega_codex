import Gln.AnabelianGeometry.ReciprocityLaw.LObject.Statements
import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.InductionPlaces
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Levels

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObject
open NumberField Filter Function Galois Galois.InductionPlaces
open scoped Pointwise

namespace Places

theorem exists_pow_eq {k k' F : Type} [Field k] [Field k'] [Finite k] [Finite k'] [Algebra k k']
    [CommRing F] [IsDomain F] (a b : k' →+* F)
    (h : ∀ x, b (algebraMap k k' x) = a (algebraMap k k' x)) :
    ∃ m, Nat.card k ^ m < Nat.card k' ∧ ∀ y, a y ^ Nat.card k ^ m = b y := by
  let _ := Fintype.ofFinite k
  let _ := (a.comp (algebraMap k k')).toAlgebra
  let a' : k' →ₐ[k] F := ⟨a, fun _ => rfl⟩
  have hi : Injective fun s : k' →ₐ[k] k' => a'.comp s := fun _ _ h =>
    AlgHom.ext fun x => a.injective (DFunLike.congr_fun h x)
  obtain ⟨m, hm⟩ := ((hi.comp (FiniteField.bijective_frobeniusAlgHom_pow k k').1).bijective_of_nat_card_le
    (by simpa using card_algHom_le_finrank k k' F)).2 ⟨b, h⟩
  refine ⟨m, ?_, fun y => ?_⟩
  · rw [Module.natCard_eq_pow_finrank (K := k) (V := k')]
    exact Nat.pow_lt_pow_right Finite.one_lt_card m.2
  · simpa [a', FiniteField.coe_frobeniusAlgHom, pow_iterate] using DFunLike.congr_fun hm y

variable {K : Type} [Field K] {X : Extension K} (Y : X.Level) (𝔓 : Ideal (𝓞 (AlgebraicClosure K)))

theorem restrict_apply (σ : GaloisGroup Y.L) (x : AlgebraicClosure Y.L) :
    Y.restrict σ (Y.τ.toRingEquiv x) = Y.τ.toRingEquiv (σ x) := by
  obtain ⟨r, rfl⟩ := Y.surjective σ
  rw [Y.restrict_proj]
  exact (Y.proj_apply r x).symm

def reduce (g : GaloisGroup K) : 𝓞 (AlgebraicClosure Y.L) →+* 𝓞 (AlgebraicClosure K) ⧸ 𝔓 :=
  (Ideal.Quotient.mk 𝔓).comp ((MulSemiringAction.toRingHom _ _ g).comp
    (RingOfIntegers.mapRingHom Y.τ.toRingEquiv.toRingHom))

def residue (g : GaloisGroup K) : 𝓞 Y.L →+* 𝓞 (AlgebraicClosure K) ⧸ 𝔓 :=
  (reduce Y 𝔓 g).comp (algebraMap _ _)

theorem reduce_mul_proj (g : GaloisGroup K) (r : Y.R) (x : 𝓞 (AlgebraicClosure Y.L)) :
    reduce Y 𝔓 (g * X.proj r) x = reduce Y 𝔓 g (Y.proj r • x) :=
  congrArg (Ideal.Quotient.mk 𝔓) (RingOfIntegers.ext (congrArg g (Y.proj_apply r x).symm))

theorem residue_algebraMap (g : GaloisGroup K) (x : 𝓞 K) :
    residue Y 𝔓 g (algebraMap _ _ x) = Ideal.Quotient.mk 𝔓 (algebraMap _ _ x) :=
  congrArg (Ideal.Quotient.mk 𝔓) (RingOfIntegers.ext ((Y.τ.trans g).commutes x))

variable {𝔓} in
theorem reduce_pow_mul {σ : GaloisGroup K} {q : ℕ} (h : ∀ x, σ • x - x ^ q ∈ 𝔓) (m : ℕ)
    (g : GaloisGroup K) (x : 𝓞 (AlgebraicClosure Y.L)) :
    reduce Y 𝔓 (σ ^ m * g) x = reduce Y 𝔓 g x ^ q ^ m :=
  Ideal.Quotient.eq.2
    (pow_smul_sub_mem h m (g • RingOfIntegers.mapRingHom Y.τ.toRingEquiv.toRingHom x))

variable [NumberField K]

theorem eventually_residue_eq_iff :
    ∀ᶠ v : Place K in cofinite, ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure K)), 𝔓.LiesOver v.asIdeal →
      ∀ g g', g⁻¹ * g' ∈ Y.R.toSubgroup.map X.proj ↔ residue Y 𝔓 g' = residue Y 𝔓 g := by
  have := Y.restrict.range.quotient_finite_of_isOpen Y.isOpenEmbedding_restrict.isOpen_range
  have := InductionPlaces.smulCommClass K
  have := InductionPlaces.smulCommClass Y.L
  filter_upwards [eventually_mem_range (restrict_apply Y)] with v hv 𝔓 _ g g'
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨r, hr, h⟩
    obtain rfl := eq_inv_mul_iff_mul_eq.1 h
    refine RingHom.ext fun y => (reduce_mul_proj Y 𝔓 g ⟨r, hr⟩ _).trans ?_
    exact congrArg (reduce Y 𝔓 g) (smul_algebraMap _ y)
  · refine (Y.mem_map_proj _).2 ((mem_range_iff (restrict_apply Y) _).1
      (hv (g⁻¹ • 𝔓) inferInstance _ fun y => ?_))
    rw [Ideal.mem_inv_pointwise_smul_iff, smul_sub, mul_smul, smul_inv_smul]
    exact Ideal.Quotient.eq.1 (DFunLike.congr_fun h y)

variable [𝔓.IsPrime]

theorem exists_place (v : Place K) [𝔓.LiesOver v.asIdeal] (g : GaloisGroup K) :
    ∃ w : Place Y.L, w.asIdeal.LiesOver v.asIdeal ∧ ∀ y, y ∈ w.asIdeal ↔ residue Y 𝔓 g y = 0 := by
  have h : (RingHom.ker (residue Y 𝔓 g)).LiesOver v.asIdeal := ⟨Ideal.ext fun x => by
    rw [Ideal.under_def, Ideal.mem_comap, RingHom.mem_ker, residue_algebraMap,
      Ideal.Quotient.eq_zero_iff_mem, 𝔓.mem_of_liesOver v.asIdeal]⟩
  exact ⟨⟨_, RingHom.ker_isPrime (residue Y 𝔓 g), Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot _⟩, h,
    fun _ => .rfl⟩

theorem exists_embedding (v : Place K) [𝔓.LiesOver v.asIdeal] (w : Place Y.L)
    (hw : w.asIdeal.LiesOver v.asIdeal) : ∃ g, ∀ y, y ∈ w.asIdeal ↔ residue Y 𝔓 g y = 0 := by
  obtain ⟨𝔔, _, _⟩ := exists_prime_liesOver w
  let 𝔔' := 𝔔.comap (RingOfIntegers.mapRingHom Y.τ.symm.toRingEquiv.toRingHom)
  have : 𝔔'.LiesOver v.asIdeal := ⟨Ideal.ext fun x => by
    rw [w.asIdeal.mem_of_liesOver v.asIdeal, 𝔔.mem_of_liesOver w.asIdeal]
    exact iff_of_eq (congrArg (· ∈ 𝔔) (RingOfIntegers.ext (Y.τ.symm.commutes x).symm))⟩
  obtain ⟨g, rfl⟩ := exists_smul_eq_of_liesOver v 𝔔' 𝔓
  refine ⟨g, fun y => .symm (Ideal.Quotient.eq_zero_iff_mem.trans
    (Ideal.smul_mem_pointwise_smul_iff.trans ?_))⟩
  rw [𝔔.mem_of_liesOver w.asIdeal]
  exact iff_of_eq (congrArg (· ∈ 𝔔) (RingOfIntegers.ext (Y.τ.symm_apply_apply _)))

theorem exists_residue_pow_eq (v : Place K) {w : Place Y.L} (hw : w.asIdeal.LiesOver v.asIdeal)
    {g g' : GaloisGroup K} (hg : ∀ y, y ∈ w.asIdeal ↔ residue Y 𝔓 g y = 0)
    (hg' : ∀ y, y ∈ w.asIdeal ↔ residue Y 𝔓 g' y = 0) :
    ∃ m < w.asIdeal.inertiaDeg (𝓞 K),
      ∀ y, residue Y 𝔓 g y ^ v.asIdeal.absNorm ^ m = residue Y 𝔓 g' y := by
  let _ := Ideal.Quotient.field v.asIdeal
  let _ := Ideal.Quotient.field w.asIdeal
  obtain ⟨m, hm, h⟩ := exists_pow_eq (k := 𝓞 K ⧸ v.asIdeal) (k' := 𝓞 Y.L ⧸ w.asIdeal)
    (Ideal.Quotient.lift w.asIdeal (residue Y 𝔓 g) fun y => (hg y).1)
    (Ideal.Quotient.lift w.asIdeal (residue Y 𝔓 g') fun y => (hg' y).1)
    (Ideal.Quotient.mk_surjective.forall.2 fun x =>
      (residue_algebraMap Y 𝔓 g' x).trans (residue_algebraMap Y 𝔓 g x).symm)
  refine ⟨m, ?_, fun y => h (Ideal.Quotient.mk _ y)⟩
  rw [← Nat.pow_lt_pow_iff_right (HeightOneSpectrum.one_lt_absNorm v),
    Ideal.absNorm_pow_inertiaDeg v.asIdeal w.asIdeal]
  exact hm

end Places

open Places in
theorem frobeniusCycles : FrobeniusCycles := by
  intro K _ _ X Y
  filter_upwards [eventually_residue_eq_iff Y] with v hv
  refine ⟨Finite.of_injective (β := v.asIdeal.primesOver (𝓞 Y.L))
    (fun w => ⟨w.1.asIdeal, w.1.isPrime, w.2⟩) fun _ _ h =>
      Subtype.ext (IsDedekindDomain.HeightOneSpectrum.ext (congrArg Subtype.val h)), ?_⟩
  rintro σ ⟨𝔓, _, h𝔓, hσ⟩
  specialize hv 𝔓 h𝔓
  let W := {w : Place Y.L // w.asIdeal.LiesOver v.asIdeal}
  have hq := HeightOneSpectrum.one_lt_absNorm v
  have hnorm (w : W) : v.asIdeal.absNorm ^ w.1.asIdeal.inertiaDeg (𝓞 K) = w.1.asIdeal.absNorm :=
    have := w.2
    Ideal.absNorm_pow_inertiaDeg v.asIdeal w.1.asIdeal
  have hpow (m : ℕ) (g y) : residue Y 𝔓 (σ ^ m * g) y = residue Y 𝔓 g y ^ v.asIdeal.absNorm ^ m :=
    reduce_pow_mul Y hσ m g _
  choose t ht using fun w : W => exists_embedding Y 𝔓 v w.1 w.2
  have hlength (w : W) (m : ℕ) : (t w)⁻¹ * (σ ^ m * t w) ∈ Y.R.toSubgroup.map X.proj ↔
      w.1.asIdeal.inertiaDeg (𝓞 K) ∣ m := by
    rw [hv, ← forall_sub_pow_mem_iff w.1 hq (hnorm w), RingHom.ext_iff]
    refine forall_congr' fun y => ?_
    rw [ht, map_sub, map_pow, hpow, sub_eq_zero, eq_comm]
  have hplace (w : W) (m : ℕ) (y) : y ∈ w.1.asIdeal ↔ residue Y 𝔓 (σ ^ m * t w) y = 0 := by
    rw [ht, hpow, pow_eq_zero_iff (by positivity)]
  choose r hR hr using fun w => (hlength w _).2 dvd_rfl
  refine ⟨fun w => ⟨r w, hR w⟩, fun w => ?_, t, fun w => ⟨?_, (hr w).trans (mul_assoc _ _ _).symm⟩,
    ?_, ?_⟩
  · refine ⟨_, RingHom.ker_isPrime (reduce Y 𝔓 (t w)), ⟨Ideal.ext (ht w)⟩, fun x => ?_⟩
    rw [RingHom.mem_ker, map_sub, map_pow, ← reduce_mul_proj, hr, mul_inv_cancel_left,
      reduce_pow_mul Y hσ, hnorm, sub_self]
  · refine (Nat.pow_lt_pow_iff_right hq).1 ?_
    rw [hnorm]
    exact HeightOneSpectrum.one_lt_absNorm w.1
  · rintro ⟨w, m, hm⟩ ⟨w', n, hn⟩ h
    dsimp only at h hm hn
    obtain rfl : w = w' := Subtype.ext <| IsDedekindDomain.HeightOneSpectrum.ext <|
      Ideal.ext fun y => by rw [hplace w m, hplace w' n, (hv _ _).1 (QuotientGroup.eq.1 h)]
    suffices m = n by subst this; rfl
    wlog hmn : m ≤ n generalizing m n
    · exact (this n hn m hm h.symm (by omega)).symm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    rw [QuotientGroup.eq, mul_inv_rev, pow_add, mul_assoc, mul_assoc, inv_mul_cancel_left,
      hlength] at h
    rw [Nat.eq_zero_of_dvd_of_lt h (by omega), add_zero]
  · refine QuotientGroup.mk_surjective.forall.2 fun g => ?_
    obtain ⟨w, hw, hg⟩ := exists_place Y 𝔓 v g
    obtain ⟨m, hm, h⟩ := exists_residue_pow_eq Y 𝔓 v hw (ht ⟨w, hw⟩) hg
    exact ⟨⟨⟨w, hw⟩, m, hm⟩, QuotientGroup.eq.2 ((hv _ _).2
      (RingHom.ext fun y => ((hpow _ _ y).trans (h y)).symm))⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObject
