import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.DecompositionGroups.DivisibleClassesStatements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.KummerCharacters.DualityKernel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.CharacterExtension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Places.PlaceBelowMaximalIdeal
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Places.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Reciprocity.RestrictionOfScalars

noncomputable section
namespace ProPGrothendieck.RestrictedRamification.B
open NumberField ProPGrothendieck.MeasureValuedCocycles IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
theorem locallyConstant_cocycle_is_coboundary_on_subgroup {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (H : Subgroup (Ω ≃ₐ[K] Ω)) (a : H → Ωˣ) (ha : IsLocallyConstant a) (hc : ∀ g h, (a (g * h) : Ω) = a g * g.1 (a h)) :
    ∃ b : Ω, b ≠ 0 ∧ ∀ g : H, g.1 b = a g * b := by
  classical
  have h1 : (a 1 : Ω) = 1 := by
    have := hc 1 1
    rw [mul_one] at this
    exact (mul_eq_left₀ (a 1).ne_zero).1 this.symm
  obtain ⟨u, u1, u2⟩ := (mem_nhds_subtype _ _ _).1 (ha.eventually_eq 1)
  obtain ⟨L, hL, hV⟩ := (krullTopology_mem_nhds_one_iff K Ω _).1 u1
  have h2 : ∀ g g' : H, (∀ z : L, g.1 z = g'.1 z) → (a g : Ω) = a g' := by
    intro g g' h
    have h3 : a (g'⁻¹ * g) = a 1 := u2 (hV (show g'.1⁻¹ * g.1 ∈ L.fixingSubgroup from
      (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun z hz => by
        rw [AlgEquiv.mul_apply, h ⟨z, hz⟩, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]))
    have := hc g' (g'⁻¹ * g)
    rwa [mul_inv_cancel_left, h3, h1, map_one, mul_one] at this
  let S := {s : L →ₐ[K] Ω // ∃ g : H, ∀ z : L, s z = g.1 z}
  have : Fintype S := Fintype.ofFinite S
  choose r hs using fun s : S => s.2
  have hli : LinearIndependent Ω fun s : S => s.1.toLinearMap :=
    (linearIndependent_algHom_toLinearMap K L Ω).comp _ Subtype.val_injective
  have hne : ∃ c : L, ∑ s : S, (a (r s) : Ω) * s.1 c ≠ 0 := by
    by_contra h
    push Not at h
    have := Fintype.linearIndependent_iff.1 hli (fun s => a (r s)) (by
      ext c
      simpa [LinearMap.sum_apply] using h c) ⟨L.val, 1, fun _ => rfl⟩
    exact (a _).ne_zero this
  obtain ⟨c, hb⟩ := hne
  refine ⟨_, inv_ne_zero hb, fun g => ?_⟩
  let e : S → S := fun s => ⟨(g.1 : Ω →ₐ[K] Ω).comp s.1, g * r s, fun z => by simp [hs]⟩
  have he : Function.Bijective e := Finite.injective_iff_bijective.1 fun s t h => Subtype.ext <| AlgHom.ext fun z =>
    g.1.injective (congrArg (fun u : S => u.1 z) h)
  have h4 : (a g : Ω) * g.1 (∑ s : S, (a (r s) : Ω) * s.1 c) = ∑ s : S, (a (r s) : Ω) * s.1 c := by
    rw [map_sum, Finset.mul_sum, ← he.sum_comp fun s => (a (r s) : Ω) * s.1 c]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_mul, ← mul_assoc, ← hc g, h2 (r (e s)) (g * r s) fun z => by rw [← hs]; simp [e, hs]]
    rfl
  rw [map_inv₀]
  conv_rhs => rw [← h4]
  rw [mul_inv, mul_inv_cancel_left₀ (a g).ne_zero]
theorem valuation_under_pow_card_inertia (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] [IsGalois F L]
    (w : HeightOneSpectrum (𝓞 L)) (x : F) :
    (w.under (𝓞 F)).valuation F x ^ Nat.card (w.asIdeal.inertia (L ≃ₐ[F] L)) = w.valuation L (algebraMap F L x) := by
  have : w.asIdeal.LiesOver (w.under (𝓞 F)).asIdeal := ⟨rfl⟩
  have := w.isMaximal
  have := (w.under (𝓞 F)).isMaximal
  rw [← valuation_liesOver L (w.under (𝓞 F)) w x, Ideal.card_inertia_eq_ramificationIdxIn (G := L ≃ₐ[F] L) (w.under (𝓞 F)).asIdeal w.asIdeal,
    Ideal.ramificationIdxIn_eq_ramificationIdx _ w.asIdeal (L ≃ₐ[F] L),
    Ideal.ramificationIdx'_eq_ramificationIdx _ _ (w.under (𝓞 F)).ne_bot]

theorem exists_valuation_eq_pow_of_inertia_fixes_root (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] [IsGalois F L] (w : HeightOneSpectrum (𝓞 L)) (b : L) (h : ∀ g ∈ w.asIdeal.inertia (L ≃ₐ[F] L), g b = b)
    {e : ℕ} {x : F} (hx : b ^ e = algebraMap F L x) : ∃ t, (w.under (𝓞 F)).valuation F x = t ^ e := by
  let T := IntermediateField.fixedField (w.asIdeal.inertia (L ≃ₐ[F] L))
  have hbT : b ∈ T := fun g => h g.1 g.2
  have h1 := valuation_under_pow_card_inertia T L w ⟨b, hbT⟩
  have h2 : w.asIdeal.inertia (L ≃ₐ[T] L) = ⊤ := by
    rw [eq_top_iff]
    intro g _ x
    have : g.restrictScalars F ∈ w.asIdeal.inertia (L ≃ₐ[F] L) := by
      rw [← IntermediateField.fixingSubgroup_fixedField (w.asIdeal.inertia (L ≃ₐ[F] L)), IntermediateField.mem_fixingSubgroup_iff]
      exact fun y hy => g.commutes ⟨y, hy⟩
    exact this x
  rw [h2, Subgroup.card_top, IsGalois.card_aut_eq_finrank, IntermediateField.finrank_fixedField_eq_card] at h1
  change _ = w.valuation L b at h1
  have h3 := valuation_under_pow_card_inertia F L w x
  rw [← hx, map_pow, ← h1, ← pow_mul, mul_comm, pow_mul] at h3
  exact ⟨_, (pow_left_inj₀ zero_le zero_le Nat.card_pos.ne').1 h3⟩
open Classical UniqueFactorizationMonoid in
theorem exists_ideal_pow_of_valuation_eq_pow {F : Type} [Field F] [NumberField F] {m e : ℕ} {ν : 𝓞 F} (n0 : ν ≠ 0) (h : ∀ v : HeightOneSpectrum (𝓞 F), (m : 𝓞 F) ∉ v.asIdeal → ∃ t, v.valuation F ν = t ^ e) : ∃ I, IsPrimeToPart m ν (I ^ e) := by
  have s0 : Ideal.span {ν} ≠ ⊥ := by simpa using n0
  obtain ⟨t, ht⟩ := ((normalizedFactors (Ideal.span {ν})).filter ((m : 𝓞 F) ∉ ·)).exists_smul_of_dvd_count (k := e) fun v o => by
    obtain ⟨a, b⟩ := Multiset.mem_filter.1 o
    have c := ((mem_normalizedFactors_iff_isMaximal_and_le s0).1 a).1
    obtain ⟨t, f⟩ := h ⟨v, c.isPrime, ringOfIntegers_ne_bot_of_isMaximal c⟩ b
    have f := congrArg WithZero.log f
    rw [valuation_of_algebraMap, intValuation_if_neg _ n0, WithZero.log_exp, WithZero.log_pow, Ideal.count_associates_factors_eq s0 c.isPrime (ringOfIntegers_ne_bot_of_isMaximal c)] at f
    rw [Multiset.count_filter, if_pos b]
    exact Int.natCast_dvd_natCast.1 (dvd_neg.1 ⟨_, f⟩)
  have k := congrArg Multiset.prod ((normalizedFactors (Ideal.span {ν})).filter_add_not ((m : 𝓞 F) ∉ ·))
  rw [Multiset.prod_add, Ideal.prod_normalizedFactors_eq_self s0] at k
  refine ⟨t.prod, ?_⟩
  rw [← Multiset.prod_nsmul, ← ht]
  obtain ⟨n, r⟩ := Multiset.prod_induction (fun J : Ideal (𝓞 F) => ∃ n, (m : 𝓞 F) ^ n ∈ J) ((normalizedFactors (Ideal.span {ν})).filter (¬ (m : 𝓞 F) ∉ ·)) (fun _ _ ⟨i, a⟩ ⟨j, b⟩ => ⟨i + j, pow_add (m : 𝓞 F) i j ▸ Ideal.mul_mem_mul a b⟩) ⟨0, by simp⟩
    fun v o => ⟨1, (pow_one (m : 𝓞 F)).symm ▸ not_not.1 (Multiset.mem_filter.1 o).2⟩
  refine ⟨idealCoprime_iff.2 ⟨left_ne_zero_of_mul (k ▸ s0), fun q a b c => ?_⟩, _, n, k.symm, r⟩
  obtain ⟨v, o, l⟩ := a.isPrime.multiset_prod_le.1 b
  obtain ⟨o, o'⟩ := Multiset.mem_filter.1 o
  exact o' ((((mem_normalizedFactors_iff_isMaximal_and_le s0).1 o).1.eq_of_le a.ne_top l).ge c)
theorem exists_ideal_pow_of_root_unramified_outside {F M : Type} (N : Type) [Field F] [NumberField F] [Field M] [Field N] [Algebra F M] [Algebra F N] [Algebra M N] [IsScalarTower F M N] [IsAlgClosure F N] [Normal F M] {m e : ℕ}
    (un : ∀ q : Ideal (𝓞 M), q.IsMaximal → (m : 𝓞 M) ∉ q → q.inertia (M ≃ₐ[F] M) = ⊥) {ν : 𝓞 F} (n0 : ν ≠ 0) {b : M} (hb : b ^ e = algebraMap F M ν) : ∃ I, IsPrimeToPart m ν (I ^ e) := exists_ideal_pow_of_valuation_eq_pow n0 fun v o => by
  have := v.isMaximal
  obtain ⟨q, hq, f⟩ := gal_over F N v.asIdeal
  obtain ⟨L, _, _, hL⟩ := exists_finite_galois_intermediateField_mem F N (algebraMap M N b)
  have : NumberField L := NumberField.of_module_finite F L
  have : IsAlgClosure L N := ⟨IsAlgClosure.isAlgClosed F, inferInstance⟩
  have := Algebra.IsAlgebraic.tower_top (K := F) M (A := N)
  obtain ⟨w, hw⟩ := exists_heightOneSpectrum_eq_comap L N q hq
  obtain rfl : w.under (𝓞 F) = v := HeightOneSpectrum.ext (by rw [← f]; ext x; exact Iff.of_eq (congrArg (algebraMap _ (𝓞 L) x ∈ ·) hw))
  refine exists_valuation_eq_pow_of_inertia_fixes_root F L w ⟨_, hL⟩ (fun g hg => ?_) (Subtype.ext ((map_pow (algebraMap M N) b e).symm.trans ((congrArg _ hb).trans (IsScalarTower.algebraMap_apply F M N _).symm)))
  rw [hw, ← thIS F N L q hq] at hg
  obtain ⟨g, hg, rfl⟩ := hg
  have : g.restrictNormal M = 1 := (un _ (CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := 𝓞 M) q) fun c => o (f.le (by simpa using c))).le fun x => by
    change algebraMap (𝓞 M) (𝓞 N) (_ - x) ∈ q
    rw [map_sub, show algebraMap (𝓞 M) (𝓞 N) (g.restrictNormal M • x) = g • algebraMap (𝓞 M) (𝓞 N) x from RingOfIntegers.ext (g.restrictNormal_commutes M x)]
    exact hg _
  exact Subtype.ext ((AlgEquiv.restrictNormal_commutes g L ⟨_, hL⟩).trans ((g.restrictNormal_commutes M b).symm.trans (by rw [this]; rfl)))
theorem inertia_smul_root_eq_self {R G : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Group G] [MulSemiringAction G R] {q : Ideal R} (hq : q.IsPrime) {e : ℕ} (e0 : e ≠ 0) (he : (e : R) ∉ q) {g : G} (hg : g ∈ q.inertia G)
    {b c : R} (b0 : b ≠ 0) (hc : c ∉ q) (gb : g • b ^ e = b ^ e) {S : Set R} (h1 : b ^ e ∈ Ideal.span S ^ e) (h2 : ∀ x ∈ S, g • (c * x) = c * x ∧ b ^ e ∣ (c * x) ^ e) : g • b = b := by
  obtain ⟨z, hz⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff e0).1 ((smul_pow' g b e).symm.trans gb).symm.dvd
  have z1 : z ^ e = 1 := mul_left_cancel₀ (pow_ne_zero e b0) (by rw [← mul_pow, ← hz, ← smul_pow', gb, mul_one])
  by_contra n
  have l : Ideal.span {c} * Ideal.span S ≤ Ideal.span {b} * q := by
    rw [Ideal.span_mul_span', Ideal.span_le]
    rintro _ ⟨c, rfl, x, o, rfl⟩
    obtain ⟨r, hr⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff e0).1 (h2 x o).2
    have := (h2 x o).1
    rw [hr, smul_mul', hz, mul_assoc] at this
    refine Ideal.mem_span_singleton_mul.2 ⟨r, (hq.mem_or_mem (x := z - 1) ?_).resolve_left fun s => n (by rw [hz, rootOfUnity_eq_of_sub_mem_prime hq e0 he z1 (one_pow e) s, mul_one]), hr.symm⟩
    exact Set.mem_of_eq_of_mem (by linear_combination mul_left_cancel₀ b0 this) (q.mul_mem_left (-z) (hg r))
  have l := Ideal.pow_right_mono l e
  rw [mul_pow, mul_pow, Ideal.span_singleton_pow, Ideal.span_singleton_pow] at l
  obtain ⟨y, y1, y2⟩ := Ideal.mem_span_singleton_mul.1 (l (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) h1))
  exact hc (hq.mem_of_pow_mem e (mul_left_cancel₀ (pow_ne_zero e b0) (y2.trans (mul_comm _ _)) ▸ Ideal.pow_le_self e0 y1))
end ProPGrothendieck.RestrictedRamification.B
