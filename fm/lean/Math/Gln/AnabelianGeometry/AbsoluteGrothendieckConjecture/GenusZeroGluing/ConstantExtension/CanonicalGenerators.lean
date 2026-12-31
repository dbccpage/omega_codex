import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.ConstantExtension.CanonicalGeneratorLemmas

namespace AbsoluteGrothendieck.GenusZeroProLGluing
open AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000

section
variable {K : Type} [Field K] [CharZero K] {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
  [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω]

omit [CharZero K] in
theorem isAlgebraic_of_isPrimitiveRoot {ζ : Ω} {M : ℕ} (hM : 0 < M) (hζ : IsPrimitiveRoot ζ M) : IsAlgebraic K ζ :=
  ⟨Polynomial.X ^ M - Polynomial.C 1, Polynomial.X_pow_sub_C_ne_zero hM 1, by simp [hζ.pow_eq_one]⟩

omit [CharZero K] in
theorem X_sub_ne_zero_of_isAlgebraic {a : Ω} (ha : IsAlgebraic K a) : algebraMap (RatFunc K) Ω RatFunc.X - a ≠ 0 := fun h => by
  apply transcendental_lineCoordinate K Ω
  show IsAlgebraic K (algebraMap (RatFunc K) Ω RatFunc.X)
  rw [sub_eq_zero.1 h]; exact ha

omit [CharZero K] in
theorem eq_one_of_fixes_roots {a : Ω} (ha : IsAlgebraic K a) {ζ : ℕ+ → Ω} (hζ : ∀ M : ℕ+, IsPrimitiveRoot (ζ M) (M : ℕ))
    {ν δ : Ω ≃ₐ[RatFunc K] Ω} (hνg : ν ∈ Geo K Ω)
    (hν : ∀ (M : ℕ+) (r : Ω), r ^ (M : ℕ) = algebraMap (RatFunc K) Ω RatFunc.X - a → ν r = ζ M * r)
    (hδ : ∀ (M : ℕ+) (r : Ω), r ^ (M : ℕ) = algebraMap (RatFunc K) Ω RatFunc.X - a → δ r = r)
    (hc : δ ∈ ClosedCyclicSubgroup₂ ν) : δ = 1 := by
  have := isAlgClosed_of_isAlgClosure_ratFunc K Ω
  have := IsAlgClosure.isAlgebraic (R := RatFunc K) (K := Ω)
  ext z
  rw [AlgEquiv.one_apply]
  obtain ⟨n, hn, hnz⟩ := exists_pow_apply_eq_self₂ ν z
  let M : ℕ+ := ⟨n, hn⟩
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap (RatFunc K) Ω RatFunc.X - a) hn
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at hr
    exact X_sub_ne_zero_of_isAlgebraic ha hr.symm
  have hrM : r ^ (M : ℕ) = algebraMap (RatFunc K) Ω RatFunc.X - a := hr
  have hζ0 : ζ M ≠ 0 := (hζ M).ne_zero M.ne_zero
  have hζf : ν (ζ M) = ζ M := hνg _ (isAlgebraic_of_isPrimitiveRoot M.pos (hζ M))
  have hpow := zpow_apply_eq_zpow_mul hζ0 hζf (hν M r hrM)
  have hopen : IsOpen {γ : Ω ≃ₐ[RatFunc K] Ω | γ z = δ z ∧ γ r = δ r} :=
    ((ge_ev_lc z).isOpen_fiber (δ z)).inter ((ge_ev_lc r).isOpen_fiber (δ r))
  have hcl : δ ∈ closure (Subgroup.zpowers ν : Set (Ω ≃ₐ[RatFunc K] Ω)) := by
    rw [← Subgroup.topologicalClosure_coe]; exact hc
  obtain ⟨γ, ⟨h1, h2⟩, hγ⟩ := mem_closure_iff.1 hcl _ hopen ⟨rfl, rfl⟩
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 hγ
  have h1' : ζ M ^ m = 1 := by
    rw [hpow, hδ M r hrM] at h2
    exact mul_right_cancel₀ hr0 (h2.trans (one_mul r).symm)
  obtain ⟨k, rfl⟩ := ((hζ M).zpow_eq_one_iff_dvd m).1 h1'
  have hst : ν ^ n ∈ MulAction.stabilizer (Ω ≃ₐ[RatFunc K] Ω) z := by
    rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]; exact hnz
  have hk := zpow_mem hst k
  rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def] at hk
  rw [← h1, zpow_mul, zpow_natCast]
  exact hk

end

theorem canonical_generators_exist_conj : Can_Cut := by
  intro K _ _ Ω _ _ _ _ _ ζ a hζ hc
  refine ⟨?_, ?_⟩
  · obtain ⟨O, hO⟩ := exists_place_over_point₃ (Ω := Ω) a
    obtain ⟨ν, h1, h2⟩ := ge_can K Ω O _ ζ hO hζ hc
    exact ⟨ν, O, hO, h1, h2⟩
  rintro ν ν' ⟨O, hO, hνI, hνr⟩ ⟨O', hO', hν'I, hν'r⟩
  obtain ⟨a1, ha1, hne, hpos, -⟩ := ge_at hO
  obtain ⟨a2, ha2, hne', hpos', -⟩ := ge_at hO'
  obtain rfl : a1 = a2 := (algebraMap (AA K Ω) Ω).injective (ha1.trans ha2.symm)
  have heq := congrArg Subtype.val (place_eq_of_ord_xm_pos hpos hpos')
  have := ge_gal (K := K) (Ω := Ω)
  obtain ⟨g, hg⟩ := FunctionFieldAdelesRiemannRoch.valuationSubring_conj_of_isGalois (L := RatFunc (AA K Ω)) O O' fun x => by
    rw [← ValuationSubring.mem_comap, ← ValuationSubring.mem_comap]
    exact Iff.of_eq (congrArg (x ∈ ·) heq)
  set G := iota K Ω g with hG
  have hGg : G ∈ Geo K Ω := ge_iota_geo g
  have hGz : ∀ z : Ω, G z = g z := fun z => rfl
  refine ⟨G, hGg, ?_⟩
  have hinv : ∀ z : Ω, G (G⁻¹ z) = z := fun z => by rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  have hμI : Ine K O' (G * ν * G⁻¹) := by
    refine ⟨(Geo K Ω).mul_mem ((Geo K Ω).mul_mem hGg hνI.1) ((Geo K Ω).inv_mem hGg), fun z => ?_⟩
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply]
    have e1 := hg (G⁻¹ z)
    rw [← hGz, hinv] at e1
    rw [← e1, hνI.2, hg, hGz]
  have hδI : Ine K O' (ν'⁻¹ * (G * ν * G⁻¹)) :=
    (placeInertiaSubgroup K O').mul_mem ((placeInertiaSubgroup K O').inv_mem hν'I) hμI
  have hδc := (canonical_generator_generates_inertia K Ω O' _ ν' ζ hO' hν'I hζ hν'r _).1 hδI
  have hAlg : IsAlgebraic K (algebraMap K Ω a) := isAlgebraic_algebraMap a
  have hδ1 := eq_one_of_fixes_roots hAlg hζ hν'I.1 hν'r (fun M r hr => by
    have hGi : G⁻¹ ∈ Geo K Ω := (Geo K Ω).inv_mem hGg
    have hr' : (G⁻¹ r) ^ (M : ℕ) = algebraMap (RatFunc K) Ω RatFunc.X - algebraMap K Ω a := by
      rw [← map_pow, hr, map_sub, AlgEquiv.commutes, hGi _ hAlg]
    have hζG : G (ζ M) = ζ M := hGg _ (isAlgebraic_of_isPrimitiveRoot M.pos (hζ M))
    apply ν'.injective
    rw [hν'r M r hr, AlgEquiv.mul_apply, ← AlgEquiv.mul_apply ν', mul_inv_cancel, AlgEquiv.one_apply,
      AlgEquiv.mul_apply, AlgEquiv.mul_apply, hνr M _ hr', map_mul, hζG, hinv]) hδc
  exact inv_mul_eq_one.1 hδ1

end
end AbsoluteGrothendieck.GenusZeroProLGluing
