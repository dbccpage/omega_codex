import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.ConstantExtension.CanonicalGenerators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.MarkAtInfinityStatements

namespace AbsoluteGrothendieck.GenusZeroProLGluing
open AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia
noncomputable section
set_option synthInstance.maxHeartbeats 200000

section
variable {K : Type} [Field K] [CharZero K] {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
  [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω]

omit [CharZero K] in
theorem co_fix {u : Ω} (ha : u ≠ 0) {ζ : ℕ+ → Ω} (hζ : ∀ M : ℕ+, IsPrimitiveRoot (ζ M) (M : ℕ))
    {ν δ : Ω ≃ₐ[RatFunc K] Ω} (hνg : ν ∈ Geo K Ω)
    (hν : ∀ (M : ℕ+) (r : Ω), r ^ (M : ℕ) = u → ν r = ζ M * r)
    (hδ : ∀ (M : ℕ+) (r : Ω), r ^ (M : ℕ) = u → δ r = r)
    (hc : δ ∈ ClosedCyclicSubgroup₂ ν) : δ = 1 := by
  have := isAlgClosed_of_isAlgClosure_ratFunc K Ω
  have := IsAlgClosure.isAlgebraic (R := RatFunc K) (K := Ω)
  ext z
  rw [AlgEquiv.one_apply]
  obtain ⟨n, hn, hnz⟩ := exists_pow_apply_eq_self₂ ν z
  let M : ℕ+ := ⟨n, hn⟩
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq u hn
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at hr
    exact ha hr.symm
  have hrM : r ^ (M : ℕ) = u := hr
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

theorem generators_at_infinity_conj : GeneratorsAtInfinityConjugate := by
  intro K _ _ Ω _ _ _ _ _ ζ hζ hc
  rintro ν ν' ⟨O, hK, hX, hνI, hνr⟩ ⟨O', hK', hX', hν'I, hν'r⟩
  obtain ⟨hne, -⟩ := ge_inf hK hX
  obtain ⟨hne', -⟩ := ge_inf hK' hX'
  have hpl : pl O hK hne = pl O' hK' hne' := by
    by_contra h
    have h1 := (FunctionFieldAdelesRiemannRoch.in_pole (ge_inf_neg hK hX hne)).2 _ (Ne.symm h)
    have h2 := ge_inf_neg hK' hX' hne'
    omega
  have heq := congrArg Subtype.val hpl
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
  have hδc := (canonical_generator_generates_inertia_at_infinity K Ω O' ν' ζ ⟨hK', hX'⟩ hν'I hζ hν'r _).1 hδI
  have hu : (algebraMap (RatFunc K) Ω RatFunc.X)⁻¹ ≠ 0 := inv_ne_zero fun h => hX (h ▸ O.zero_mem)
  have hδ1 := co_fix hu hζ hν'I.1 hν'r (fun M r hr => by
    have hr' : (G⁻¹ r) ^ (M : ℕ) = (algebraMap (RatFunc K) Ω RatFunc.X)⁻¹ := by
      rw [← map_pow, hr, map_inv₀, AlgEquiv.commutes]
    have hζG : G (ζ M) = ζ M := hGg _ (isAlgebraic_of_isPrimitiveRoot M.pos (hζ M))
    apply ν'.injective
    rw [hν'r M r hr, AlgEquiv.mul_apply, ← AlgEquiv.mul_apply ν', mul_inv_cancel, AlgEquiv.one_apply,
      AlgEquiv.mul_apply, AlgEquiv.mul_apply, hνr M _ hr', map_mul, hζG, hinv]) hδc
  exact inv_mul_eq_one.1 hδ1

end
end AbsoluteGrothendieck.GenusZeroProLGluing
