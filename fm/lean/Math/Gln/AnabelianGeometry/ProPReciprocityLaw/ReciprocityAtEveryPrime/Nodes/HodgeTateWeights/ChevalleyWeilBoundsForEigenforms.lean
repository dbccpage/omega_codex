import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Nodes.HodgeTateWeights.DeckGroupAction
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Nodes.HodgeTateWeights.DifferentialsAndHodgeTateMap

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes
open Module Forms.Rigidity Forms.Rigidity.MochizukiProPIsomorphism

namespace BothWeights
variable {k F L G : Type} [Field k] [Field F] [Field L] [Algebra k F] [Algebra k L] [Group G] [Algebra F L]
  [IsScalarTower k F L] {ρ : G →* L ≃ₐ[k] L} {ψ : G →* kˣ}

theorem finrank_eq_and_exists_generator [FiniteDimensional F L]
    (fixed : ∀ y, (∃ u, algebraMap F L u = y) ↔ ∀ γ, ρ γ y = y) (hψ : ρ.ker ≤ ψ.ker) :
    finrank F L = ρ.ker.index ∧ ∃ z : L, z ≠ 0 ∧ ∀ γ, ρ γ z = (ψ γ : k) • z := by
  have : IsGaloisGroup ρ.range F L := by
    refine ⟨inferInstance, ⟨?_⟩, ⟨fun y hy => (fixed y).2 fun γ => hy (ρ.rangeRestrict γ)⟩⟩
    rintro ⟨_, γ, rfl⟩ u y
    simp [Algebra.smul_def, Subgroup.smul_def, (fixed _).1 ⟨u, rfl⟩]
  have := IsGaloisGroup.finite ρ.range F L
  have := IsGaloisGroup.isGalois ρ.range F L
  let e := IsGaloisGroup.mulEquivAlgEquiv ρ.range F L
  obtain ⟨χ, hχ⟩ : ∃ χ : ρ.range →* kˣ, ∀ γ, χ (ρ.rangeRestrict γ) = ψ γ :=
    ⟨ρ.rangeRestrict.liftOfSurjective ρ.rangeRestrict_surjective ⟨ψ, by simpa⟩, by simp⟩
  obtain ⟨z, z0, hz⟩ := Forms.Rigidity.exists_coboundary (fun σ : Gal(L/F) => (algebraMap k L (χ (e.symm σ)))⁻¹)
    (by simp [IsScalarTower.algebraMap_apply k F L]) (by simp)
  refine ⟨by rw [Subgroup.index_ker, IsGaloisGroup.card_eq_finrank ρ.range F L], z, z0, fun γ => ?_⟩
  have := hz (e (ρ.rangeRestrict γ))
  rwa [e.symm_apply_apply, hχ, mul_inv_eq_iff_eq_mul₀ (by simp), mul_comm, ← Algebra.smul_def] at this

variable [IsAlgClosed k] [CharZero k] [IsFunctionField k F] [IsFunctionField k L]

theorem exists_divisor_holomorphic_kummer_generator {x f : F} (hx : Transcendental k x) {z : L} {N : ℕ} (hN : 0 < N) (hf : algebraMap F L f = z ^ N) :
    ∃ E : Divisor k F, 2 * genus k F - 2 ≤ E.degree ∧ finrank F L * E.degree ≤ 2 * genus k L - 2 ∧ ∀ u ≠ 0,
      u ∈ sections E ↔ ∀ w : Place k L, 0 ≤ w.ord (algebraMap F L u) + w.ord z + canonicalDivisor k (algebraMap F L x) w := by
  let φ := IsScalarTower.toAlgHom k F L
  have pos : (0 : ℤ) < N := by omega
  obtain ⟨R, hR⟩ : ∃ R : Divisor k F, ∀ v, R v = -v.ord f / N :=
    ⟨(principalDivisor k f).mapRange (fun a => -a / N) (by simp), by simp⟩
  have key (w : Place k L) (m : ℤ) : 0 ≤ m + (canonicalDivisor k x - R) (w.comap φ) ↔
      0 ≤ w.ramificationIndex φ * m + w.ord z + canonicalDivisor k (φ x) w := by
    have ord := w.ord_map φ f
    rw [show φ f = _ from hf, w.ord_pow] at ord
    rw [Finsupp.sub_apply, ← add_sub_assoc, sub_nonneg, hR, ← Int.lt_add_one_iff, Int.ediv_lt_iff_lt_mul pos,
      ← Int.mul_lt_mul_left (Int.natCast_pos.2 (w.ramificationIndex_pos φ)), ← Int.lt_add_one_iff (a := 0),
      add_assoc _ _ 1 (G := ℤ), add_assoc _ _ 1 (G := ℤ), canonicalDivisor_map φ hx, ← Int.mul_lt_mul_left pos (b := 0)]
    constructor <;> intro <;> linarith
  refine ⟨canonicalDivisor k x - R, ?_, ?_, fun u u0 => ?_⟩
  · have := Divisor.degree_nonneg (D := -principalDivisor k f - N • R) fun v => by
      simpa [hR] using Int.mul_ediv_self_le (x := -v.ord f) pos.ne'
    rw [map_sub, map_neg, map_nsmul, degree_principalDivisor, nsmul_eq_mul] at this
    rw [map_sub, degree_canonicalDivisor hx]
    nlinarith
  · have := Divisor.degree_nonneg
      (D := principalDivisor k z + canonicalDivisor k (φ x) - Divisor.pullback φ (canonicalDivisor k x - R)) fun w => by
        rw [Finsupp.sub_apply, Finsupp.add_apply, Divisor.pullback_apply, principalDivisor_apply, Finsupp.zero_apply]
        linarith [(key w _).1 (neg_add_cancel _).ge]
    rwa [map_sub, map_add, degree_principalDivisor, Divisor.degree_pullback, zero_add, sub_nonneg,
      degree_canonicalDivisor (x := φ x) ((transcendental_algebraMap_iff (algebraMap F L).injective).2 hx)] at this
  rw [mem_sections, or_iff_right u0, (Place.comap_surjective φ).forall]
  exact forall_congr' fun w => by rw [key, ← w.ord_map]; rfl

theorem finrank_eigenforms {t r : L} (pencil : IsCanonicalPencil k t r) (hg : 2 ≤ genus k F)
    (fixed : ∀ y, (∃ u, algebraMap F L u = y) ↔ ∀ γ, ρ γ y = y) (hψ : ρ.ker ≤ ψ.ker) {n : ℕ}
    (hn : 2 * genus k L ≤ n * ρ.ker.index + 1) : finrank k (eigenforms t r ρ ψ) ∈ Set.Ioo 0 n := by
  have := IsFunctionField.finiteDimensional k F L
  have := IsParameter.of_transcendental pencil.transcendental
  obtain ⟨degree, z, z0, hz⟩ := finrank_eq_and_exists_generator fixed hψ
  obtain ⟨f, hf⟩ := (fixed (z ^ finrank F L)).2 fun γ => by
    rw [map_pow, hz, smul_pow, ← Units.val_pow_eq_pow_val, ← map_pow, degree, hψ (ρ.ker.pow_index_mem γ), Units.val_one, one_smul]
  obtain ⟨x, hx, -⟩ := IsFunctionField.exists_transcendental (k := k) (F := F)
  obtain ⟨E, lower, upper, mem⟩ := exists_divisor_holomorphic_kummer_generator hx finrank_pos hf
  have hx' := (transcendental_algebraMap_iff (algebraMap F L).injective).2 hx
  have d0 := (derivative_ne_zero_iff pencil.transcendental).2 hx'
  have r0 := pencil.ne_zero
  obtain ⟨ω, hω⟩ : ∃ ω, ω = z * r * derivative k t (algebraMap F L x) := ⟨_, rfl⟩
  have ω0 : ω ≠ 0 := by simp [hω, z0, r0, d0]
  have action (γ y) : differentialFormAction t r (ρ γ) (y * ω) = (ψ γ : k) • (ρ γ y * ω) := by
    have map : ρ γ _ = derivative k (ρ γ t) (ρ γ _) := map_derivative (ρ γ).toAlgHom t (algebraMap F L x)
    have := (map_ne_zero (ρ γ)).2 r0
    simp only [differentialFormAction_apply, hω, map_mul, map, hz, (fixed _).1 ⟨x, rfl⟩, Algebra.smul_def]
    rw [← derivative_mul_derivative (x := ρ γ t)
      (mt (isAlgebraic_algHom_iff (ρ γ).toAlgHom (ρ γ).injective).1 pencil.transcendental) t (algebraMap F L x)]
    field_simp
  have holomorphic (u : F) : algebraMap F L u * ω ∈ polar k t ↔ u ∈ sections E := by
    obtain rfl | u0 := eq_or_ne u 0
    · simp
    rw [mem u u0, polar_eq_sections, mem_sections, or_iff_right (by simp [u0, ω0])]
    refine forall_congr' fun w => ?_
    rw [w.ord_mul (by simpa) ω0, hω, w.ord_mul (mul_ne_zero z0 r0) d0, w.ord_mul z0 r0,
      canonicalDivisor_eq pencil.transcendental hx', pencil.divisor_eq]
    simp only [Finsupp.add_apply, principalDivisor_apply]
    omega
  let φ : F →ₗ[k] L := .mulRight k ω ∘ₗ (IsScalarTower.toAlgHom k F L).toLinearMap
  have eq : eigenforms t r ρ ψ = (sections E).map φ := by
    ext y
    obtain ⟨y, rfl⟩ := mul_right_surjective₀ ω0 y
    simp only [mem_eigenforms, action, smul_right_inj (Units.ne_zero (ψ _)), mul_left_inj' ω0, ← fixed]
    exact ⟨fun ⟨h, u, e⟩ => ⟨u, (holomorphic u).1 (e ▸ h), e ▸ rfl⟩,
      fun ⟨u, h, e⟩ => ⟨e ▸ (holomorphic u).2 h, u, mul_right_cancel₀ ω0 e⟩⟩
  rw [eq, ← ((sections E).equivMapOfInjective φ ((mul_left_injective₀ ω0).comp (algebraMap F L).injective)).finrank_eq]
  obtain ⟨v⟩ : Nonempty (Place k F) := inferInstance
  have rank := finrank_sections_of_lt (D := E + .single v 1)
  rw [map_add, Finsupp.degree_single] at rank
  have := Submodule.finrank_mono (sections_mono (le_add_of_nonneg_right (a := E) (Finsupp.single_nonneg (i := v).2 zero_le_one)))
  have := riemannRoch hx E
  have : E.degree < n := lt_of_mul_lt_mul_left (by rw [← degree] at hn; linarith) (Int.natCast_nonneg (finrank F L))
  constructor <;> omega

end BothWeights

open BothWeights in
theorem PuncturedCurve.Filling.finrank_eigenforms [RiemannExistence] {p g g' : ℕ} [Fact p.Prime] {D J : Type} [Group D]
    [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] {z : J → D} {C : PuncturedCurve p z}
    {U U' : OpenNormalSubgroup D} (A : C.Filling U') (A₀ : C.Filling U) (le : U' ≤ U) (hg : 2 ≤ g)
    (h₀ : IsProSurfaceGroup p g A₀.Q) (h : IsProSurfaceGroup p g' A.Q) {t r : A.Y.F}
    (pencil : IsCanonicalPencil (PadicAlgCl p) t r) (ψ : Character p U.toSubgroup)
    (hψ : U'.toSubgroup.subgroupOf U.toSubgroup ≤ ψ.ker) {n : ℕ} (hn : 2 * g' ≤ n * U'.toSubgroup.relIndex U.toSubgroup + 1) :
    finrank (PadicAlgCl p) (eigenforms t r (A.deck.comp U.toSubgroup.subtype) ψ) ∈ Set.Ioo 0 n := by
  let ι := A.embed.comp A.Y.F.val
  obtain ⟨φ, hφ⟩ : ∃ φ : A₀.Y.F →ₐ[PadicAlgCl p] A.Y.F, ∀ y, A.embed (φ y) = A₀.embed y :=
    ⟨(AlgEquiv.ofInjectiveField ι).symm.toAlgHom.comp <| (A₀.embed.comp A₀.Y.F.val).codRestrict _ fun y =>
      A.exists_embed_coe_iff.2 fun x => A₀.exists_embed_coe_iff.1 ⟨y, rfl⟩ ⟨x, le x.2⟩,
      fun y => congrArg Subtype.val ((AlgEquiv.ofInjectiveField ι).apply_symm_apply _)⟩
  let _ := φ.toAlgebra
  have := IsScalarTower.of_algHom φ
  have ker : (A.deck.comp U.toSubgroup.subtype).ker = U'.toSubgroup.subgroupOf U.toSubgroup := congrArg (Subgroup.comap _) A.ker_deck
  refine BothWeights.finrank_eigenforms (F := A₀.Y.F) pencil (hg.trans (A₀.Y.genus_eq h₀).ge) (fun y => ?_) (ker.trans_le hψ)
    (by rwa [ker, A.Y.genus_eq h])
  refine Iff.trans (exists_congr fun u => ?_) (A₀.exists_embed_coe_iff.trans (forall_congr' fun _ => A.deck_eq_iff.symm))
  exact hφ u ▸ ι.injective.eq_iff.symm

end MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes
