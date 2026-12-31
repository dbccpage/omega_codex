import Gln.AnabelianGeometry.ReciprocityLaw.LFunctions.Statements
import Gln.AnabelianGeometry.ReciprocityLaw.LocalToGlobal
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Basic
import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.InductionPlaces
import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.InductionTraces
import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.Pure
import Gln.AnabelianGeometry.ReciprocityLaw.GoodReduction.HomologyCyclotomic

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LFunctions
open NumberField Filter Matrix

namespace Constants
variable {K : Type} [Field K] [NumberField K] {ℓ N : ℕ} [Fact ℓ.Prime]

theorem exists_layer {X : Extension K} (hX : X.IsHyperbolic) {Y : X.Level} (V : Y.Layer ℓ)
    (U : OpenSubgroup (GaloisGroup Y.L)) :
    ∃ (Y' : X.Level) (V' : Y'.Layer ℓ) (_ : Algebra Y.L Y'.L)
      (τ : AlgebraicClosure Y'.L ≃ₐ[Y.L] AlgebraicClosure Y.L), ∀ σ' : GaloisGroup Y'.L, ∃ σ ∈ U,
      (∀ x, τ (σ' x) = σ (τ x)) ∧ (V'.ρ σ').val.charpoly = (V.ρ σ).val.charpoly := by
  obtain ⟨Y', hY'⟩ := X.exists_level ⟨(U.toSubgroup.comap Y.proj).map Y.inclusion,
    Y.R.isOpen.isOpenMap_subtype_val _ (U.isOpen.preimage Y.continuous_proj)⟩
  have mem (x : X.E) : x ∈ Y'.R ↔ ∃ h : x ∈ Y.R, Y.proj ⟨x, h⟩ ∈ U := by
    rw [hY']
    exact ⟨by rintro ⟨r, hr, rfl⟩; exact ⟨r.2, hr⟩, fun ⟨h, hU⟩ => ⟨⟨x, h⟩, hU, rfl⟩⟩
  have le : Y'.R ≤ Y.R := fun x hx => ((mem x).1 hx).1
  have geom : Y'.geom = Y.geom := by
    refine le_antisymm (fun x hx => ⟨le hx.1, hx.2⟩) fun x hx => ⟨(mem x).2 ⟨hx.1, ?_⟩, hx.2⟩
    exact Y.proj.ker_le_comap U.toSubgroup ((Y.mem_ker_proj ⟨x, hx.1⟩).2 hx.2)
  obtain ⟨V'⟩ := hX.nonempty_layer Y' ℓ
  obtain ⟨_, τ, -, -, hτ⟩ := Extension.Level.exists_algebra le
  obtain ⟨q, hs, hi, -, hq⟩ := V.exists_surjection V' le
  refine ⟨Y', V', inferInstance, τ, Y'.surjective.forall.2 fun r =>
    ⟨Y.proj ⟨r, le r.2⟩, ((mem r).1 r.2).2, hτ r, ?_⟩⟩
  let e := LinearEquiv.ofBijective q ⟨hi geom, hs⟩
  have : e.conj (V'.ρ (Y'.proj r)).val.mulVecLin = (V.ρ (Y.proj ⟨r, le r.2⟩)).val.mulVecLin :=
    LinearMap.ext fun v => (hq r (e.symm v)).trans (congrArg _ (e.apply_symm_apply v))
  rw [← charpoly_mulVecLin, ← e.charpoly_conj, this, charpoly_mulVecLin]

variable {L : Type} [Field L] [NumberField L] [Algebra K L]
  (τ : AlgebraicClosure L ≃ₐ[K] AlgebraicClosure K)

theorem exists_isFrobenius_pow {w : Place L} {σ' : GaloisGroup L} {σ : GaloisGroup K}
    (hσ' : IsFrobenius w σ') (hσ : ∀ x, τ (σ' x) = σ (τ x)) :
    ∃ (φ : GaloisGroup K) (d : ℕ), IsFrobenius (w.under (𝓞 K)) φ ∧
      (w.under (𝓞 K)).asIdeal.absNorm ^ d = w.asIdeal.absNorm ∧
      IsInertia (w.under (𝓞 K)) (σ * (φ ^ d)⁻¹) := by
  obtain ⟨𝔔, _, h𝔔, h⟩ := hσ'
  let j := RingOfIntegers.mapRingHom τ.symm.toRingEquiv.toRingHom
  have : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := ⟨rfl⟩
  have h𝔓 : (𝔔.comap j).LiesOver (w.under (𝓞 K)).asIdeal := by
    refine ⟨Ideal.ext fun x => (Ideal.mem_of_liesOver 𝔔 w.asIdeal (algebraMap _ _ x)).trans ?_⟩
    exact iff_of_eq (congrArg (· ∈ 𝔔) (RingOfIntegers.ext (τ.symm.commutes x).symm))
  have frobenius (x) : σ • x - x ^ w.asIdeal.absNorm ∈ 𝔔.comap j := by
    have : j (σ • x) = σ' • j x := RingOfIntegers.ext
      (τ.symm_apply_eq.2 ((hσ (τ.symm x)).trans (congrArg σ (τ.apply_symm_apply x))).symm)
    rw [Ideal.mem_comap, map_sub, map_pow, this]
    exact h _
  obtain ⟨φ, hφ⟩ := Galois.exists_frobenius_of_liesOver (w.under (𝓞 K)) (𝔔.comap j)
  obtain ⟨d, hd⟩ : ∃ d, (w.under (𝓞 K)).asIdeal.absNorm ^ d = w.asIdeal.absNorm :=
    ⟨_, Ideal.absNorm_pow_inertiaDeg _ w.asIdeal⟩
  refine ⟨φ, d, ⟨_, inferInstance, h𝔓, hφ⟩, hd, _, inferInstance, h𝔓, fun x => ?_⟩
  simpa only [hd, smul_inv_smul, mul_smul, sub_sub_sub_cancel_right] using
    sub_mem (frobenius ((φ ^ d)⁻¹ • x)) (Galois.InductionPlaces.pow_smul_sub_mem hφ d ((φ ^ d)⁻¹ • x))

omit [NumberField K] in
variable (K L) in
theorem tendsto_under : Tendsto (fun w : Place L => w.under (𝓞 K)) cofinite cofinite := by
  refine .cofinite_of_finite_preimage_singleton fun v => ?_
  refine (Ideal.finite_factors (Ideal.map_ne_bot_of_ne_bot (S := 𝓞 L) v.ne_bot)).subset ?_
  rintro w rfl
  exact Ideal.dvd_iff_le.2 Ideal.map_comap_le

theorem eventually_norm_eq (weil : Galois.AbelianIffWeil) {t : AbelianCuspForms.Rep K ℓ N}
    (ht : Galois.IsAbelianRep t) (ι : PadicAlgCl ℓ →+* ℂ) :
    ∀ᶠ w : Place L in cofinite, ∀ (σ' : GaloisGroup L) (σ : GaloisGroup K), IsFrobenius w σ' →
      (∀ x, τ (σ' x) = σ (τ x)) →
      ∀ α ∈ (t σ).val.charpoly.roots, ‖ι α‖ = √(w.asIdeal.absNorm : ℝ) := by
  obtain ⟨s, -, hs, hw⟩ := (weil K ℓ N t).1.1 ht
  filter_upwards [(tendsto_under K L).eventually (Galois.Pure.eventually_pure hw)]
    with w ⟨hI, hF⟩ σ' σ hσ' hσ
  obtain ⟨φ, d, hφ, hd, h⟩ := exists_isFrobenius_pow τ hσ' hσ
  have : s σ = s φ ^ d := by simpa only [map_mul, map_inv, map_pow, mul_inv_eq_one] using hI _ h
  rw [← hs, this, Units.val_pow_eq_pow_val, Galois.InductionTraces.roots_charpoly_pow,
    Multiset.forall_mem_map_iff]
  intro α hα
  rw [map_pow, norm_pow, (hF φ hφ α hα).2, eq_comm,
    Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), pow_right_comm,
    Real.sq_sqrt (by positivity), ← hd, Nat.cast_pow]

end Constants

open Polynomial in
theorem zetaFactorOfCyclotomic (weil : Galois.AbelianIffWeil) : ZetaFactorOfCyclotomic := by
  rintro K _ _ E p _ hE Y V ι ⟨U, a, b, r, n, t, hb, ht, hU⟩
  obtain ⟨Y', V', _, τ, hτ⟩ := Constants.exists_layer hE V U
  refine ⟨Y', V', b, hb, ?_⟩
  filter_upwards [eventually_natCast_notMem Y'.L p,
    eventually_all.2 fun i => Constants.eventually_norm_eq τ weil (ht i) ι.toRingHom]
    with w hp pure σ' hσ'
  obtain ⟨σ, hσU, hσ, hV⟩ := hτ σ'
  have h := hU σ hσU
  rw [Reduction.Homology.cyclotomicCharacter_eq (θ := τ.toRingEquiv.toRingHom) hp
    (s := σ.toRingEquiv) hσ (.refl σ') hσ', PadicInt.coe_natCast, map_natCast, matrixOver,
    charpoly_map, ← hV, ← charpoly_map, mul_comm (_ ^ a), mul_assoc, ← C_1] at h
  have h₀ := h ▸ (charpoly_monic _).ne_zero
  have h₁ := right_ne_zero_of_mul h₀
  refine ⟨((X - C 1) ^ a * ∏ i, (t i σ).val.charpoly).roots.map ι.toRingHom, ?_, ?_⟩
  · rw [(IsAlgClosed.splits _).roots_map, matrixOver, h, roots_mul h₀, roots_pow, roots_X_sub_C,
      Multiset.nsmul_singleton, Multiset.map_add, Multiset.map_replicate, map_natCast]
  rw [Multiset.forall_mem_map_iff, roots_mul h₁, roots_pow, roots_X_sub_C, Multiset.nsmul_singleton,
    roots_prod _ _ (right_ne_zero_of_mul h₁)]
  intro α hα
  obtain hα | hα := Multiset.mem_add.1 hα
  · rw [Multiset.eq_of_mem_replicate hα, map_one, norm_one, Real.one_le_sqrt, Nat.one_le_cast]
    exact (NumberField.HeightOneSpectrum.one_lt_absNorm w).le
  · obtain ⟨i, -, hi⟩ := Multiset.mem_bind.1 hα
    exact (pure i σ' σ hσ' hσ α hi).le

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LFunctions
