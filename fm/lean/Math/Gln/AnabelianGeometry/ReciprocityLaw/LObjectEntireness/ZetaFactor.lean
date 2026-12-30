import Gln.AnabelianGeometry.ReciprocityLaw.LFunctions.Constants

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObjectEntireness
open NumberField Filter Matrix LFunctions

variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]

theorem exists_layer_le {X : Extension K} (hX : X.IsHyperbolic) {Y : X.Level} (V : Y.Layer p)
    (U : OpenSubgroup (GaloisGroup Y.L)) :
    ∃ (Y' : X.Level) (V' : Y'.Layer p) (_ : Algebra Y.L Y'.L)
      (τ : AlgebraicClosure Y'.L ≃ₐ[Y.L] AlgebraicClosure Y.L), Y'.R ≤ Y.R ∧
      ∀ σ' : GaloisGroup Y'.L, ∃ σ ∈ U,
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
  obtain ⟨V'⟩ := hX.nonempty_layer Y' p
  obtain ⟨_, τ, -, -, hτ⟩ := Extension.Level.exists_algebra le
  obtain ⟨q, hs, hi, -, hq⟩ := V.exists_surjection V' le
  refine ⟨Y', V', inferInstance, τ, le, Y'.surjective.forall.2 fun r =>
    ⟨Y.proj ⟨r, le r.2⟩, ((mem r).1 r.2).2, hτ r, ?_⟩⟩
  let e := LinearEquiv.ofBijective q ⟨hi geom, hs⟩
  have : e.conj (V'.ρ (Y'.proj r)).val.mulVecLin = (V.ρ (Y.proj ⟨r, le r.2⟩)).val.mulVecLin :=
    LinearMap.ext fun v => (hq r (e.symm v)).trans (congrArg _ (e.apply_symm_apply v))
  rw [← charpoly_mulVecLin, ← e.charpoly_conj, this, charpoly_mulVecLin]

open Polynomial in
theorem exists_hasZetaFactor (weil : Galois.AbelianIffWeil) {E : Extension K} (hE : E.IsHyperbolic)
    {Y : E.Level} {V : Y.Layer p} (cyclotomic : HasCyclotomicPart V.ρ) (ι : PadicAlgCl p ≃+* ℂ) :
    ∃ (Y' : E.Level) (V' : Y'.Layer p), Y'.R ≤ Y.R ∧ HasZetaFactor V'.ρ ι := by
  obtain ⟨U, a, b, r, n, t, hb, ht, hU⟩ := cyclotomic
  obtain ⟨Y', V', _, τ, le, hτ⟩ := exists_layer_le hE V U
  refine ⟨Y', V', le, b, hb, ?_⟩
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

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObjectEntireness
