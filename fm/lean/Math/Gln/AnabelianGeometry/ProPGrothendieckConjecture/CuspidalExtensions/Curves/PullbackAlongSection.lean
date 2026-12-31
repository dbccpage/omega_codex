import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Extensions.Descent
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Pairing.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.CuspidalInertia.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Filtration.Part01

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative NumberField ProPGrothendieck.MeasureValuedCocycles
section
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {B F E B' P E' P₁ E₁ B₂ P₂ E₂ : Type} [Group B] [TopologicalSpace B] [Group F] [TopologicalSpace F]
  [Group E] [TopologicalSpace E] [Group B'] [TopologicalSpace B'] [Group P] [TopologicalSpace P] [Group E'] [TopologicalSpace E']
  [Group P₁] [TopologicalSpace P₁] [Group E₁] [TopologicalSpace E₁]
  [Group B₂] [TopologicalSpace B₂] [Group P₂] [TopologicalSpace P₂] [Group E₂] [TopologicalSpace E₂]
  {χ : B →* ℤ_[p]ˣ} {M : Mx χ g n F E} {r r₁ : B' →* E} {r₂ : B₂ →* E}
theorem addedCuspEquivariant_trans_symm {A : AddedCusp M r P E'} {A₁ : AddedCusp M r₁ P₁ E₁} {A₂ : AddedCusp M r₂ P₂ E₂} {i : B' → B₂} {J : Subgroup B'}
    {α : P ≃ₜ* P₂} {β : P₁ ≃ₜ* P₂} (h : IsAddedCuspEquivariantIso A A₂ i J α) (h' : IsAddedCuspEquivariantIso A₁ A₂ i ⊤ β) : IsAddedCuspEquivariantIso A A₁ id J (α.trans β.symm) := by
  obtain ⟨a1, a2, ⟨q, a3, a4⟩, a5⟩ := h
  obtain ⟨b1, b2, ⟨q', b3, b4⟩, b5⟩ := h'
  have b0 : ∀ q, A₁.φ (β.symm q) = A₂.φ q := fun q => by rw [← b1, β.apply_symm_apply]
  refine ⟨fun q => (b0 _).trans (a1 q), fun k => ?_, ⟨β.symm (q * q'⁻¹), ?_, ?_⟩, fun e he => ?_⟩
  · have := β.symm.toMulEquiv.toMonoidHom.map_isConj ((b2 k).symm.trans (a2 k))
    change IsConj (β.symm (β _)) _ at this
    rwa [β.symm_apply_apply] at this
  · rw [b0, map_mul, map_inv, a3, b3, mul_inv_cancel]
  · change β.symm (α _) = _
    apply β.injective
    rw [map_mul, map_mul, map_inv, β.apply_symm_apply, β.apply_symm_apply, a4, b4]; group
  · obtain ⟨e', c1, c2, c3⟩ := a5 e he
    obtain ⟨d, hd⟩ := A₁.N.surj (A.N.π e)
    obtain ⟨e'', d1, d2, d3⟩ := b5 d trivial
    obtain ⟨y, hy⟩ := (A₂.N.ex (e' * e''⁻¹)).1 (by rw [map_mul, map_inv, c1, d1, hd, mul_inv_cancel])
    obtain rfl := eq_mul_inv_iff_mul_eq.1 hy
    refine ⟨A₁.N.j (β.symm y) * d, by rw [map_mul, Mx_proj_comp_j, one_mul, hd]; rfl, by rw [← c2, map_mul, map_mul, A₁.fj, A₂.fj, b0, d2], fun s t h => ?_⟩
    obtain ⟨u, hu⟩ := Mx_exists_j_eq_conj A₁.N d (β.symm (α s))
    have e1 := d3 _ _ hu.symm
    rw [β.apply_symm_apply] at e1
    have e2 : α t = y * β u * y⁻¹ := A₂.N.inj (by rw [← c3 s t h, map_mul, map_mul, map_inv, ← e1]; group)
    change _ * A₁.N.j (β.symm (α s)) * _ = A₁.N.j (β.symm (α t))
    rw [e2, map_mul β.symm, map_mul β.symm, map_inv β.symm, β.symm_apply_apply, map_mul, map_mul, map_inv, hu]; group
end
theorem pullback_along_section_of_FD_SG_UB_CU : PullbackSectionLemma1 → ExtensionSectionLemma → AddedCuspUniqueness → HyperbolicSurfaceCuspLemma → CurveIsPullbackOfMovingCusp := by
  intro fd sg ub cu p _ g n B F E _ _ _ _ _ _ _ _ _ χ M P E' _ _ _ _ _ _ r A K Ω _ _ _ _ _ ρ hn hc hs hχ hr rs hL
  subst hχ
  have cc : Continuous ((cy p K Ω).comp ρ) := (cyclotomicCharacter.continuous p K Ω).comp hc
  have := isProfiniteGroup_galoisGroup K Ω
  have := gal_int K Ω
  refine ⟨fun v hv hp => ?_, fun P' E'' _ _ _ _ _ _ U => ?_⟩
  · obtain ⟨w, J, h1, h2, h3, C, i, h4, h5⟩ := hL v hv hp
    refine ⟨w, J, h1, h2, h3, C, _, fd p g n B F E _ M P E' r A C i hn rs h4, Subgroup.ext fun z => ⟨?_, fun hz => ?_⟩⟩
    · rintro ⟨γ, rfl⟩
      change M.π (A.f (i γ)) ∈ J.comap ρ
      rw [A.base, rs]
      exact h5.le ⟨γ, rfl⟩
    · obtain ⟨e, he⟩ := A.N.surj (M.π z)
      obtain ⟨q, hq⟩ := (M.ex (z * (A.f e)⁻¹)).1 (by rw [map_mul, map_inv, A.base, rs, he, mul_inv_cancel])
      obtain ⟨q, rfl⟩ := A.onto q
      obtain ⟨γ, hγ⟩ : A.N.j q * e ∈ i.range := h5.ge (by
        change A.N.π _ ∈ J.comap ρ
        rw [map_mul, Mx_proj_comp_j, one_mul, he]; exact hz)
      exact ⟨γ, by change A.f (i γ) = z; rw [hγ, map_mul, A.fj, hq, inv_mul_cancel_right]⟩
  obtain ⟨D, _, _, _, A', hA⟩ : ∃ (D : Type) (_ : Group D) (_ : TopologicalSpace D) (_ : Pf D) (A' : AddedCusp M r P' D), IsAddedCuspEquivariantIso A' U r ⊤ (.refl P') :=
    pairing_PK_holds p g n B F E E P' E'' _ M _ U B r hr
  have key : ∀ w : {w : Ideal (𝓞 Ω) // w.IsMaximal ∧ (p : 𝓞 Ω) ∈ w}, ∃ J : Subgroup (Ω ≃ₐ[K] Ω),
      J.relIndex (w.1.inertia (Ω ≃ₐ[K] Ω)) ≠ 0 ∧ ∃ α, IsAddedCuspEquivariantIso A A' id (J.comap ρ) α := by
    rintro ⟨w, hw, hp⟩
    obtain ⟨w', J, hw', e, hJ, hD⟩ := hL (w.comap (algebraMap (𝓞 K) (𝓞 Ω))) (CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal w)
      (by simpa [Ideal.mem_comap] using hp)
    have hp' : (p : 𝓞 Ω) ∈ w' := by
      have : (p : 𝓞 K) ∈ w'.comap (algebraMap (𝓞 K) (𝓞 Ω)) := by rw [e]; simpa [Ideal.mem_comap] using hp
      simpa [Ideal.mem_comap] using this
    obtain ⟨y, hy, hi⟩ := ProPGrothendieck.MeasureValuedCocycles.places_lemma_two_holds p K Ω w' hw' hp'
    obtain ⟨a, ha, -, h1⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero hJ hy
    obtain ⟨z, hz⟩ := hs (y ^ a)
    obtain ⟨α, hα⟩ := sg p g n B F E _ M P E' r A P' E'' U _ hn cc rs ⟨z, by rw [Subgroup.mem_comap, hz]; exact h1.1, fun h => hi (by
      rw [MonoidHom.comp_apply, hz, map_pow] at h
      exact h.of_pow ha.ne')⟩ hD
    obtain ⟨x, rfl⟩ := gal_trans K Ω w' w e
    obtain ⟨x, rfl⟩ := hs x
    obtain ⟨β, b1, b2, b3, b4⟩ := exists_iso_for_conj_subgroup A A' cu hn _ _ (addedCuspEquivariant_trans_symm hα hA) x
    refine ⟨J.map (MulAut.conj (ρ x)).toMonoidHom, ?_, β, b1, b2, b3, fun e he => b4 e ?_⟩
    · rwa [gal_inertia, Subgroup.relIndex_map_map_of_injective _ _ (MulAut.conj _).injective]
    · refine Subgroup.mem_map_equiv.2 ?_
      have h1 := Subgroup.mem_map_equiv.1 (show ρ (A.N.π e) ∈ J.map (MulAut.conj (ρ x)).toMonoidHom from he)
      change ρ _ ∈ J
      simpa using h1
  choose J hJ hE using key
  have ne : Nonempty {w : Ideal (𝓞 Ω) // w.IsMaximal ∧ (p : 𝓞 Ω) ∈ w} := by
    obtain ⟨v, hv, hp⟩ := gal_place K p
    obtain ⟨w, hw, rfl⟩ := gal_over K Ω v
    exact ⟨w, hw, by simpa [Ideal.mem_comap] using hp⟩
  have ar : ArithmeticCharacterCondition (((cy p K Ω).comp ρ).comp (M.π.toMonoidHom.comp r)) fun w => (J w).comap ρ := by
    have : ((cy p K Ω).comp ρ).comp (M.π.toMonoidHom.comp r) = (cy p K Ω).comp ρ := MonoidHom.ext fun x => congrArg ((cy p K Ω).comp ρ) (rs x)
    rw [this]
    exact filtration_AL_holds p _ B _ _ ⟨ρ, hc⟩ J hs ((local_subgroup_family_lemma_holds p _ _ _ _ (places_lemma_one_holds p K Ω)).2 J hJ)
  obtain ⟨w₀⟩ := ne
  obtain ⟨α, hα⟩ := hE w₀
  exact ⟨_, (addedCusp_iso_trans (ub p g n _ F E _ P E' P' D _ _ M r A A' _ w₀ α hn hr ar hE hα) hA fun _ _ => trivial :)⟩
end ProPGrothendieck.CuspidalExtension
