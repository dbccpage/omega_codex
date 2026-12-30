import Gln.AnabelianGeometry.ProPReciprocityLaw.Density.Defs
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Mochizuki.Levels

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Density
open IntermediateField Module Forms.Rigidity Forms.Rigidity.MochizukiProPIsomorphism

variable {k F : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F]
  [IsFunctionField k F] {t r x : F}

omit [IsAlgClosed k] [CharZero k] in
theorem pow_mem_sections (x : F) {i n : ℕ} (h : i ≤ n) :
    x ^ i ∈ sections (n • (principalDivisor k x)⁻) := mem_sections.2 <| .inr fun v => by
  rw [v.ord_pow, Finsupp.smul_apply, negPart_principalDivisor_apply, nsmul_eq_mul]
  nlinarith [le_max_left (-v.ord x) 0, le_max_right (-v.ord x) 0, Int.natCast_nonneg i, Int.ofNat_le.2 h]

theorem genus_pos_of_isCanonicalPencil (h : IsCanonicalPencil k t r) : 0 < genus k F := by
  have := degree_canonicalDivisor h.1
  rw [h.3, map_add, degree_principalDivisor, degree_negPart_principalDivisor h.1] at this
  omega

theorem polar_subset_adjoin (h : IsCanonicalPencil k t r) (two : finrank k⟮x⟯ F = 2) :
    (polar k t : Set F) ⊆ k⟮x⟯ := by
  have := IsParameter.of_transcendental h.1
  have hx : Transcendental k x := fun hx => h.1 <| by
    have := adjoin.finiteDimensional hx.isIntegral
    have := FiniteDimensional.of_finrank_eq_succ two
    have := FiniteDimensional.trans k k⟮x⟯ F
    exact .of_finite k t
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one.2 (genus_pos_of_isCanonicalPencil h)
  let D := n • (principalDivisor k x)⁻
  let S := Submodule.span k (Set.range fun i : Fin (n + 1) => x ^ i.1)
  have le : S ≤ sections D := Submodule.span_le.2 <| Set.range_subset_iff.2 fun i => pow_mem_sections x i.is_le
  have rational : S ≤ k⟮x⟯.toSubalgebra.toSubmodule :=
    Submodule.span_le.2 <| Set.range_subset_iff.2 fun i => pow_mem (mem_adjoin_simple_self k x) i.1
  have rank : finrank k S = n + 1 := by
    refine (finrank_span_eq_card ?_).trans (Fintype.card_fin _)
    simpa [Function.comp_def] using ((Polynomial.basisMonomials k).linearIndependent.map'
      (Polynomial.aeval x).toLinearMap (LinearMap.ker_eq_bot.2 (transcendental_iff_injective.1 hx))).comp
        _ (Fin.val_injective (n := n + 1))
  obtain ⟨f, hf, f0⟩ := (sections ((principalDivisor k t)⁻ - D)).ne_bot_iff.1 <|
    Submodule.one_le_finrank_iff.1 <| by
      have e := riemannRoch h.1 D
      rw [h.3, add_sub_right_comm, finrank_sections_add_principalDivisor, map_nsmul,
        degree_negPart_principalDivisor hx, two, nsmul_eq_mul] at e
      have := Submodule.finrank_mono le
      omega
  have eq : S.map (LinearMap.mulLeft k f) = sections (principalDivisor k t)⁻ := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.map_le_iff_le_comap.2 fun y hy => ?_) ?_
    · simpa using mul_mem_sections hf (le hy)
    · rw [← polar_eq_sections, h.finrank_polar, hn]
      exact (S.equivMapOfInjective (LinearMap.mulLeft k f) (mul_right_injective₀ f0)).finrank_eq.symm.trans rank
  obtain ⟨a, ha, one : f * a = 1⟩ := eq.ge (by simpa using pow_mem_sections (k := k) t zero_le_one : (1 : F) ∈ _)
  intro y hy
  obtain ⟨b, hb, rfl : f * b = y⟩ := eq.ge (polar_eq_sections.le hy)
  rw [eq_inv_of_mul_eq_one_left one]
  exact k⟮x⟯.mul_mem (k⟮x⟯.inv_mem (rational ha)) (rational hb)

theorem not_isHyperelliptic_of_adjoin_polar (h : IsCanonicalPencil k t r)
    (top : adjoin k (polar k t : Set F) = ⊤) {L : Type} [Field L] [Algebra k L] [IsFunctionField k L]
    (φ : F →ₐ[k] L) (hφ : ∀ w : Place k L, w.ramificationIndex φ = 1) : ¬ IsHyperelliptic k L := by
  rintro ⟨x, two⟩
  have subset := polar_subset_adjoin (h.map φ hφ) two
  have := FiniteDimensional.of_finrank_eq_succ two
  have := IsFunctionField.of_isAlgebraic k k⟮x⟯ L
  obtain ⟨-, line⟩ := ((h.map φ hφ).finrank_eq_one_or (K := k⟮x⟯) fun y hy =>
    ⟨⟨y, subset hy⟩, rfl⟩).resolve_left (by omega)
  have le : ⊤ ≤ k⟮x⟯.comap φ := top ▸ adjoin_le_iff.2 fun y hy => subset ((map_mem_polar_iff φ).2 hy)
  let ψ : F →ₐ[k] k⟮x⟯ := φ.codRestrict k⟮x⟯.toSubalgebra fun _ => le mem_top
  algebraize [ψ.toRingHom]
  obtain ⟨R, hR, e⟩ := riemannHurwitz k F k⟮x⟯
  have : 0 ≤ R.degree := Divisor.degree_nonneg fun w => by
    have := w.ramificationIndex_pos (IsScalarTower.toAlgHom k F k⟮x⟯)
    rw [hR, Finsupp.zero_apply]; omega
  have := genus_pos_of_isCanonicalPencil h
  have : 0 ≤ (finrank F k⟮x⟯ : ℤ) * (2 * genus k F - 2) := mul_nonneg (by omega) (by omega)
  omega

end MainClauses.AnabelianReciprocity.ProP.Density
