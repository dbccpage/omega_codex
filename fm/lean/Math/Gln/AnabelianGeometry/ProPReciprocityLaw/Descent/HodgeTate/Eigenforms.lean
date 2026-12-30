import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Mochizuki.GaloisTheory

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Descent
open Module Forms.Rigidity Forms.Rigidity.MochizukiProPIsomorphism

variable {k F E : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field F] [Algebra k F] [IsFunctionField k F]
  [Field E] [Algebra k E] [Algebra F E] [IsScalarTower k F E]

theorem finrank_sections_le_genus {D : Divisor k F} (h : D.degree ≤ 2 * genus k F - 2) :
    finrank k (sections D) ≤ genus k F := by
  obtain ⟨v⟩ : Nonempty (Place k F) := inferInstance
  have eq := finrank_sections_of_lt (D := D + .single v (2 * genus k F - 1 - D.degree)) (by
    rw [map_add, Finsupp.degree_single]; omega)
  have := Submodule.finrank_mono (sections_mono (le_add_of_nonneg_right (a := D)
    (Finsupp.single_nonneg (i := v).2 (show 0 ≤ 2 * genus k F - 1 - D.degree by omega))))
  rw [map_add, Finsupp.degree_single] at eq
  omega

variable [IsGalois F E] {t r : F} (pencil : IsCanonicalPencil k t r)
include pencil

theorem ord_pow_polar {y : E} (hy : y ∈ polar k (algebraMap F E t)) {n : ℕ} {f : F} (hf : algebraMap F E f = y ^ n)
    (f0 : f ≠ 0) (v : Place k F) : 0 ≤ v.ord f + n * max (-v.ord t) 0 := by
  have := IsParameter.of_transcendental pencil.transcendental
  obtain h | h := le_total 0 (v.ord t)
  · have : f ∈ regular k t .univ := (algHom_mem_regular_iff (IsScalarTower.toAlgHom k F E)).1 <| by
      simpa [hf] using pow_mem (mem_polar.1 hy).1 n
    simpa [h] using v.ord_nonneg_iff.2 (mem_regular_univ.1 this v (v.ord_nonneg_iff.1 h))
  · have mem : f * t⁻¹ ^ n ∈ regular k t⁻¹ .univ := (algHom_mem_regular_iff (IsScalarTower.toAlgHom k F E)).1 <| by
      simpa [hf, mul_pow, mul_comm] using pow_mem (mem_polar.1 hy).2 n
    have := v.ord_nonneg_iff.2 (mem_regular_univ.1 mem v (v.ord_nonneg_iff.1 (by simpa)))
    rwa [v.ord_mul f0 (by simp [IsParameter.ne_zero k t]), v.ord_pow, v.ord_inv,
      ← max_eq_left (neg_nonneg.2 h)] at this

theorem exists_eigenforms_le (ψ : Gal(E/F) → k) {n : ℕ} (hn : 0 < n) (order : ∀ γ, ψ γ ^ n = 1) :
    ∃ m ≤ genus k F, ∃ b : Fin m → E, ∀ y ∈ polar k (algebraMap F E t), (∀ γ, γ y = ψ γ • y) →
      y ∈ Submodule.span k (Set.range b) := by
  by_cases! h : ∀ y : E, (∀ γ, γ y = ψ γ • y) → y = 0
  · exact ⟨0, by simp, 0, fun y _ hy => by simp [h y hy]⟩
  obtain ⟨z, hz, z0⟩ := h
  obtain ⟨f, hf⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := F) (z ^ n)).2 (by simp [hz, smul_pow, order])
  have f0 : f ≠ 0 := (map_ne_zero (algebraMap F E)).1 (hf ▸ pow_ne_zero n z0)
  have pos : (0 : ℤ) < n := by omega
  let R : Divisor k F := (principalDivisor k f).mapRange (· / (n : ℤ)) (by simp)
  have degree : (R + (principalDivisor k t)⁻).degree ≤ 2 * genus k F - 2 := by
    have := Divisor.degree_nonneg (D := principalDivisor k f - n • R) fun v => by simpa [R] using Int.mul_ediv_self_le pos.ne'
    rw [map_sub, map_nsmul, degree_principalDivisor, nsmul_eq_mul] at this
    rw [← degree_canonicalDivisor pencil.transcendental, pencil.divisor_eq, map_add, map_add, degree_principalDivisor]
    nlinarith
  let W := sections (R + (principalDivisor k t)⁻)
  let φ : W →ₗ[k] E := .mulRight k z ∘ₗ (IsScalarTower.toAlgHom k F E).toLinearMap ∘ₗ W.subtype
  refine ⟨_, finrank_sections_le_genus degree, φ ∘ finBasis k W, fun y hy eigen => ?_⟩
  obtain ⟨u, hu⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := F) (y / z)).2 fun γ => by
    rw [map_div₀, eigen, hz, Algebra.smul_def, Algebra.smul_def,
      mul_div_mul_left _ _ ((map_ne_zero _).2 (ne_zero_pow hn.ne' (by simp [order])))]
  rw [eq_div_iff z0] at hu
  rw [Set.range_comp, ← Submodule.map_span, Basis.span_eq]
  refine ⟨⟨u, mem_sections.2 (or_iff_not_imp_left.2 fun u0 v => ?_)⟩, trivial, hu⟩
  have := ord_pow_polar pencil hy (n := n) (f := u ^ n * f) (by simp [hf, ← hu, mul_pow]) (by simp [u0, f0]) v
  rw [v.ord_mul (pow_ne_zero n u0) f0, v.ord_pow] at this
  have : -v.ord u - max (-v.ord t) 0 ≤ R v := Int.le_ediv_of_mul_le pos (by rw [principalDivisor_apply]; linarith)
  rw [Finsupp.add_apply, negPart_principalDivisor_apply]
  omega

end MainClauses.AnabelianReciprocity.ProP.Descent
