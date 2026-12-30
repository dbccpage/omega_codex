import Gln.AnabelianGeometry.ProPReciprocityLaw.Motives.JacobiansAnalytic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Motives.Jacobians
open Forms Forms.Prym Forms.Siegel Rigidity RiemannSurface TorusMaps Matrix Module
open Finsupp (linearCombination single)
open scoped Pointwise

variable {F : Type} [Field F] [Algebra ℂ F] [IsFunctionField ℂ F] {g : ℕ}
  {τ : Matrix (Fin g) (Fin g) ℂ} {α : Place ℂ F → Torus τ}

theorem exists_eigendifferential {H : Type} [Group H] [Finite H] [MulSemiringAction H F]
    [SMulCommClass H ℂ F] [FaithfulSMul H F] (hg : 2 ≤ genus ℂ F)
    (free : ∀ w : Place ℂ F, MulAction.stabilizer H w.ring = ⊥) (χ : H →* ℂˣ) :
    ∃ x : F, Transcendental ℂ x ∧ (∀ γ : H, γ • x = x) ∧ ∃ u ∈ eigendifferentials x χ, u ≠ 0 := by
  obtain ⟨B, _, _⟩ := exists_quotientCurve ℂ F H
  obtain ⟨x, hx, -⟩ := IsFunctionField.exists_transcendental (k := ℂ) (F := B)
  obtain ⟨f, hf, ne⟩ := exists_mem_eigenspace F χ
  obtain ⟨R, hR, hurwitz⟩ := riemannHurwitz ℂ B F
  obtain rfl : R = 0 := Finsupp.ext fun w => by simp [hR, ramificationIndex_eq_one_of_stabilizer B (free w)]
  rw [map_zero, add_zero] at hurwitz
  have pos : (0 : ℤ) < 2 * genus ℂ B - 2 :=
    pos_of_mul_pos_right (lt_of_lt_of_eq (by omega) hurwitz) (Nat.cast_nonneg _)
  have roch := riemannRoch hx (canonicalDivisor ℂ x + kummerDivisor ℂ B f)
  rw [map_add, degree_kummerDivisor free hf, degree_canonicalDivisor hx] at roch
  obtain ⟨a, ha, ne'⟩ := (sections (canonicalDivisor ℂ x + kummerDivisor ℂ B f)).ne_bot_iff.1
    (Submodule.one_le_finrank_iff.1 (by omega))
  refine ⟨algebraMap B F x, (transcendental_algebraMap_iff (algebraMap B F).injective).2 hx,
    fun γ => smul_algebraMap γ x, f * algebraMap B F a, ?_, mul_ne_zero ne ((map_ne_zero _).2 ne')⟩
  rw [eigendifferentials_eq hf ne hx]
  exact Submodule.mul_mem_mul (Submodule.mem_span_singleton_self f) ⟨a, ha, rfl⟩

theorem IsAbelJacobi.exists_eigenvector (h : IsAbelJacobi α) {γ : F →ₐ[ℂ] F} {Ψ : Torus τ →+ Torus τ}
    {M : Matrix (Fin g) (Fin g) ℂ} (hM : ∀ z : Fin g → ℂ, Ψ z = M *ᵥ z)
    (hΨ : ∀ v w, Ψ (α v - α w) = α (v.comap γ) - α (w.comap γ)) {x f : F} (hx : Transcendental ℂ x)
    (fixed : γ x = x) (hf : f ∈ sections (canonicalDivisor ℂ x)) (ne : f ≠ 0) {ζ : ℂ}
    (eigen : γ f = ζ • f) : ∃ z ≠ 0, M *ᵥ z = ζ • z := by
  obtain ⟨l, hl, span⟩ := h.exists_lift
  obtain ⟨u, hol, hu⟩ := exists_differentials h.mem hx hl
  have sum (a : Fin g → ℂ) (v) : form x (∑ i, a i • u i) v = a ⬝ᵥ deriv (l v) 0 := by
    rw [AbelMaps.form_sum_smul hol, hu, dotProduct]
  have free : LinearIndependent ℂ u := Fintype.linearIndependent_iffₛ.2 fun a b hab i => by
    have := span (dotProductBilin ℂ ℂ (a - b)) fun v => by simp [← sum, hab]
    simpa [sub_eq_zero] using congr($this (Pi.single i 1))
  have abel : IsAbelMap x u τ fun v => (α v).out := isAbelMap_iff.2 fun v => ⟨l v, by simpa using hl v, hu v⟩
  have action (i) : γ (u i) = ∑ j, M i j • u j := form_injective hx <| funext fun v => by
    obtain ⟨l', hl', hu'⟩ := isAbelMap_iff.1 (isAbelMap_comap abel hol γ) v
    simp only [QuotientAddGroup.out_eq', fixed] at hl' hu'
    have := discreteTopology_range_periodVector h.mem
    have derivative : HasDerivAt (fun t => l' t - l' 0 - M *ᵥ (l v t - l v 0))
        (deriv l' 0 - M *ᵥ deriv (l v) 0) 0 :=
      (hl'.1.differentiableAt.hasDerivAt.sub_const _).sub
        (M.mulVecLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _
          ((hl v).1.differentiableAt.hasDerivAt.sub_const _))
    have zero := (eventually_eq_of_discrete (periodVector τ).range derivative.continuousAt <| by
      filter_upwards [hl'.2, (hl v).2] with t ht' ht
      rw [← QuotientAddGroup.eq_iff_sub_mem, ← hM]
      simp only [QuotientAddGroup.mk_sub, ht, ht', hl'.apply_zero, (hl v).apply_zero, hΨ]).deriv_eq
    rw [derivative.deriv, deriv_const, sub_eq_zero, hu'] at zero
    exact (congrFun zero i).trans (sum _ v).symm
  rw [← Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 (Set.range_subset_iff.2 hol))
    (by rw [finrank_span_eq_card free, finrank_sections_canonicalDivisor hx, h.genus_eq, Fintype.card_fin]),
    Submodule.mem_span_range_iff_exists_fun] at hf
  obtain ⟨a, rfl⟩ := hf
  have left : a ᵥ* M = ζ • a := funext <| Fintype.linearIndependent_iffₛ.1 free _ _ <| by
    simp only [map_sum, map_smul, action, Finset.smul_sum, smul_smul] at eigen
    rw [Finset.sum_comm] at eigen
    simpa [vecMul, dotProduct, Finset.sum_smul] using eigen
  have singular : (M - ζ • 1).det = 0 :=
    exists_vecMul_eq_zero_iff.1 ⟨a, by rintro rfl; simp at ne, by simp [vecMul_sub, vecMul_smul, left]⟩
  simpa [sub_mulVec, smul_mulVec, sub_eq_zero] using exists_mulVec_eq_zero_iff.2 singular

theorem IsAbelJacobi.chevalleyWeil (h : IsAbelJacobi α) {s : F ≃ₐ[ℂ] F} {Ψ : Torus τ →+ Torus τ}
    {M : Matrix (Fin g) (Fin g) ℂ} (hM : ∀ z : Fin g → ℂ, Ψ z = M *ᵥ z)
    (hΨ : ∀ v w, Ψ (α v - α w) = α (v.comap s.symm.toAlgHom) - α (w.comap s.symm.toAlgHom)) (hg : 2 ≤ g)
    (hs : IsOfFinOrder s)
    (free : ∀ (v : Place ℂ F) (n : ℕ), (∀ x, (s ^ n) x ∈ v.ring ↔ x ∈ v.ring) → s ^ n = 1) {ζ : ℂ}
    (hζ : ζ ^ orderOf s = 1) : ∃ z ≠ 0, M *ᵥ z = ζ • z := by
  have : Finite (Subgroup.zpowers s) := hs.finite_zpowers
  obtain ⟨ζ, rfl⟩ := IsUnit.of_pow_eq_one hζ hs.orderOf_pos.ne'
  let γ : Subgroup.zpowers s := ⟨s, Subgroup.mem_zpowers s⟩
  obtain ⟨χ, hχ⟩ : ∃ χ : Subgroup.zpowers s →* ℂˣ, χ γ = ζ⁻¹ :=
    ⟨_, monoidHomOfForallMemZpowers_apply_gen (fun ⟨_, n, hn⟩ => ⟨n, Subtype.ext hn⟩)
      (by simpa [γ, orderOf_units] using orderOf_dvd_of_pow_eq_one hζ)⟩
  obtain ⟨x, hx, fixed, f, hf, ne⟩ := exists_eigendifferential (h.genus_eq ▸ hg) (F := F) (χ := χ) fun v => by
    refine (Subgroup.eq_bot_iff_forall _).2 fun ⟨δ, hδ⟩ hv => Subtype.ext ?_
    change δ • v.ring = v.ring at hv
    obtain ⟨n, rfl⟩ := hs.mem_powers_iff_mem_zpowers.2 hδ
    exact free v n fun x => (SetLike.ext_iff.1 hv _).symm.trans ValuationSubring.smul_mem_pointwise_smul_iff
  exact h.exists_eigenvector hM hΨ hx (fixed γ⁻¹) hf.1 ne
    ((mem_eigenspace.1 hf.2 γ⁻¹).trans (by rw [map_inv, hχ, inv_inv, Algebra.smul_def]))

end MainClauses.AnabelianReciprocity.ProP.Motives.Jacobians
