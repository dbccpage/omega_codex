import Gln.AbelianVarieties.MumfordTate.TateForms.NumberFields.Inertia.PlaceAbovePrime

open scoped NumberField Pointwise

namespace MumfordTateTateForms

noncomputable section

theorem lmC5_lift {L : IntermediateField ℚ ℂ} [NumberField L] {q : ℕ} [Fact q.Prime]
    (ι : Qb →+* PadicAlgCl q) (τ : L ≃+* L)
    (h : ∀ (x : 𝓞 L) (y y' : Qb), (y : ℂ) = (x : L) → (y' : ℂ) = τ x → ‖ι y' - ι y‖ < 1) :
    ∃ σ : ℂ ≃+* ℂ, Inert ι σ ∧ ∀ x : L, σ x = τ x := by
  have hLQ : ∀ y : L, (y : ℂ) ∈ Qb := fun y => by
    rw [mem_algebraicClosure_iff]
    have h : IsAlgebraic ℚ y := Algebra.IsAlgebraic.isAlgebraic y
    first
      | exact (IntermediateField.isAlgebraic_iff).1 h
      | exact (IntermediateField.isAlgebraic_iff).2 h
  let eL : L →+* Qb := (L.val : L →+* ℂ).codRestrict Qb hLQ
  haveI : Countable L := Function.Injective.countable eL.injective
  obtain ⟨σ₁, hσ₁⟩ := ext_hom (L.val : L →+* ℂ) ((L.val : L →+* ℂ).comp τ.toRingHom)
  let τ₁ := lmC5_res σ₁
  have hτ₁ : ∀ y : L, τ₁ (eL y) = eL (τ y) := fun y => Subtype.ext (hσ₁ y)
  let L₀ : IntermediateField ℚ Qb := eL.toRatAlgHom.fieldRange
  have hL₀ : ∀ y : L, eL y ∈ L₀ := fun y => AlgHom.mem_fieldRange.2 ⟨y, rfl⟩
  have hfix : ∀ b : integralClosure ℤ Qb, (∀ g : Gal(Qb/L₀), g • b = b) →
      ‖ι (τ₁ b) - ι b‖ < 1 := by
    intro b hb
    obtain ⟨l, hl⟩ := lmC5_fixed (K := L₀) (E := Qb) (b : Qb) (fun g => by
      have := congrArg Subtype.val (hb g)
      simpa using this)
    obtain ⟨y, hy⟩ := AlgHom.mem_fieldRange.1 l.2
    have hyb : eL y = (b : Qb) := by rw [← hl]; exact hy
    have hyint : IsIntegral ℤ y := (isIntegral_algHom_iff eL.toIntAlgHom eL.injective).1 (by
      show IsIntegral ℤ (eL y)
      rw [hyb]
      exact (lmC5_int_iff _).1 b.2)
    let x : 𝓞 L := ⟨y, (mem_integralClosure_iff ℤ L).2 hyint⟩
    exact h x b (τ₁ b) (by rw [← hyb]; rfl) (by rw [← hyb, hτ₁]; rfl)
  obtain ⟨g, hg⟩ := lmC5_trans (K := L₀) (E := Qb)
    ((placePrimeIdeal ι).comap (integralClosureRestrict τ₁ : integralClosure ℤ Qb →+* integralClosure ℤ Qb)) (placePrimeIdeal ι)
    (fun b hb => by
      rw [Ideal.mem_comap, mem_placePrimeIdeal_iff, mem_placePrimeIdeal_iff]
      exact lmC5_close (hfix b hb))
  let τ₂ : Qb ≃+* Qb := (g⁻¹ : Gal(Qb/L₀)).toRingEquiv.trans τ₁
  have hτ₂ : ∀ b : integralClosure ℤ Qb, integralClosureRestrict τ₂ b = integralClosureRestrict τ₁ (g⁻¹ • b) :=
    fun b => Subtype.ext rfl
  obtain ⟨δ, hδQ, hδ⟩ := lmC5_resid (K := L₀) (E := Qb) (placePrimeIdeal ι) (integralClosureRestrict τ₂)
    (fun b => by rw [hτ₂]; exact (hg b).symm)
    (fun b hb => by
      have e : integralClosureRestrict τ₂ b = integralClosureRestrict τ₁ b := by rw [hτ₂, hb g⁻¹]
      rw [e, mem_placePrimeIdeal_iff]
      have := hfix b hb
      simpa using this)
  let σ₀ : Qb ≃+* Qb := τ₂.trans (δ⁻¹ : Gal(Qb/L₀)).toRingEquiv
  have hclose : ∀ b : integralClosure ℤ Qb, ‖ι (σ₀ b) - ι b‖ < 1 := by
    intro b
    have h3 : δ⁻¹ • (integralClosureRestrict τ₂ b - δ • b) ∈ placePrimeIdeal ι :=
      (hδQ _).1 (by rw [smul_inv_smul]; exact hδ b)
    rw [smul_sub, inv_smul_smul, mem_placePrimeIdeal_iff] at h3
    have e : (σ₀ b) = ((δ⁻¹ • integralClosureRestrict τ₂ b - b : integralClosure ℤ Qb) : Qb) + b := by
      simp [σ₀, AlgEquiv.smul_def]
    rw [e, map_add, add_sub_cancel_right]
    exact h3
  obtain ⟨σ, hσ⟩ := lmC5_ext σ₀
  refine ⟨σ, lmC5_inert_of ι (fun b => ?_), fun x => ?_⟩
  · have e : lmC5_res σ (b : Qb) = σ₀ b := Subtype.ext (hσ b)
    rw [e]
    exact hclose b
  · have e1 : (g⁻¹ : Gal(Qb/L₀)) (eL x) = eL x := (g⁻¹).commutes ⟨eL x, hL₀ x⟩
    have e2 : (δ⁻¹ : Gal(Qb/L₀)) (eL (τ x)) = eL (τ x) := (δ⁻¹).commutes ⟨eL (τ x), hL₀ (τ x)⟩
    have e3 : σ₀ (eL x) = eL (τ x) := by
      show (δ⁻¹ : Gal(Qb/L₀)) (τ₁ ((g⁻¹ : Gal(Qb/L₀)) (eL x))) = eL (τ x)
      rw [e1, hτ₁, e2]
    have := hσ (eL x)
    rw [e3] at this
    exact this

end

end MumfordTateTateForms
