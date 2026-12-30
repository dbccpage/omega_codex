import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussProlongation.Statement
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section
variable {l : ℕ} [Fact l.Prime] {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem galoisAction_one {j : Ω →+* ℂ_[l]} {k : FinitePadicSubfield l} {τ : Au l → ConstantPreservingAut₃ Ω F} (hA : ArtinSchreierPicard.Ac j k τ) :
    (τ 1).σ = 1 := by
  have h1 : IsIsometryFixingField k (1 : Au l) := ⟨fun z => rfl, fun a _ => rfl⟩
  have := hA.mul 1 1 h1 h1
  rw [mul_one] at this
  exact (mul_eq_left.1 this.symm)

theorem fixesBase_mul {k : FinitePadicSubfield l} {σ σ' : Au l} (h : IsIsometryFixingField k σ) (h' : IsIsometryFixingField k σ') : IsIsometryFixingField k (σ * σ') :=
  ⟨fun z => by rw [RingAut.mul_apply, h.1, h'.1], fun a ha => by rw [RingAut.mul_apply, h'.2 a ha, h.2 a ha]⟩

theorem fixesBase_inv {k : FinitePadicSubfield l} {σ : Au l} (h : IsIsometryFixingField k σ) : IsIsometryFixingField k σ⁻¹ := by
  refine ⟨fun z => ?_, fun a ha => ?_⟩
  · have := h.1 (σ⁻¹ z); rw [← RingAut.mul_apply, mul_inv_cancel, RingAut.one_apply] at this
    exact this.symm
  · have := h.2 a ha
    calc σ⁻¹ a = σ⁻¹ (σ a) := by rw [this]
      _ = a := by rw [← RingAut.mul_apply, inv_mul_cancel, RingAut.one_apply]

def AutomorphismRestrictIntermediate (k K : FinitePadicSubfield l) (σ : {σ : Au l // IsIsometryFixingField k σ}) : K.1 →ₐ[ℚ_[l]] ℂ_[l] where
  toRingHom := σ.1.toRingHom.comp (K.1.val : K.1 →ₐ[ℚ_[l]] ℂ_[l]).toRingHom
  commutes' a := by
    show σ.1 ((algebraMap ℚ_[l] K.1 a : K.1) : ℂ_[l]) = algebraMap ℚ_[l] ℂ_[l] a
    rw [IntermediateField.coe_algebraMap_apply]; exact σ.2.2 _ (k.1.algebraMap_mem a)

theorem galoisFixedTranscendentalExists_holds : GaloisFixedTranscendentalExists := by
  intro l _ Ω F _ _ _ j k τ hA
  obtain ⟨x, hxt, -⟩ := hA.ff.2.1.2.1
  obtain ⟨k', hk'⟩ := hA.smooth₅ x
  haveI : FiniteDimensional ℚ_[l] k.1 := k.2
  haveI : FiniteDimensional ℚ_[l] k'.1 := k'.2
  let K : FinitePadicSubfield l := ⟨k.1 ⊔ k'.1, inferInstance⟩
  have hwd : ∀ σ σ' : {σ : Au l // IsIsometryFixingField k σ}, AutomorphismRestrictIntermediate k K σ = AutomorphismRestrictIntermediate k K σ' →
      (τ σ.1).σ x = (τ σ'.1).σ x := by
    intro σ σ' h
    have hρk : IsIsometryFixingField k (σ.1⁻¹ * σ'.1) := fixesBase_mul (fixesBase_inv σ.2) σ'.2
    have hρK : IsIsometryFixingField k' (σ.1⁻¹ * σ'.1) := by
      refine ⟨hρk.1, fun a ha => ?_⟩
      have haK : a ∈ K.1 := (le_sup_right : k'.1 ≤ k.1 ⊔ k'.1) ha
      have h2 : σ.1 a = σ'.1 a := congrArg (fun f => f ⟨a, haK⟩) h
      rw [RingAut.mul_apply, ← h2, ← RingAut.mul_apply, inv_mul_cancel, RingAut.one_apply]
    have hm := hA.mul σ.1 (σ.1⁻¹ * σ'.1) σ.2 hρk
    rw [mul_inv_cancel_left] at hm
    rw [hm, RingAut.mul_apply, hk' _ hρK]
  have hS : (Set.range (fun σ : {σ : Au l // IsIsometryFixingField k σ} => (τ σ.1).σ x)).Finite := by
    let g : (K.1 →ₐ[ℚ_[l]] ℂ_[l]) → F := fun φ =>
      if h : ∃ σ, AutomorphismRestrictIntermediate k K σ = φ then (τ (choose h).1).σ x else x
    apply (Set.finite_range g).subset
    rintro _ ⟨σ, rfl⟩
    refine ⟨AutomorphismRestrictIntermediate k K σ, ?_⟩
    have h : ∃ σ', AutomorphismRestrictIntermediate k K σ' = AutomorphismRestrictIntermediate k K σ := ⟨σ, rfl⟩
    simp only [g, dif_pos h]
    exact hwd _ _ (choose_spec h)
  have hmem : ∀ y, y ∈ hS.toFinset ↔ ∃ σ : {σ : Au l // IsIsometryFixingField k σ}, (τ σ.1).σ x = y := fun y => by
    rw [Set.Finite.mem_toFinset]; rfl
  have hxs : x ∈ hS.toFinset := (hmem x).2 ⟨⟨1, ⟨fun z => rfl, fun a _ => rfl⟩⟩, by
    show (τ 1).σ x = x; rw [galoisAction_one hA]; rfl⟩
  have hPm : (∏ y ∈ hS.toFinset, (X - C y)).Monic := monic_prod_of_monic _ _ (fun y _ => monic_X_sub_C y)
  have hPx : (∏ y ∈ hS.toFinset, (X - C y)).eval x = 0 := by
    rw [eval_prod]; exact Finset.prod_eq_zero hxs (by simp)
  have hinv : ∀ σ, IsIsometryFixingField k σ → (∏ y ∈ hS.toFinset, (X - C y)).map (τ σ).σ.toRingHom = ∏ y ∈ hS.toFinset, (X - C y) := by
    intro σ hσ
    have hsub : hS.toFinset.image (τ σ).σ ⊆ hS.toFinset := by
      intro y hy
      obtain ⟨y0, hy0, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨σ'', rfl⟩ := (hmem y0).1 hy0
      refine (hmem _).2 ⟨⟨σ * σ''.1, fixesBase_mul hσ σ''.2⟩, ?_⟩
      show (τ (σ * σ''.1)).σ x = (τ σ).σ ((τ σ''.1).σ x)
      rw [hA.mul σ σ''.1 hσ σ''.2, RingAut.mul_apply]
    have heq : hS.toFinset.image (τ σ).σ = hS.toFinset := Finset.eq_of_subset_of_card_le hsub
      (by rw [Finset.card_image_of_injective _ (τ σ).σ.injective])
    have hp : ∏ y ∈ hS.toFinset, (X - C ((τ σ).σ y)) = ∏ y ∈ hS.toFinset, (X - C y) := by
      conv_rhs => rw [← heq]
      rw [Finset.prod_image (fun a _ b _ h => (τ σ).σ.injective h)]
    simpa [Polynomial.map_prod] using hp
  have hex : ∃ n, Transcendental Ω ((∏ y ∈ hS.toFinset, (X - C y)).coeff n) := by
    by_contra hno
    have hal : ∀ n, IsAlgebraic Ω ((∏ y ∈ hS.toFinset, (X - C y)).coeff n) := fun n => by
      by_contra h; exact hno ⟨n, h⟩
    have hl : (∏ y ∈ hS.toFinset, (X - C y)) ∈ lifts (algebraMap Ω F) := by
      rw [lifts_iff_coeff_lifts]; intro n; exact hA.ff.2.1.2.2 _ (hal n)
    obtain ⟨Q, hQ, -, hQm⟩ := lifts_and_natDegree_eq_and_monic hl hPm
    exact hxt ⟨Q, hQm.ne_zero, by rw [aeval_def, ← eval_map, hQ, hPx]⟩
  obtain ⟨n, hn⟩ := hex
  refine ⟨_, hn, fun σ hσ => ?_⟩
  have := congrArg (fun p => p.coeff n) (hinv σ hσ)
  simpa [coeff_map] using this
end
end PadicSections.G.LocalCurveModels
