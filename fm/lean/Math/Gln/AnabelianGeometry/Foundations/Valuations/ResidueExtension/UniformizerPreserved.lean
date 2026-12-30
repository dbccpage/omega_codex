import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.FundamentalIdentity.Main
import Gln.AnabelianGeometry.Foundations.Curves.Curves.ReductionOfPlaces.MinimalDivisorIsPoleDivisor
import Gln.AnabelianGeometry.Foundations.Curves.Valuations.GaloisExtensions.Transitivity

noncomputable section

namespace PadicSections
namespace G

open B

theorem grdOne2GenResUnrG_main {k F E : Type} [Field k] [IsAlgClosed k] [Field F] [Field E] [Algebra k F]
    [Algebra k E] [Algebra F E] [IsScalarTower k F E] (hF : IsFunField k F) [FiniteDimensional F E]
    [IsGalois F E]
    (hstab : ∀ (V : HPlace k E) (σ : E ≃ₐ[F] E), (∀ a, σ a ∈ V.1 ↔ a ∈ V.1) → σ = 1) :
    ∀ (P : HPlace k F) (P' : HPlace k E), P'.1.comap (algebraMap F E) = P.1 →
      ∀ t, IsUnif P t → IsUnif P' (algebraMap F E t) := by
  classical
  intro P P' hPP' t ht
  obtain ⟨hE, hfund⟩ := fundamentalIdentityRamification_holds k F E hF inferInstance inferInstance
  obtain ⟨S, e, hS, he, hsum⟩ := hfund P
  let act : (E ≃ₐ[F] E) → HPlace k E := fun σ =>
    ⟨P'.1.comap σ.symm.toRingEquiv.toRingHom, fun c => by
      rw [ValuationSubring.mem_comap]
      show σ.symm (algebraMap k E c) ∈ P'.1
      rw [IsScalarTower.algebraMap_apply k F E, AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply]
      exact P'.2.1 c,
    fun h => P'.2.2 (eq_top_iff.2 fun y _ => by
      have h1 : σ y ∈ P'.1.comap σ.symm.toRingEquiv.toRingHom := by
        rw [h]; exact ValuationSubring.mem_top _
      rw [ValuationSubring.mem_comap] at h1
      simpa using h1)⟩
  have hmem : ∀ σ x, x ∈ (act σ).1 ↔ σ.symm x ∈ P'.1 := fun σ x => Iff.rfl
  have hactS : ∀ σ, act σ ∈ S := fun σ => (hS _).2 (by
    show (act σ).1.comap (algebraMap F E) = P.1
    rw [← hPP']
    ext a
    show σ.symm (algebraMap F E a) ∈ P'.1 ↔ algebraMap F E a ∈ P'.1
    rw [AlgEquiv.commutes])
  let f : (E ≃ₐ[F] E) → {W // W ∈ S} := fun σ => ⟨act σ, hactS σ⟩
  have hinj : Function.Injective f := by
    intro σ τ h
    have h1 : ∀ x, σ.symm x ∈ P'.1 ↔ τ.symm x ∈ P'.1 := fun x => by
      rw [← hmem, ← hmem]
      have e := congrArg (fun W : {W // W ∈ S} => W.1.1) h
      simp only [f] at e
      rw [e]
    have hρ := hstab P' (τ⁻¹ * σ) (fun a => by
      have := h1 (σ a)
      rw [AlgEquiv.symm_apply_apply] at this
      rw [AlgEquiv.mul_apply]
      exact this.symm)
    calc σ = τ * (τ⁻¹ * σ) := by group
      _ = τ := by rw [hρ, mul_one]
  have hsurj : Function.Surjective f := by
    rintro ⟨W, hW⟩
    have hWo : W.1.comap (algebraMap F E) = P.1 := (hS W).1 hW
    obtain ⟨σ, hσ⟩ := PadicSections.K.S3ValT.main F E inferInstance W.1 P'.1 (fun a => by
      rw [← ValuationSubring.mem_comap, hWo, ← hPP', ValuationSubring.mem_comap])
    refine ⟨σ.symm, Subtype.ext (Subtype.ext ?_)⟩
    ext x
    show σ.symm.symm x ∈ P'.1 ↔ x ∈ W.1
    rw [AlgEquiv.symm_symm]
    exact hσ x
  have hcard : S.card = Module.finrank F E := by
    rw [← IsGalois.card_aut_eq_finrank F E, Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩),
      Nat.card_eq_fintype_card, Fintype.card_coe]
  have he1 : ∀ W ∈ S, e W = 1 := by
    have hle : ∀ W ∈ S, 1 ≤ e W := fun W hW => (he W hW).1
    have hs2 : ∑ W ∈ S, (1 : ℕ) = ∑ W ∈ S, e W := by
      rw [hsum, Finset.sum_const, smul_eq_mul, mul_one, hcard]
    exact fun W hW => ((Finset.sum_eq_sum_iff_of_le hle).1 hs2 W hW).symm
  have hP'S : P' ∈ S := (hS P').2 hPP'
  obtain ⟨t', ht'⟩ := (PadicSections.K.exists_isUnif_and_exists_isDivOf₂ hE).1 P'
  have hv := (he P' hP'S).2.2 t t' ht ht'
  rw [he1 P' hP'S, pow_one] at hv
  exact ⟨by rw [hv]; exact ht'.1, fun a ha => by rw [hv]; exact ht'.2 a ha⟩

end G
end PadicSections
