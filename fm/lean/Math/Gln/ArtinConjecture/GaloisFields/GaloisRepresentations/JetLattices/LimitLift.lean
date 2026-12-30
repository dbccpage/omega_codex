import Gln.ArtinConjecture.GaloisFields.Statements.Germs.Lattice

set_option autoImplicit false
open scoped Classical NumberField
open Polynomial Filter CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Data ArtinGalois.BImp ArtinGalois.Newton ArtinGalois.B8 ArtinGalois.JG ArtinGalois.InertiaProjectorUpToConjugation ArtinGalois.JetResidueLattice

noncomputable section

namespace ArtinGaloisProofs.LimitLiftConjugation

theorem isRhoOf_conj (U : At) (V : GermData U) {A : Type} [CommRing A] [IsLocalRing A] [Algebra U.S.E A]
    (π : (GermOf U V).O →ₐ[U.S.E] A) (ρ : (ℕ → G) → GL (Fin U.B.p) A) (X : GL (Fin U.B.p) A)
    (h : IsRhoOf U V π ρ) : IsRhoOf U V π fun s => X * ρ s * X⁻¹ := by
  obtain ⟨ρY, hY, r, h1, h2, h3, P, hP⟩ := h
  refine ⟨ρY, hY, r, h1, h2, h3, X * P, fun s hs => ?_⟩
  simp only [Units.val_mul, mul_inv_rev, hP s hs, mul_assoc]

theorem inertiaProjectorFormConjugate_conj (U : At) (V : GermData U) {A : Type} [CommRing A] [IsLocalRing A] [Algebra U.S.E A]
    (π : (GermOf U V).O →ₐ[U.S.E] A) (ρ : (ℕ → G) → GL (Fin U.B.p) A) (X : GL (Fin U.B.p) A)
    (h : InertiaProjectorFormConjugate U V π ρ) : InertiaProjectorFormConjugate U V π fun s => X * ρ s * X⁻¹ := by
  intro i
  obtain ⟨Y, e, h1, h2⟩ := h i
  refine ⟨Y * X⁻¹, e, ?_, ?_⟩
  · simpa [mul_assoc] using h1
  · simpa [mul_assoc] using h2

theorem isContinuousLimitLift_congr {p : ℕ} [Fact p.Prime] (S : NewtonLiftingData p) {A ι : Type} [CommRing A] (Q : ℕ → FrobeniusTameData ι)
    (ρ ρ' : (ℕ → G) → GL (Fin p) A) (hρ : ∀ g ∈ EventuallyGaloisSequences (kF S.δ S.F), ρ' g = ρ g)
    (h : IsContinuousLimitLift S Q ρ) : IsContinuousLimitLift S Q ρ' := by
  refine ⟨fun a ha b hb => ?_, fun j => ?_⟩
  · rw [hρ _ (mul_mem ha hb), hρ a ha, hρ b hb]
    exact h.hom a ha b hb
  · obtain ⟨σ, h1, h2⟩ := h.lev j
    exact ⟨σ, h1, fun g hg => by rw [hρ g hg]; exact h2 g hg⟩

end ArtinGaloisProofs.LimitLiftConjugation

namespace ArtinGalois.JetResidueLattice

theorem asm_holds : ArtinGalois.JetResidueLattice.Asm := by
  unfold ArtinGalois.JetResidueLattice.Asm ArtinGalois.InertiaProjectorUpToConjugation.ImpAt_latticeb
  intro hF hR hLat hLev hP U V A _ _ _ hJ π hπ ρ hρ h2
  have hU : FieldsAt U := hF U
  obtain ⟨X, hred⟩ := hR U V hU A hJ π hπ ρ hρ
  have hρ' := ArtinGaloisProofs.LimitLiftConjugation.isRhoOf_conj U V π ρ X hρ
  have h2' := ArtinGaloisProofs.LimitLiftConjugation.inertiaProjectorFormConjugate_conj U V π ρ X h2
  obtain ⟨A₀, f, r, ρ₀, hM⟩ := hLat U V hU A hJ π hπ _ hρ' hred
  have hlim : IsContinuousLimitLift U.S U.Q ρ₀ := hLev U hU A₀ r ρ₀ hM.rep hM.read hM.resid
  obtain ⟨ρ₀', heq, hproj⟩ := hP U V hU A hJ π hπ _ hρ' h2' hred A₀ f r ρ₀ hM
  exact ⟨_, hρ', ⟨⟨A₀, f, ρ₀', hM.scal, ArtinGaloisProofs.LimitLiftConjugation.isContinuousLimitLift_congr U.S U.Q ρ₀ ρ₀' heq hlim,
    fun g hg => (hM.eq g hg).trans (congrArg _ (heq g hg).symm), hproj⟩, hred⟩⟩

end ArtinGalois.JetResidueLattice
