import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionLifting.PlacePullback

noncomputable section
namespace PadicSections
namespace G
open Polynomial PadicSections.B PadicSections.V

variable {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F] [Algebra E F]

theorem algEquiv_mem_goodRed_ring_of_unique {F'' K Fb : Type} [Field F''] [Field K] [Field Fb] [Algebra E F'']
    [Algebra F F''] [Algebra (IsLocalRing.ResidueField O) K]
    [Algebra (IsLocalRing.ResidueField O) Fb]
    (G : GoodRed E O F Fb) (G'' : GoodRed E O F'' K)
    (huniq : ∀ B : ValuationSubring F'', B.comap (algebraMap F F'') = G.A → B = G''.A)
    (hc : G''.A.comap (algebraMap F F'') = G.A) (σ : F'' ≃ₐ[F] F'') :
    ∀ a ∈ G''.A, σ a ∈ G''.A := by
  intro a ha
  have hB : (G''.A.comap (σ.symm : F'' →+* F'')).comap (algebraMap F F'') = G.A := by
    rw [ValuationSubring.comap_comap]
    have : (σ.symm : F'' →+* F'').comp (algebraMap F F'') = algebraMap F F'' :=
      RingHom.ext fun x => σ.symm.commutes x
    rw [this, hc]
  have := huniq _ hB
  rw [← this, ValuationSubring.mem_comap]
  change σ.symm (σ a) ∈ G''.A
  rwa [AlgEquiv.symm_apply_apply]

set_option linter.unusedVariables false in
omit [Algebra E F] in
theorem galoisKeepsReduction_psi {F'' K Fb Fb1 : Type} [Field F''] [Field K] [Field Fb] [Field Fb1]
    [Algebra E F''] [Algebra F F''] [Algebra (IsLocalRing.ResidueField O) K]
    [Algebra (IsLocalRing.ResidueField O) Fb] [Algebra (IsLocalRing.ResidueField O) Fb1]
    [Algebra Fb K] [Algebra Fb Fb1]
    (G1 : GoodRed E O F'' Fb1) (G'' : GoodRed E O F'' K)
    (θ : Fb1 ≃ₐ[IsLocalRing.ResidueField O] K) (hθ : ∀ a ∈ G1.A, θ (G1.red a) = G''.red a)
    (halg : ∀ b : Fb, θ (algebraMap Fb Fb1 b) = algebraMap Fb K b)
    (hmem : ∀ x, x ∈ G1.A ↔ x ∈ G''.A)
    (φ : (F'' ≃ₐ[F] F'') ≃* (Fb1 ≃ₐ[Fb] Fb1))
    (hφ : ∀ (σ : F'' ≃ₐ[F] F'') (a : F''), a ∈ G1.A → G1.red (σ a) = φ σ (G1.red a))
    (hkeep : ∀ (σ : F'' ≃ₐ[F] F''), ∀ a ∈ G''.A, σ a ∈ G''.A) (σ : F'' ≃ₐ[F] F'') :
    ∃ ψ : K ≃ₐ[Fb] K, ∀ a ∈ G''.A, G''.red (σ a) = ψ (G''.red a) := by
  let θb : Fb1 ≃ₐ[Fb] K := { θ.toRingEquiv with commutes' := halg }
  have hθb : ∀ x, θb x = θ x := fun _ => rfl
  have hθbs : ∀ x, θb.symm x = θ.symm x := fun _ => rfl
  refine ⟨(θb.symm.trans (φ σ)).trans θb, fun a ha => ?_⟩
  have ha1 := (hmem a).2 ha
  have hsa := hkeep σ a ha
  have e1 : θ.symm (G''.red a) = G1.red a := by
    rw [AlgEquiv.symm_apply_eq, hθ a ha1]
  calc G''.red (σ a) = θ (G1.red (σ a)) := (hθ _ ((hmem _).2 hsa)).symm
    _ = θ (φ σ (G1.red a)) := by rw [hφ σ a ha1]
    _ = θb (φ σ (θb.symm (G''.red a))) := by rw [hθbs, e1, hθb]

end G
end PadicSections
