import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LogarithmicDifferentialPTorsion.TwistedDerivativeBound

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace BasisFromSpanningSet

theorem basis_in {Ω F : Type} [Field Ω] [AddCommGroup F] [Module Ω F] (W : Submodule Ω F)
    [FiniteDimensional Ω W] (S : Set F) (hS : W = Submodule.span Ω S) (n : ℕ)
    (hn : Module.finrank Ω W = n) :
    ∃ h : Fin n → F, (∀ q, h q ∈ S) ∧ LinearIndependent Ω h ∧ Submodule.span Ω (Set.range h) = W := by
  obtain ⟨b, hbS, hsp, hli⟩ := exists_linearIndependent Ω S
  have hr : Module.rank Ω (Submodule.span Ω b) = Cardinal.mk b := rank_span_set hli
  rw [hsp, ← hS, ← Module.finrank_eq_rank, hn] at hr
  obtain ⟨e⟩ := Cardinal.eq.1 (hr.symm.trans (Cardinal.mk_fin n).symm)
  refine ⟨fun q => (e.symm q : F), fun q => hbS (e.symm q).2, hli.comp e.symm e.symm.injective, ?_⟩
  have : Set.range (fun q => (e.symm q : F)) = b := by
    ext x; constructor
    · rintro ⟨q, rfl⟩; exact (e.symm q).2
    · intro hx; exact ⟨e ⟨x, hx⟩, by simp⟩
  rw [this, hsp, ← hS]

end BasisFromSpanningSet

def ExistsBasePointFreeFamily : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic →
  ∀ T : ThetaVarietyData K Ω, C.IsJacobianOf (k0 K k Ω) T → T.IsThetaVariety p k C.g → ∀ a : T.M, T.Gen C.g (k0 K k Ω) a →
  ∀ (l : Ω →ₗ[↥(k0 K k Ω ⊔ T.fl (p • a))] ↥(k0 K k Ω ⊔ T.fl (p • a))) (N : ℕ) (Bt : Fin N → Fin p → T.M) (X₀ : T.M) (r : Fin N → Ω),
    T8d T p (k0 K k Ω) a Bt X₀ r → (∀ i, l (r i) = 0) →
  ∀ (Φ : C.Frm) (d : C.Dv → Ω) (e : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ) (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)),
    C.IsJacobianData (k0 K k Ω) T Φ d e i →
  ∀ (L : IntermediateField K Ω), IsAlgClosedFiniteTrdeg L → (k0 K k Ω ⊔ T.fl (p • a)) ≤ L → (k0 K k Ω ⊔ IntermediateField.adjoin K {x : Ω | ∃ c ∈ T.fl a, x = c ^ p}) ≤ L →
    (∀ x ∈ L, IsAlgebraic ↥(k0 K k Ω ⊔ T.fl (p • a)) x) → ∀ P : Fin C.g → C.CurvePlace₂, C.IsIndependentGenericPoints L P → ∀ Δ : CoordinateDerivation₂ C,
    ∀ (ao : T.M) (γ : C.F) (Y : C.Dv), ao - a ∈ T.Λ ∧ γ ≠ 0 ∧ B.IsDivOf Ω C.F γ (p • (i ao : C.Dv) - Y) ∧ Y ∈ RationallySpannedDivisors C (k0 K k Ω ⊔ T.fl (p • a)) ∧ γ ∈ C.FunctionSubfieldOver L →
    ∃ (M : ℤ) (m : ℕ) (s : Fin m → C.F),
      (∀ ν, s ν ∈ B.LSp (C.nInf (p * M) + Y) ∧ s ν ∈ C.FunctionSubfieldOver (k0 K k Ω ⊔ T.fl (p • a))) ∧
      ∀ V : C.CurvePlace₂, ∃ ν, s ν ∉ B.LSp (C.nInf (p * M) + Y - C.pnt V)

end PadicSections.G.Mv
