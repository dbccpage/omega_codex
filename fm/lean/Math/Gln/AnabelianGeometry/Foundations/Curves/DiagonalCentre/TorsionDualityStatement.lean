import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiagonalCentre.RationalPoints

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

def TorsionPairingDoubleOrthogonal : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ n : ℕ, ¬ p ∣ n → ∀ H : Set T.M, H ⊆ T.TorsionPreimageSubgroup n → (0 : T.M) ∈ H →
    (∀ a ∈ H, ∀ b ∈ H, ∃ c ∈ H, c - (a + b) ∈ T.Λ) →
    ∀ t ∈ T.TorsionPreimageSubgroup n, (∀ a ∈ T.TorsionPreimageSubgroup n, (∀ b ∈ H, T.ee n b a = 1) → T.ee n t a = 1) →
      ∃ b ∈ H, t - b ∈ T.Λ

def KummerPairingTrivialOnDifference : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → Jac →
  ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic → IsNonHyperellipticGenusGeThree C → ∀ S : Sf T C C,
    S.Δ₁ = S.Δ₂ → S.π₂ = -S.π₁ → S.IsAdmissible₂ k p → SumMapGenericallyInjective C C (k0 K k Ω) T S.π₁ S.π₂ → Find C T S.π₁ S.π₂ →
  ∀ (x : S.X) (a : T.M), a ∈ T.TorsionPreimageSubgroup S.m → (∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ S.E₀ (k0 K k Ω), σ c = c) →
      T.ee S.m (σ • (S.rep x) - (S.rep x)) a = 1) →
  ∀ (V : C.CurvePlace₂) (s s' : Sp Ω), C.IsRationalPointOver (k0 K k Ω) V → s.IsSpecializationOver (k0 K k Ω) → PlaceSpecializesTo C (k0 K k Ω) s S.P₁ V → PlaceSpecializesTo C (k0 K k Ω) s S.P₂ V → s'.IsSpecializationOver (k0 K k Ω) → PlaceSpecializesTo C (k0 K k Ω) s' S.P₁ V → PlaceSpecializesTo C (k0 K k Ω) s' S.P₂ V →
    T.ee S.m (T.red s' (S.rep x) - T.red s (S.rep x)) a = 1

theorem classDifferenceAtRationalPoint_of_kummerPairing (hDu : TorsionPairingDoubleOrthogonal) (hK : KummerPairingTrivialOnDifference) : ClassDifferenceAtRationalPoint := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT' hJ C hC' hNH S hΔ hπ hS' hO hF x V s s' hV hs h1 h2 hs' h1' h2'
  have hm : ¬ p ∣ S.m := hS'.2.2.2.2.1
  have hk0 : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (c0_of p K k Ω hp hU).1
  set H : Set T.M := {b | ∃ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ S.E₀ (k0 K k Ω), σ c = c) ∧ b = σ • (S.rep x) - (S.rep x)} with hH
  have hHm : H ⊆ T.TorsionPreimageSubgroup S.m := by
    rintro b ⟨σ, hσ, rfl⟩
    exact galoisMovesByTorsionPoint_holds p K k Ω hp hU h T hT' hJ C hC' hNH S hΔ hπ hS' hO hF x σ hσ
  have h0 : (0 : T.M) ∈ H := ⟨1, fun _ _ => rfl, by simp⟩
  have hadd : ∀ a ∈ H, ∀ b ∈ H, ∃ c ∈ H, c - (a + b) ∈ T.Λ := by
    rintro a ⟨σ, hσ, rfl⟩ b ⟨τ, hτ, rfl⟩
    refine ⟨(σ * τ) • (S.rep x) - (S.rep x), ⟨σ * τ, fun c hc => by
      rw [AlgEquiv.mul_apply, hτ c hc, hσ c hc], rfl⟩, ?_⟩
    have htor := galoisMovesByTorsionPoint_holds p K k Ω hp hU h T hT' hJ C hC' hNH S hΔ hπ hS' hO hF x τ hτ
    have hfl := PadicSections.G.PointFieldGenericSum.tors_le hT' hm htor (k0 K k Ω) hk0.1
    obtain ⟨y, hy, hfx⟩ := hT'.o6b _ hk0 _ hfl
    have hσk : ∀ c ∈ (k0 K k Ω), σ c = c := fun c hc =>
      hσ c (le_sup_left (b := C.ptF (k0 K k Ω) S.P₂) (IntermediateField.subset_adjoin K _ (Or.inl hc)))
    have e1 := hfx σ hσk
    rw [smul_add] at e1
    have hA : σ • (τ • (S.rep x) - (S.rep x)) = (τ • (S.rep x) - (S.rep x)) + y - σ • y := eq_sub_iff_add_eq.mpr e1
    have e2 : σ • (τ • (S.rep x)) = σ • (τ • (S.rep x) - (S.rep x)) + σ • (S.rep x) := by rw [smul_sub]; abel
    have e : (σ * τ) • (S.rep x) - (S.rep x) - (σ • (S.rep x) - (S.rep x) + (τ • (S.rep x) - (S.rep x))) = y - σ • y := by
      rw [mul_smul, e2, hA]; abel
    rw [e]
    exact T.Λ.sub_mem hy ((hT'.o4 σ).1 y hy)
  have ht : T.red s' (S.rep x) - T.red s (S.rep x) ∈ T.TorsionPreimageSubgroup S.m :=
    (T.TorsionPreimageSubgroup S.m).sub_mem (red_rep_mem_torsion_of_diagonal_centre hp hU hT' S hπ hS' x s' V hs' h1' h2')
      (red_rep_mem_torsion_of_diagonal_centre hp hU hT' S hπ hS' x s V hs h1 h2)
  obtain ⟨b, ⟨σ, hσ, rfl⟩, hb⟩ := hDu p K k Ω hp hU h T hT' S.m hm H hHm h0 hadd _ ht
    (fun a ha hperp => hK p K k Ω hp hU h T hT' hJ C hC' hNH S hΔ hπ hS' hO hF x a ha
      (fun σ hσ => hperp _ ⟨σ, hσ, rfl⟩) V s s' hV hs h1 h2 hs' h1' h2')
  exact ⟨σ, hσ, hb⟩

end PadicSections.G
