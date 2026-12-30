import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.EquivariantFrame.FiniteQuotientData

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def FixedElementOfNonprincipal : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω →
  ∀ (C₀ C' : Cv k Ω), C₀.IsCurveModelWithThetaCharacteristic → C'.IsCurveModel → ∀ (Δ' : CoordinateDerivation₂ C') (T₀ : ThetaVarietyData k Ω) (Φ : C₀.Frm) (d : C₀.Dv → Ω)
    (η : ↥(B.DegreeZeroDivisors Ω C₀.F) →+ Additive Ωˣ) (i : T₀.M ≃+ ↥(B.DegreeZeroDivisors Ω C₀.F)),
    C₀.IsJacobianData (k0 k k Ω) T₀ Φ d η i → T₀.IsThetaVariety p k C₀.g →
  ∀ (hh : ℕ) (T : ThetaVarietyData k Ω), T.IsThetaVariety p k hh → ∀ (r : ℕ) (ι : Fin (r + 1) → ZarhinThetaJacobians.ThetaQuotientGroup T₀ →+ ZarhinThetaJacobians.ThetaQuotientGroup T)
    (pr : Fin (r + 1) → ZarhinThetaJacobians.ThetaQuotientGroup T →+ ZarhinThetaJacobians.ThetaQuotientGroup T₀), Pw k T₀ T ι pr → PwK k T₀ T ι pr →
  ∀ π' : C'.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T, Mor k C' T π' →
  ∀ (G : Type) [Group G] [Fintype G] (ρ : G →* (C₀.F ≃ₐ[Ω] C₀.F)) (ρ' : G →* (C'.F ≃ₐ[Ω] C'.F)),
    ¬ p ∣ Fintype.card G → (∀ g, ρ g ∈ RationalAutomorphisms k C₀) → (∀ g, ρ' g ∈ RationalAutomorphisms k C') →
  ∀ u : G → ZarhinThetaJacobians.ThetaQuotientGroup T₀ →+ ZarhinThetaJacobians.ThetaQuotientGroup T₀,
    (∀ (x : G) (X X₁ : T₀.M), (i X₁ : C₀.Dv) = B.HDiv.push (ka (ρ x)) (i X : C₀.Dv) →
      u x (ZarhinThetaJacobians.cl T₀ X) = ZarhinThetaJacobians.cl T₀ X₁) →
  ∀ ε : G → ℤ, (∀ g g', ε (g * g') = ε (g' * g)) → (∀ g, ε g⁻¹ = ε g) →
    (∀ g : G, ∑ g' : G, ε g' * ε (g'⁻¹ * g) = Fintype.card G * ε g) →
  ∀ t : Fin (r + 1),
    (∀ (g : G) (V V' : C'.CurvePlace₂) (X X₁ : T₀.M), pr t (π' V - π' V') = ZarhinThetaJacobians.cl T₀ X →
      (i X₁ : C₀.Dv) = B.HDiv.push (ka (ρ g)) (i X : C₀.Dv) →
      pr t (π' (B.HPlace.push (ka (ρ' g)) V) - π' (B.HPlace.push (ka (ρ' g)) V')) = ZarhinThetaJacobians.cl T₀ X₁) →
  ∀ (a : T₀.M) (e : ℕ) (D : C'.Dv), p ^ e • a ∈ T₀.Λ →
    HasThetaPullbackDatum C' T₀ (fun V => ∑ x, ε x • u x (pr t (π' V - π' C'.inf))) a D → D ∉ B.Prin Ω C'.F →
    ∃ ω ∈ Sl p Δ' T π', ω ≠ 0 ∧ ∑ x : G, ((ε x : ℤ) : Ω) • Δ'.sh (ρ' x) ω = (Fintype.card G : Ω) • ω

end PadicSections.G.Mv
