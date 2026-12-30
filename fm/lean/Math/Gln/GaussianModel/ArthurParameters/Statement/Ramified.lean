import Gln.GaussianModel.ArthurParameters.Statement.Reductive

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters
open NumberField IsDedekindDomain MeasureTheory
open scoped AdeleRing InnerProductSpace ComplexConjugate
variable {ι κ n E H : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype n] [DecidableEq n] [Field E] [NumberField E] {C : Cartan ι}
  {v : HeightOneSpectrum (𝓞 E)} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

namespace Unitary
section
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] (π : Γ →* H ≃ₗᵢ[ℂ] H)

def IsIrreducible : Prop := ∀ V : Submodule ℂ H, IsClosed (V : Set H) → (∀ g, ∀ f ∈ V, π g f ∈ V) → V = ⊥ ∨ V = ⊤

def IsWeaklyIn {X : Type} [MeasurableSpace X] (m : Measure X) (act : Γ → X → X) : Prop :=
  ∀ (f : H) (Q : Set Γ), IsCompact Q → ∀ ε > 0, ∃ (k : ℕ) (φ : Fin k → X → ℂ), (∀ j, MemLp (φ j) 2 m) ∧
    ∀ g ∈ Q, ‖⟪f, π g f⟫_ℂ - ∑ j, ∫ x, conj (φ j x) * φ j (act g⁻¹ x) ∂m‖ < ε

def IsTempered : Prop := letI := borel Γ; ∃ m : Measure Γ, m.IsHaarMeasure ∧ IsWeaklyIn π m (· * ·)

def IsSmooth (f : H) : Prop := IsOpen {g | π g f = f}

end

variable {Γ : Subgroup (GL n (v.adicCompletion E))} (π : Γ →* H ≃ₗᵢ[ℂ] H) (wt : n → κ → ℤ) (α : ι → κ → ℤ) (e : ι → Matrix n n ℤ)

def HasIwahoriVector (J : Subgroup Γ) : Prop :=
  ∃ f ≠ 0, ∀ g ∈ J, (∀ a b, Valued.v (g.1.1 a b) < 1 ∨ wt a - wt b ∈ AddSubmonoid.closure (Set.range α)) → π g f = f

def IsGeneric (unipotent : GL n (v.adicCompletion E) → Prop) : Prop :=
  ∃ (ψ : ι → AddChar (v.adicCompletion E) ℂ) (w : H →ₗ[ℂ] ℂ), (∀ i, ψ i ≠ 1) ∧ (∃ f, IsSmooth π f ∧ w f ≠ 0) ∧
    ∀ (u : Γ) (c : ι → v.adicCompletion E), unipotent u → (∀ i a b, wt a = wt b + α i → u.1.1 a b = c i * e i a b) →
      ∀ f, IsSmooth π f → w (π u f) = (∏ i, ψ i (c i)) * w f

end Unitary

open _root_.ArthurParameters.Unitary

def Chevalley.Ramanujan (G : Chevalley C n) : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] (v : HeightOneSpectrum (𝓞 E)) (m : Measure (G.Space E)),
    IsProbabilityMeasure m → SMulInvariantMeasure (G.points 𝔸[E]) _ m →
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (π : G.points (v.adicCompletion E) →* H ≃ₗᵢ[ℂ] H),
    Unitary.IsIrreducible π → IsWeaklyIn π m (G.place v · • ·) → IsGeneric π G.wt (C.A ·) G.e G.IsUnipotent →
      HasIwahoriVector π G.wt (C.A ·) (G.integral v) → IsTempered π

def Split.Ramanujan {D : Datum C κ} (G : Split D n) : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] (v : HeightOneSpectrum (𝓞 E)) (m : Measure (G.Space E)),
    SigmaFinite m → SMulInvariantMeasure (G.points 𝔸[E]) _ m →
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (π : G.points (v.adicCompletion E) →* H ≃ₗᵢ[ℂ] H),
    Unitary.IsIrreducible π → IsWeaklyIn π m (G.place v · • ·) → IsGeneric π G.wt D.root G.e G.IsUnipotent →
      HasIwahoriVector π G.wt D.root (G.integral v) → IsTempered π

def GenericIwahoriTemperedness : Prop := ∀ (ι n : Type) [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] (C : Cartan ι),
  (∀ G : Chevalley C n, G.Ramanujan) ∧ ∀ (κ : Type) [Fintype κ] (D : Datum C κ) (G : Split D n), G.Ramanujan

end ArthurParameters
