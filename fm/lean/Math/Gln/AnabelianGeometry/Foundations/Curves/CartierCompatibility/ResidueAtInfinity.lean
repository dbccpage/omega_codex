import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierCompatibility.JacobsonLogarithmicDerivative

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem derivation_residue_infinity_mul (hKa : KodairaSpencerStatement) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) (L : IntermediateField K Ω)
    (D : Ω → Ω) (δ : C.F → C.F) (hkL : k0 K k Ω ≤ L) (hDer : DerOn L.toSubfield D)
    (hLf : IsDerivationLiftToFunctions C L D δ) (hk : ∀ f ∈ C.FunctionSubfieldOver (k0 K k Ω), δ f = 0) (y h : C.F) (hy : y ∈ C.FunctionSubfieldOver L)
    (hh : h ∈ C.FunctionSubfieldOver (k0 K k Ω)) : D (Δ.rs C.inf (y * h)) = Δ.rs C.inf (δ y * h) := by
  have hPt : C.IsRationalPointOver ⊥ C.inf := hC.2.2.2.2.2.2.2.1
  obtain ⟨τ, hτ, hτu⟩ := hPt.1
  have hτk : τ ∈ C.FunctionSubfieldOver (k0 K k Ω) := FL_monotone_of_le C bot_le hτ
  have hτL : τ ∈ C.FunctionSubfieldOver L := FL_monotone_of_le C hkL hτk
  have hCa := cartierOperatorStatement_of_derivation derivationStatementTwo_holds p K k Ω hp hU C hC Δ
  have hrs : ∀ w : C.F, Δ.rs C.inf w = C.cf C.inf τ 1 (w / Δ.dr τ) := fun w =>
    (hCa.2.2.2.2.2.2 C.inf w).2 τ hτu
  have hdτ : Δ.dr τ ∈ C.FunctionSubfieldOver (k0 K k Ω) :=
    ((derivationStatementTwo_holds p K k Ω hp hU C hC Δ).2.2.2 (k0 K k Ω)).2 τ hτk
  set c := h / Δ.dr τ with hc
  have hck : c ∈ C.FunctionSubfieldOver (k0 K k Ω) := Subfield.div_mem _ hh hdτ
  have hcL : c ∈ C.FunctionSubfieldOver L := FL_monotone_of_le C hkL hck
  have hdl : δ (y * c) = c * δ y := by
    rw [(hLf.1 y hy c hcL).2.2, hk c hck]; ring
  have h5 := (hKa p K k Ω hp hU C hC Δ L D hDer).2.2.2.2 δ C.inf τ 1 hLf
    (rationalPoint_infinity hp hU hC L) hτL hτu (hk τ hτk) (y * c) (Subfield.mul_mem _ hy hcL)
  rw [hrs, hrs, mul_div_assoc, ← h5, hdl, mul_div_assoc, mul_comm c]

end PadicSections.G.Mv
