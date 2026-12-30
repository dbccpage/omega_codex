import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part07

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym
open IntermediateField Module

section
variable (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]

def padicSubfield (B : Finset F) : Subfield F :=
  Subfield.closure (B ∪ Set.range fun c : ℚ_[p] => algebraMap (PadicAlgCl p) F (algebraMap _ _ c))

def inertialOver (L : Subfield F) : Set (RingAut F) :=
  {γ | (∀ z ∈ L, γ z = z) ∧ ∀ c : PadicAlgCl p, ‖c‖ ≤ 1 →
    ∃ c', γ (algebraMap _ F c) = algebraMap _ F c' ∧ ‖c' - c‖ < 1}

variable {p}

def Tails (Γ : Set (RingAut F)) (C : IntermediateField (PadicAlgCl p) F) (d : RingAut F)
    (N n : ℕ) : Prop :=
  p ∣ N ∧ ∃ r ∈ C, ∃ w ∈ C, ∃ U : ValuationSubring F,
    (∀ c : PadicAlgCl p, (algebraMap _ F c ∈ U ↔ ‖c‖ ≤ 1) ∧
      (‖c‖ ≤ 1 → U.valuation (r - algebraMap _ F c) = 1)) ∧
    w ∈ U ∧ U.valuation (w ^ p - w - r ^ 2) < 1 ∧ d r = r ∧
    U.valuation ((d ^ (N / p)) w - w - 1) < 1 ∧ (∀ a ∈ C, a ∈ U → (d ^ (N / p)) a ∈ U) ∧
    (∀ a : ℕ, (∀ z ∈ C, z ∈ U → (d ^ a) z ∈ U) → N / p ∣ a) ∧
    ∃ γ : Fin n → Γ, ∀ i k, i ≠ k → ∃ σ ∈ Γ, ∃ a : Fin n → ℕ,
      ¬ a i ≡ a k [MOD p ^ N.factorization p] ∧
      ∀ s, ∀ z ∈ C, z ∈ U → U.valuation ((d ^ a s * (γ s * σ * (γ s).1⁻¹)) z - z) < 1

end

def CyclicRigidity : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F] [IsAlgClosed F]
    (L : Subfield F) (B₀ : Finset F) (Y : Fin 1 → IntermediateField (PadicAlgCl p) F) (y : F) (ζ : L)
    (d : F ≃ₐ[L] F) (N n : ℕ) (θ : ℂ_[p]) (π : (F ≃ₐ[L] F) → PadicAlgCl p → PadicAlgCl p)
    (τ : (F ≃ₐ[L] F) → End ℂ_[p] (ProPGrothendieck.AbsoluteGenusZero.CurveHomProduct p Y))
    (η : (F ≃ₐ[L] F) →* End ℂ_[p] ((τ d).eigenspace θ)),
    p ≠ 2 → Irreducible (Polynomial.cyclotomic N ℚ_[p]) → L = padicSubfield p B₀ →
    Y 0 = adjoin _ (insert y L) → ProPGrothendieck.Cv (Y 0) ∅ → y ≠ 0 → y ^ N ∈ L → IsPrimitiveRoot ζ N →
    IsPrimitiveRoot θ N → π d = id → d y = ζ * y →
    (∀ γ, ProPGrothendieck.AbsoluteGenusZero.IsCurvePermutingAction Y (π γ) 1 (fun _ => γ.toRingEquiv) (τ γ) ∧ ∀ l, (η γ l).1 = τ γ l) → n ≠ 0 →
    (∀ i : ℕ, ¬ p ∣ i → finrank ℂ_[p] ((τ d).eigenspace (θ ^ i)) ≤ n) →
    Tails (inertialOver p L) (Y 0) d.toRingEquiv N n →
    Algebra.adjoin ℂ_[p] (Set.range η) = ⊤ ∧
      ∀ (Ω : Type) [Field Ω] [Algebra (PadicAlgCl p) Ω] [IsAlgClosed Ω] (r : ℕ)
        (C : Fin r → IntermediateField (PadicAlgCl p) Ω) ε B,
        ProPGrothendieck.AbsoluteGenusZero.IsCurveMotiveRealization C π η (Subfield.closure {θ}) ε B →
        ∃ A ∈ Submodule.span ℂ_[p] B, A ≠ 0 ∧ ∃ (J : Finset F) (J' : Finset Ω), ∀ g s ρ s' ρ',
          ProPGrothendieck.AbsoluteGenusZero.IsCurvePermutingAction Y g 1 s ρ → ProPGrothendieck.AbsoluteGenusZero.IsCurvePermutingAction C g 1 s' ρ' → (∀ z ∈ J, s 0 z = z) →
          (∀ i, ∀ z ∈ J', z ∈ C i → s' i z = z) → ∀ l l', l'.1 = ρ l.1 → A l' = ρ' (A l)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym
