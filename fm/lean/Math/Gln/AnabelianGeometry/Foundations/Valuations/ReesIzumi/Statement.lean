import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldReconstruction.FixedFieldStatements
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ModularFunctions.FiniteIndex

noncomputable section

namespace PadicSections
namespace G
namespace MarkedProTwoPresentation

open IsLocalRing

def N5 : Prop := ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] [IsDomain R],
  IsAdicComplete (maximalIdeal R) R → ∃ A B : ℕ, ∀ (f g : R) (a b : ℕ),
    f * g ∈ maximalIdeal R ^ (A * (a + b) + B) → f ∈ maximalIdeal R ^ a ∨ g ∈ maximalIdeal R ^ b

end MarkedProTwoPresentation
end G
end PadicSections

namespace PadicSections
namespace G
namespace CharactersAndValuations

open Classical Finset

abbrev Z2 : Type := ZMod 2

def AlgebraicClosurePlace : Type := {u : ValuationSubring (HE.Cl ℚ) // u ≠ ⊤} ⊕ {c : HE.GK ℚ // TwoAdicTraceWeights.IsComplexConjugation₇ c}

def AlgebraicClosurePlace.Fn (v : AlgebraicClosurePlace) : Prop := v.isLeft = true

def AlgebraicClosurePlace.T2 : AlgebraicClosurePlace → Prop
  | .inl u => u.1.valuation (2 : HE.Cl ℚ) < 1
  | .inr _ => True

def SO (W : Subgroup (HE.GK ℚ)) : AlgebraicClosurePlace → AlgebraicClosurePlace → Prop
  | .inl u, .inl u' => ∃ g ∈ W, HE.act g u.1 = u'.1
  | .inr c, .inr c' => ∃ g ∈ W, g * c.1 * g⁻¹ = c'.1
  | _, _ => False

def D (W : Subgroup (HE.GK ℚ)) (v : AlgebraicClosurePlace) : Subgroup W :=
  Subgroup.closure {g : W | match v with
    | .inl u => HE.act g.1 u.1 = u.1
    | .inr c => g.1 = c.1}

def InertiaSet₂ (W : Subgroup (HE.GK ℚ)) (v : AlgebraicClosurePlace) : Set (D W v) :=
  {g | match v with
    | .inl u => HE.InertAt g.1.1 u.1
    | .inr _ => g = 1}

def dd {H : Type} [Group H] (f : H → Z2) : H → H → Z2 := fun g h => f g + f h + f (g * h)

def cup {H : Type} (α β : H → Z2) : H → H → Z2 := fun g h => α g * β h

def IsLocallyConstantTwoCocycle (H : Type) [Group H] [TopologicalSpace H] (κ : H → H → Z2) : Prop :=
  IsLocallyConstant (Function.uncurry κ) ∧ ∀ g h k, κ h k + κ g (h * k) = κ (g * h) k + κ g h

def IsLocallyConstantCoboundary₂ (H : Type) [Group H] [TopologicalSpace H] (κ : H → H → Z2) : Prop :=
  ∃ f : H → Z2, IsLocallyConstant f ∧ κ = dd f

def iv (W : Subgroup (HE.GK ℚ)) (v : AlgebraicClosurePlace) (κ : D W v → D W v → Z2) : Z2 :=
  if IsLocallyConstantCoboundary₂ (D W v) κ then 0 else 1

def ModTwoCharacters (H : Type) [Group H] [TopologicalSpace H] : Submodule Z2 (H → Z2) :=
  Submodule.span Z2 {f | IsLocallyConstant f ∧ ∀ g h, f (g * h) = f g + f h}

def rs (W : Subgroup (HE.GK ℚ)) (v : AlgebraicClosurePlace) (κ : W → W → Z2) : D W v → D W v → Z2 := fun g h => κ g h

def rs1 (W : Subgroup (HE.GK ℚ)) (v : AlgebraicClosurePlace) (f : W → Z2) : D W v → Z2 := fun g => f g

def IsOrbitRepresentativeSet (W : Subgroup (HE.GK ℚ)) (S : Finset AlgebraicClosurePlace) : Prop :=
  (∀ v ∈ S, ∀ v' ∈ S, SO W v v' → v = v') ∧ ∀ v : AlgebraicClosurePlace, v.T2 → ∃ v' ∈ S, SO W v' v

def OffOrbits (W : Subgroup (HE.GK ℚ)) (S : Finset AlgebraicClosurePlace) (v : AlgebraicClosurePlace) : Prop := ∀ v' ∈ S, ¬ SO W v' v

def UnramifiedOffOrbitsKernel (W : Subgroup (HE.GK ℚ)) (S : Finset AlgebraicClosurePlace) : Subgroup W :=
  ⨅ (U : Subgroup W) (_ : U.Normal ∧ IsOpen (U : Set W) ∧ (∃ m : ℕ, U.index = 2 ^ m) ∧
    ∀ v, OffOrbits W S v → v.Fn → ∀ g ∈ InertiaSet₂ W v, (g : W) ∈ U), U

def FactorsThroughUnramifiedOff (W : Subgroup (HE.GK ℚ)) (S : Finset AlgebraicClosurePlace) (f : W → Z2) : Prop :=
  ∀ g n, n ∈ UnramifiedOffOrbitsKernel W S → f (g * n) = f g

def H1 (W : Subgroup (HE.GK ℚ)) (S : Finset AlgebraicClosurePlace) : Submodule Z2 (W → Z2) :=
  Submodule.span Z2 {f | f ∈ ModTwoCharacters W ∧ FactorsThroughUnramifiedOff W S f}

def ValuationStabilizer (u : ValuationSubring (HE.Cl ℚ)) : Subgroup (HE.GK ℚ) :=
  Subgroup.closure {g | HE.act g u = u}

def N3 : Prop := ∀ W : Subgroup (HE.GK ℚ), TwoAdicTraceWeights.IsOpenContainingConjugations W →
  (∀ v (κ κ' : D W v → D W v → Z2), IsLocallyConstantTwoCocycle (D W v) κ → IsLocallyConstantTwoCocycle (D W v) κ' →
    iv W v (κ + κ') = iv W v κ + iv W v κ') ∧
  (∀ v, ((∀ α ∈ ModTwoCharacters (D W v), (∀ β ∈ ModTwoCharacters (D W v), iv W v (cup α β) = 0) → α = 0) ∧
        (∀ β ∈ ModTwoCharacters (D W v), (∀ α ∈ ModTwoCharacters (D W v), iv W v (cup α β) = 0) → β = 0)) ∧
      Module.finrank Z2 (ModTwoCharacters (D W v)) =
        (match v with
          | .inr _ => 1
          | .inl u => if u.1.valuation (2 : HE.Cl ℚ) = 1 then 2
              else 2 + ((D W v).map W.subtype).relIndex (ValuationStabilizer u.1)) ∧
      (v.Fn → Module.finrank Z2
        (Submodule.span Z2 {α | α ∈ ModTwoCharacters (D W v) ∧ ∀ g ∈ InertiaSet₂ W v, α g = 0}) = 1) ∧
      ∀ κ, v.Fn → IsLocallyConstantTwoCocycle (D W v) κ →
        (∀ g g' h h', g⁻¹ * g' ∈ InertiaSet₂ W v → h⁻¹ * h' ∈ InertiaSet₂ W v → κ g h = κ g' h') → iv W v κ = 0) ∧
  (∀ κ S, IsLocallyConstantTwoCocycle W κ → IsOrbitRepresentativeSet W S → (∀ v, OffOrbits W S v → iv W v (rs W v κ) = 0) →
    ∑ v ∈ S, iv W v (rs W v κ) = 0) ∧
  (∀ κ, IsLocallyConstantTwoCocycle W κ → (∀ v, iv W v (rs W v κ) = 0) → IsLocallyConstantCoboundary₂ W κ) ∧
  ∀ S, IsOrbitRepresentativeSet W S → Finite (H1 W S) ∧
    ∀ α : (v : S) → (D W v.1 → Z2), (∀ v, α v ∈ ModTwoCharacters (D W v.1)) →
      ((∀ χ ∈ H1 W S, ∑ v : S, iv W v.1 (cup (α v) (rs1 W v.1 χ)) = 0) ↔
        ∃ χ ∈ H1 W S, ∀ v : S, α v = rs1 W v.1 χ)

end CharactersAndValuations
end G
end PadicSections

namespace PadicSections
namespace G
namespace RealQuadraticModularity

open Classical Finset NumberField
open scoped commutatorElement

abbrev Fx (W : Subgroup (HE.GK ℚ)) : IntermediateField ℚ (HE.Cl ℚ) := IntermediateField.fixedField W

abbrev Qb : Type := ↥(algebraicClosure ℚ ℂ)

def pu (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (u : ValuationSubring (HE.Cl ℚ)) :
    Ideal (𝓞 (Fx W)) :=
  Ideal.span {x | u.valuation (((x : Fx W) : HE.Cl ℚ)) < 1}

def IsFrobeniusAtValuationSubring (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (g : HE.GK ℚ) (u : ValuationSubring (HE.Cl ℚ)) :
    Prop :=
  u ≠ ⊤ ∧ (∀ a, g a ∈ u ↔ a ∈ u) ∧ ∀ a ∈ u, u.valuation (g a - a ^ Ideal.absNorm (pu W u)) < 1

def cyc (g : HE.GK ℚ) : ℤ_[2] := (cyclotomicCharacter (HE.Cl ℚ) 2 g.toRingEquiv : ℤ_[2])

def AreOddMaximalIdeals (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (St : Finset (Ideal (𝓞 (Fx W)))) : Prop :=
  ∀ 𝔮 ∈ St, 𝔮.IsMaximal ∧ (2 : 𝓞 (Fx W)) ∉ 𝔮

def Lc (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] {R : Type} [CommRing R] (κ : ℤ_[2] →+* R)
    (St : Finset (Ideal (𝓞 (Fx W)))) (r : W →* GL (Fin 2) R) : Prop :=
  (∀ g : W, (r g : Matrix (Fin 2) (Fin 2) R).det = κ (cyc g.1)) ∧
    ∀ u, TwoAdicTowerPoints.IsOddPlace u → (pu W u ∉ St → ∀ i : W, HE.InertAt i.1 u → r i = 1) ∧
      (pu W u ∈ St → ∃ h : GL (Fin 2) R, ∀ g : W, HE.act g.1 u = u → ∃ b : R,
        (r g : Matrix (Fin 2) (Fin 2) R) =
          (h : Matrix (Fin 2) (Fin 2) R) * !![1, 0; b, κ (cyc g.1)] *
            ((h⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R))

def IsMultiplicativeSystem (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (N : ℕ) (x : Ideal (𝓞 (Fx W)) → Qb) : Prop :=
  x ⊤ = 1 ∧ (∀ 𝔫, ¬ IsCoprime 𝔫 (Ideal.span {(N : 𝓞 (Fx W))}) → x 𝔫 = 0) ∧
    ∀ 𝔭 𝔫 : Ideal (𝓞 (Fx W)), 𝔭.IsMaximal → (N : 𝓞 (Fx W)) ∉ 𝔭 →
      ‖((x 𝔭 : Qb) : ℂ)‖ ≤ (Ideal.absNorm 𝔭 : ℝ) + 1 ∧ (¬ 𝔭 ∣ 𝔫 → x (𝔭 * 𝔫) = x 𝔭 * x 𝔫) ∧
        x 𝔭 * x (𝔭 * 𝔫) = x (𝔭 ^ 2 * 𝔫) + (Ideal.absNorm 𝔭 : Qb) * x 𝔫

def sr (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (x : Ideal (𝓞 (Fx W)) → Qb)
    (k : HilbertQuasimodularForms.T (Fx W) → ℕ) (𝔞 : Ideal (𝓞 (Fx W))) (n : ℕ) (ν : 𝓞 (Fx W)) : ℂ :=
  if HilbertQuasimodularForms.Pos ν ∧ ν ∈ 𝔞 ∧ (n : 𝓞 (Fx W)) ∣ ν - 1 then
    ((x (Ideal.span {ν} / 𝔞) : Qb) : ℂ) * ∏ τ : HilbertQuasimodularForms.T (Fx W), ((τ (ν : Fx W) : ℝ) : ℂ) ^ k τ
  else 0

def EigensystemSetClause (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (N : ℕ) (M : Ideal (𝓞 (Fx W)) → ℕ) (d : ℕ)
    (Y : Finset (Ideal (𝓞 (Fx W)) → Qb)) : Prop :=
  ∀ x ∈ Y, IsMultiplicativeSystem W N x ∧ (∀ σ : Qb ≃+* Qb, ⇑σ ∘ x ∈ Y) ∧
    (∀ 𝔫, IsIntegral ℤ ((Ideal.absNorm 𝔫 : Qb) ^ d * x 𝔫)) ∧
    ∃ k : HilbertQuasimodularForms.T (Fx W) → ℕ, (∀ τ, k τ ≤ d) ∧ ∀ 𝔞 : Ideal (𝓞 (Fx W)), 𝔞 ≠ ⊥ →
      ∀ n ∈ ({1, N} : Finset ℕ),
        HilbertQuasimodularForms.IsHilbertModular (HilbertQuasimodularForms.Γ (Fx W) (M 𝔞)) (fun τ => 2 + 2 * (k τ : ℤ)) (HilbertQuasimodularForms.ev (sr W x k 𝔞 n))

def N1 : Prop := ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (j2 : Qb →+* PadicAlgCl 2)
  (St : Finset (Ideal (𝓞 (Fx W)))) (N : ℕ), TwoAdicTraceWeights.IsOpenContainingConjugations W → AreOddMaximalIdeals W St →
  Even (Module.finrank ℚ (Fx W)) → Even #St → 4 ∣ N → N ≠ 0 → (∀ 𝔮 ∈ St, (N : 𝓞 (Fx W)) ∈ 𝔮) →
  ∃ (b : ℕ) (c C : ℝ) (M : Ideal (𝓞 (Fx W)) → ℕ), 1 ≤ b ∧ 0 < c ∧ (∀ 𝔞, M 𝔞 ≠ 0) ∧
    ∀ d : ℕ, 1 ≤ d → ∃ X Y : Finset (Ideal (𝓞 (Fx W)) → Qb), X ⊆ Y ∧
      c * (d : ℝ) ^ (2 * Module.finrank ℚ (Fx W)) ≤ #X ∧
      (#Y : ℝ) ≤ C * (d : ℝ) ^ (2 * Module.finrank ℚ (Fx W)) ∧ EigensystemSetClause W N M d Y ∧
      ∀ x ∈ X, ∃ (E : IntermediateField ℚ_[2] (PadicAlgCl 2)) (_ : FiniteDimensional ℚ_[2] E)
        (r : W →* GL (Fin 2) E), Continuous r ∧
        Lc W ((algebraMap ℚ_[2] E).comp PadicInt.Coe.ringHom) St r ∧
        (∃ g g' : W, (r ⁅g, g'⁆ : Matrix (Fin 2) (Fin 2) E).trace ≠ 2) ∧
        (∀ g : W, ‖(((r g : Matrix (Fin 2) (Fin 2) E).trace - 2 : E) : PadicAlgCl 2)‖ ^ b ≤
          ‖(2 : PadicAlgCl 2)‖) ∧
        ∀ (g : W) (u : ValuationSubring (HE.Cl ℚ)), IsFrobeniusAtValuationSubring W g.1 u → (N : 𝓞 (Fx W)) ∉ pu W u →
          (((r g : Matrix (Fin 2) (Fin 2) E).trace : E) : PadicAlgCl 2) = j2 (x (pu W u))

inductive RealQuadraticChain : Subgroup (HE.GK ℚ) → Subgroup (HE.GK ℚ) → Prop
  | refl (W : Subgroup (HE.GK ℚ)) : RealQuadraticChain W W
  | step {W W' W'' : Subgroup (HE.GK ℚ)} : RealQuadraticChain W W' → W'' ≤ W' → W''.relIndex W' = 2 → TwoAdicTraceWeights.IsOpenContainingConjugations W'' →
      RealQuadraticChain W W''

def NP (W : Subgroup (HE.GK ℚ)) (S : Set (ValuationSubring ℚ)) (r : W →* GL (Fin 2) ℤ_[2]) : Prop :=
  TwoAdicTraceWeights.IsOpenContainingConjugations W ∧ S.Finite ∧ Continuous r ∧ (∀ g, TwoAdicTraceWeights.M2 (r g) ∧ TwoAdicTraceWeights.IsCyclotomicDeterminant g.1 (r g)) ∧
  (∀ (g : W) (u : ValuationSubring (HE.Cl ℚ)), TwoAdicTowerPoints.IsOddPlace u → HE.InertAt g.1 u →
    (r g).1.trace ^ 2 = 4 ∧ (UnramifiedTowerFamily.Off S u → r g = 1)) ∧
  (∃ (g : W) (u : ValuationSubring (HE.Cl ℚ)), TwoAdicTowerPoints.IsOddPlace u ∧ HE.InertAt g.1 u ∧ r g ^ 2 ≠ 1) ∧
  ∀ (p f : ℕ) (g : W) (u : ValuationSubring (HE.Cl ℚ)), p.Prime → 1 ≤ f → UnramifiedTowerFamily.Off S u →
    HE.Fr p g.1 u f → ∃ a : ℤ, (r g).1.trace = (a : ℤ_[2]) ∧ a ^ 2 ≤ 4 * (p : ℤ) ^ f

def ArisesFromEllipticCurve (W : Subgroup (HE.GK ℚ)) (r : W →* GL (Fin 2) ℤ_[2]) : Prop :=
  ∃ (C : WeierstrassCurve.Affine (HE.Cl ℚ)) (P : ℕ → Fin 2 → C.Point), C.Δ ≠ 0 ∧
    (∀ g ∈ W, C.map (g : HE.Cl ℚ →+* HE.Cl ℚ) = C) ∧ TwoAdicTraceWeights.Tq P ∧ ∀ g : W, TwoAdicTraceWeights.ActsByTwoAdicMatrix P ⇑g.1 (r g)

def IsRationalFrobeniusTrace (W W' : Subgroup (HE.GK ℚ)) [NumberField (Fx W')] (r : W →* GL (Fin 2) ℤ_[2]) (N : ℕ)
    (x : Ideal (𝓞 (Fx W')) → Qb) : Prop :=
  (∀ 𝔫, ∃ q : ℚ, ((x 𝔫 : Qb) : ℂ) = q) ∧
    ∀ (g : W) (u : ValuationSubring (HE.Cl ℚ)), g.1 ∈ W' → IsFrobeniusAtValuationSubring W' g.1 u → (N : 𝓞 (Fx W')) ∉ pu W' u →
      ∃ q : ℚ, ((x (pu W' u) : Qb) : ℂ) = q ∧ (((r g : Matrix (Fin 2) (Fin 2) ℤ_[2]).trace : ℚ_[2]) = q)

def N2 : Prop := ∀ (W : Subgroup (HE.GK ℚ)) (S : Set (ValuationSubring ℚ)) (r : W →* GL (Fin 2) ℤ_[2]),
  NP W S r → ∀ (W' : Subgroup (HE.GK ℚ)) [NumberField (Fx W')] (N M : ℕ) (x : Ideal (𝓞 (Fx W')) → Qb),
  RealQuadraticChain W W' → 2 ≤ Module.finrank ℚ (Fx W') → N ≠ 0 → 4 ∣ N → M ≠ 0 → IsMultiplicativeSystem W' N x → IsRationalFrobeniusTrace W W' r N x →
  HilbertQuasimodularForms.IsHilbertModular (HilbertQuasimodularForms.Γ (Fx W') M) (fun _ => 2) (HilbertQuasimodularForms.ev (sr W' x 0 ⊤ N)) → ArisesFromEllipticCurve W r


end RealQuadraticModularity
end G
end PadicSections
