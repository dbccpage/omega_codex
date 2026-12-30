import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.LocalMatching
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryLift.LiftStatements
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.HeckePolynomials
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.GlobalJacquetLanglands
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.Defs
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open WeilDeligneTheory (Mat)
open DefiniteUnitaryGroup (FiniteAdelicUnitaryGroup₄ LocalUnitarySubgroup₂ RationalPoints prG jG Datum Frame Hyp Spl Comp Const HasNonzeroFixedVector IsHighestWeightRep act IsUnramifiedTwist IsConjugateRep)
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange
def IsConjugateSelfDual₂ {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ} (τ : Cusp E (Fin N)) : Prop :=
  τ.cj (IsCMField.complexConj E).toRingEquiv = τ.dual
abbrev t1 {Γ κ : Type} [Group Γ] [Fintype κ] [DecidableEq κ] : Γ →* Matrix κ κ ℂ := 1
section
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B] {N : ℕ}
  {C : AutomorphyLiftingStatement.AdConj E} (A : UnitaryTraceComparison.Arch N (E := E) B)
structure HighestWeightDatum where
  a : (E →+* ℂ) → Fin N → ℤ
  anti : ∀ τ, Antitone (a τ)
  cj : ∀ τ i, a (ComplexEmbedding.conjugate τ) i = -a τ i.rev
  d : A.I → ℕ
  ξ : ∀ i, GL (Fin N) ℂ →* Mat (d i) ℂ
  hw : ∀ i, IsHighestWeightRep (a (A.φ i)) (ξ i)
variable {A}
abbrev HighestWeightDatum.κ (l : HighestWeightDatum A) : Type := ∀ i, Fin (l.d i)
def HighestWeightDatum.ρ (l : HighestWeightDatum A) : unitary B →* Matrix l.κ l.κ ℂ :=
  DefiniteUnitaryGroup.piHom fun i => (l.ξ i).comp ((Units.map (A.ψ i).toMonoidHom).comp Unitary.toUnits)
variable (C) in
def AlgebraicAutomorphicForms (l : HighestWeightDatum A) : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ) := Submodule.span ℂ {F | (∀ γ g, F (jG B C γ * g) = l.ρ γ *ᵥ F g) ∧
  ∃ U : Subgroup (FiniteAdelicUnitaryGroup₄ B C), IsOpen (U : Set (FiniteAdelicUnitaryGroup₄ B C)) ∧ ∀ u ∈ U, act t1 u F = F}
def ConstA (l : HighestWeightDatum A) (π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ)) : Prop := π ≤ AlgebraicAutomorphicForms C l ∧ π ≠ ⊥ ∧
  (∀ g, ∀ f ∈ π, act t1 g f ∈ π) ∧ ∀ π' ≤ π, (∀ g, ∀ f ∈ π', act t1 g f ∈ π') → π' = ⊥ ∨ π' = π
variable {κ : Type} [Fintype κ] [DecidableEq κ]
def LocalJacquetLanglandsComponent (π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → κ → ℂ)) (w : Pl E) (σ : Rp (GLv (Fin N) w)) : Prop := AutomorphicRepresentationsGL.SC σ ∧
  ∃ (d : ℕ) (r : (DefiniteUnitaryGroup.LocalAlgebraAt B w)ˣ →* Mat d ℂ), SimpleTraceFormula.IsIrreducibleSmoothDivisionRep r ∧ SimpleTraceFormula.JLs (v := w) (fun g => (r g).trace) σ ∧
    ∃ j : (Fin d → ℂ) →ₗ[ℂ] (FiniteAdelicUnitaryGroup₄ B C → κ → ℂ), j ≠ 0 ∧ (∀ y, j y ∈ π) ∧
      ∀ g ∈ LocalUnitarySubgroup₂ B C w, ∀ y, j (r (prG C w g) *ᵥ y) = act t1 g (j y)
structure IsUnitaryBaseChangeOf (S : Finset (Pl E)) (a : (E →+* ℂ) → Fin N → ℤ) (π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → κ → ℂ))
    (Pi : Cusp E (Fin N)) : Prop where
  unit : Pi.Unitary
  conjSelfDual₂ : IsConjugateSelfDual₂ Pi
  wt : Pi.Wt a
  split : ∀ w ∉ S, AutomorphyLiftingStatement.conjPlace E w ≠ w → ∀ ψ : Spl B N w, ∃ σ, Comp t1 π ψ σ ∧ Pi.IsLoc w σ
  div : ∀ w ∈ S, ∀ σ : Rp (GLv (Fin N) w), LocalJacquetLanglandsComponent π w σ → Pi.IsLoc w σ
  inert : ∀ w, AutomorphyLiftingStatement.conjPlace E w = w → (∃ H, Hyp B N C w H ∧ HasNonzeroFixedVector t1 π H) → (Pi.loc w).Sph
end
def ForAllDivisionAlgebraData (P : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (B : Type) [DivisionRing B] [Algebra E B]
    [StarRing B] [StarModule E B] [FiniteDimensional E B] (N : ℕ) (C : AutomorphyLiftingStatement.AdConj E) (S : Finset (Pl E)),
    UnitaryTraceComparison.Arch N (E := E) B → Prop) : Prop :=
  ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (B : Type) [DivisionRing B] [Algebra E B]
    [StarRing B] [StarModule E B] [FiniteDimensional E B] (N : ℕ) (C : AutomorphyLiftingStatement.AdConj E) (S : Finset (Pl E))
    (A : UnitaryTraceComparison.Arch N (E := E) B), UnitaryLift.Unr E → Odd N → 1 < N → Datum B N C S → P E B N C S A
def UnitaryBaseChangeAscent : Prop := ForAllDivisionAlgebraData fun _ _ _ _ _ _ _ _ _ _ N C S A => ∀ (l : HighestWeightDatum A) π, ConstA (C := C) l π →
  (∃ w ∈ S, ∃ σ : Rp (GLv (Fin N) w), LocalJacquetLanglandsComponent π w σ) → ∃ Pi, IsUnitaryBaseChangeOf S l.a π Pi
def UnitaryBaseChangeDescent : Prop := ForAllDivisionAlgebraData fun E _ _ _ B _ _ _ _ _ N C S A => ∀ (l : HighestWeightDatum A) (Pi : Cusp E (Fin N)), Pi.Unitary → IsConjugateSelfDual₂ Pi →
  Pi.Wt l.a → (∀ w ∈ S, AutomorphicRepresentationsGL.SC (Pi.loc w)) → (∀ w, AutomorphyLiftingStatement.conjPlace E w = w → (Pi.loc w).Sph) →
  ∃ π, ConstA (C := C) l π ∧ IsUnitaryBaseChangeOf S l.a π Pi ∧ (∀ w ∈ S, LocalJacquetLanglandsComponent π w (Pi.loc w)) ∧
    ∀ w, AutomorphyLiftingStatement.conjPlace E w = w → ∀ H, Hyp B N C w H → HasNonzeroFixedVector t1 π H
def Mult1U : Prop := ForAllDivisionAlgebraData fun E _ _ _ B _ _ _ _ _ N C S _ => ∀ π, Const (RationalPoints B C) (UnitarySimilitudeShimura.tr1 _) π →
  (∀ w ∈ S, ∃ σ : Rp (GLv (Fin N) w), LocalJacquetLanglandsComponent π w σ) →
  (∀ w, AutomorphyLiftingStatement.conjPlace E w = w → ∃ H, Hyp B N C w H ∧ HasNonzeroFixedVector t1 π H) → UnitarySimilitudeShimura.MultOne C (UnitarySimilitudeShimura.tr1 _) π ∧ UnitarySimilitudeShimura.Gen C N (UnitarySimilitudeShimura.tr1 _) π
def UnitaryBasicFacts : Prop := ForAllDivisionAlgebraData fun E _ _ _ B _ _ _ _ _ N C S A =>
  (∀ a : (E →+* ℂ) → Fin N → ℤ, (∀ τ, Antitone (a τ)) → (∀ τ i, a (ComplexEmbedding.conjugate τ) i = -a τ i.rev) →
    ∃ l : HighestWeightDatum A, l.a = a) ∧ (∃ F : Frame N B C S, ∀ w, AutomorphyLiftingStatement.conjPlace E w = w → Hyp B N C w (F.K ⊓ LocalUnitarySubgroup₂ B C w)) ∧
  (∀ l : HighestWeightDatum A, AlgebraicAutomorphicForms C l ≤ sSup {π | ConstA l π}) ∧
  ∀ (l : HighestWeightDatum A) (π π' : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ)), ConstA l π → ConstA l π' → ∀ w ∈ S,
    ∀ σ : Rp (GLv (Fin N) w), LocalJacquetLanglandsComponent π w σ → ∀ (d : ℕ) (ρ : FiniteAdelicUnitaryGroup₄ B C →* Mat d ℂ) (j j' : (Fin d → ℂ) →ₗ[ℂ] (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ)),
    Function.Injective j → Function.Injective j' → 0 < d → (∀ y, j y ∈ π ∧ j' y ∈ π') →
    (∀ g ∈ DefiniteUnitaryGroup.LocalReducedNormUnitSet B N C w, ∀ y, j (ρ g *ᵥ y) = act t1 g (j y) ∧ j' (ρ g *ᵥ y) = act t1 g (j' y)) →
    ∃ σ' : Rp (GLv (Fin N) w), LocalJacquetLanglandsComponent π' w σ' ∧ IsUnramifiedTwist σ' σ
def ExB : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ) (C : AutomorphyLiftingStatement.AdConj E) (S : Finset (Pl E)),
  UnitaryLift.Unr E → Odd N → 1 < N → S.Nonempty → (∀ w ∈ S, AutomorphyLiftingStatement.conjPlace E w ≠ w ∧ AutomorphyLiftingStatement.conjPlace E w ∈ S) →
  ∃ (B : Type) (_ : DivisionRing B) (_ : Algebra E B) (_ : StarRing B) (_ : StarModule E B) (_ : FiniteDimensional E B),
    Datum B N C S ∧ Nonempty (UnitaryTraceComparison.Arch N (E := E) B)
def ClozelU : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (N : ℕ) (Pi : Cusp E (Fin N)) a,
  UnitaryLift.Unr E → Odd N → 1 < N → Pi.Unitary → IsConjugateSelfDual₂ Pi → Pi.Wt a → (∃ w, AutomorphyLiftingStatement.conjPlace E w ≠ w ∧ AutomorphicRepresentationsGL.SC (Pi.loc w)) →
  (∀ w, AutomorphyLiftingStatement.conjPlace E w = w → (Pi.loc w).Sph) →
  (∀ s : ℂ ≃+* ℂ, ∃ Pi' : Cusp E (Fin N), Pi'.Unitary ∧ IsConjugateSelfDual₂ Pi' ∧
    Pi'.Wt (fun τ => a (s.symm.toRingHom.comp τ)) ∧ (∀ w, AutomorphyLiftingStatement.conjPlace E w ≠ w → IsConjugateRep s (Pi.loc w) (Pi'.loc w)) ∧
    ∀ w, AutomorphyLiftingStatement.conjPlace E w = w → ∀ α, AutomorphicRepresentationsGL.HeckeM (Pi.loc w) α → AutomorphicRepresentationsGL.HeckeM (Pi'.loc w) (s ∘ α)) ∧
  ∃ M : Subfield ℂ, FiniteDimensional ℚ M ∧ ∀ w α, AutomorphicRepresentationsGL.HeckeM (Pi.loc w) α → ∀ j, (AutomorphicRepresentationsGL.ms α).esymm j ∈ M
def ULiftK : Prop := ∀ n : ℕ, 1 ≤ n → ∃ k0 : ℕ, ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E], UnitaryLift.Unr E →
  ∀ (κ : ℝ) (ψ : UnitaryLift.UnramifiedTraceCharacter E) (m : UnitaryLift.BorelRadicalQuotientMeasure E n) (σ0 : UnitaryLift.Sigma0 ψ n κ) (a : AutomorphicRepresentationsGL.CP E → ℤ) (k : AutomorphicRepresentationsGL.CP E → ℕ),
  (∀ w, k0 ≤ k w) → (∀ w, UnitaryWhittaker.InfChar (σ0.re w) fun i => UnitaryLift.apL n (a w) (k w) (UnitaryLift.ixE n i)) →
  ∀ σ 𝒲 z, UnitaryLift.InT m σ0 σ 𝒲 z → ∃ τ, UnitaryLift.IsLift 𝒲 a k τ
end UnitaryBaseChange
