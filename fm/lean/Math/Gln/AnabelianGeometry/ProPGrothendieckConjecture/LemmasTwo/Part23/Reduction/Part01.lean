import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Reduction.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Reduction.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part02.Reduction.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Reduction.Part03

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.IrreducibleMotivesCurve
open Filter Topology Module ProPGrothendieck.CuspidalExtension AbsoluteGrothendieck.MarkedGraphOfGroups ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {K Ω P E : Type} [Field K] [Field Ω] [Algebra K Ω] [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E] (X : Mx (cy p K Ω) g n P E)
abbrev HasMotivicLayers₂ : Prop := CurveTowers.A.CompletedCyclicLayersMotivic p (CuspGroups₄ X.S) X.j.toMonoidHom X.π.toMonoidHom
def Mw : Prop := ∀ (O : OpenSubgroup P) (ψ : O →* ℂ_[p]) (Γ : Subgroup E) (H : Submodule ℂ_[p] (ψ.ker → ℂ_[p])) (η : Γ →* End ℂ_[p] H), IsLocallyConstant ψ → (∀ e, e ∈ Γ ↔ ∀ x : O, ∃ y : O, G.ActionSendsTo X e x y ∧ ψ y = ψ x) →
  (∀ l, l ∈ H ↔ l ∈ AbsoluteGenusZero.PadicComplexHoms p {x : ψ.ker | x.1.1 ∈ ⋃₀ CuspGroups₄ X.S} ∧ ∀ (d : O) x, l (MulAut.conjNormal d x) = ψ d * l x) → (∀ (e : Γ) (l : H) (x y : ψ.ker), G.ActionSendsTo X e x.1 y.1 → (η e l).1 y = l.1 x) → H ≠ ⊥ → Algebra.adjoin ℂ_[p] (Set.range η) = ⊤ →
  ∃ (Δ : Type) (_ : Group Δ) (_ : TopologicalSpace Δ) (_ : IsTopologicalGroup Δ) (_ : CompactSpace Δ) (f : Δ →* Γ), Continuous f ∧ Function.Surjective f ∧ AbsoluteGenusZero.IsCutOutOfCurves (fun e => X.π (f e)) (η.comp f) (Subfield.closure (Set.range ψ))
def OnlyCuspsFiniteOrbits [IsTopologicalGroup P] : Prop := ∀ z, (∀ᶠ e in 𝓝 1, ∃ q, e * X.j z * e⁻¹ ∈ (Cyc (q * z * q⁻¹)).map X.j.toMonoidHom) → z ∈ ⋃₀ CuspGroups₄ X.S
end
def IrreducibleMotivesGiveCurve : Prop := Z.A0 fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X => HasMotivicLayers₂ X → OnlyCuspsFiniteOrbits X → ∀ ι, G.TripodAuxCondition X ι → IsLocalCurveAction X ι (CuspGroups₄ X.S) id
def CurvesAreMembers : Prop := Z.A0 fun p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X => SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p {p} (CuspGroups₄ X.S) X.j.toMonoidHom X.π.toMonoidHom → HasMotivicLayers₂ X ∧ OnlyCuspsFiniteOrbits X ∧ ∀ ι, G.TripodAuxCondition X ι
def ForallIrreducibleMotiveData (T : ∀ (p : ℕ) [Fact p.Prime] (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) (E : Type) [Group E] [TopologicalSpace E] (k : ℕ), CuspidalGraphOfGroups Y.Q k 0 → (E →* MulAut Y.Q) → Set (E × AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicAbsGaloisGroup p) → Prop → Prop) : Prop := SO.FiniteOrbits₃.ForallSurfaceGroupGraphs fun p _ Y k G =>
  ∀ (K Ω E : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [Group E] [TopologicalSpace E] [Pf E] (X : Mx (cy p K Ω) Y.g 0 Y.Q E) ι (α : E →* MulAut Y.Q), X.S.a = Y.a → X.S.b = Y.b →
    (∀ e q, X.j (α e q) = e * X.j q * e⁻¹) → (∀ v, IsLocalCurveAction X ι (MarkedSurfaceGroups.VertexEdgeMarkGroups G v) Subtype.val) → Mw X → T p Y E k G α (PairsOverPlace X.π.toMonoidHom ι) (OnlyCuspsFiniteOrbits X)
def ActionNotSoluble : Prop := CurveAtEachPlace.ForallTailData fun p _ _ _ _ _ _ _ α _ _ => NotSolubleOnSomeLayer p α.range
def StartsAndBallsOnLayers : Prop := CurveAtEachPlace.ForallTailData fun p _ Y _ _ _ _ G α P _ => ∀ η (N : OpenSubgroup Y.Q) v, CurvesOverTowers.IsCompatibleRootsOfUnity₃ 2 η → ∃ U ≤ N, ∀ O : OpenSubgroup Y.Q, SubgroupPairLayerCondition p U.toSubgroup O → ∃ l : O.toSubgroup →* Multiplicative ℤ_[p], V.FirstGraphReductionCondition G l ∧
  ∀ A ∈ LayerVertexGroups G O.toSubgroup, V.HasSimpleZerosOnCurveWithGroup G α P l A fun _ W e r => e.Surjective ∧ (A = O.toSubgroup ⊓ G.D v → V.ZeroValuesNotAffine W η e r)
def FirstMarkedMotiveStatement : Prop := CurveAtEachPlace.ForallTailData fun p _ Y _ _ _ _ G α P _ => ∀ (N : OpenSubgroup Y.Q) v, ∃ U ≤ N, ∀ O : OpenSubgroup Y.Q, SubgroupPairLayerCondition p U.toSubgroup O → ∃ (l₀ : O.toSubgroup →* Multiplicative ℤ_[p]) (n : ℕ), Continuous l₀ ∧ ∀ l : O.toSubgroup →* Multiplicative ℤ_[p], Continuous l →
  (∀ y, (p : ℤ_[p]) ^ n ∣ (l y).toAdd - (l₀ y).toAdd) → (∀ i g (y : O.toSubgroup), g * y.1 * g⁻¹ ∈ Cyc (G.c i) → l y = 1 → y = 1) ∧ ∀ b ≠ 0, ∀ᶠ m in atTop, Tm G α P l m (O.toSubgroup ⊓ G.D v) b
def J5 : Prop := Z.A0 fun p _ _ n _ Ω P E _ _ _ _ _ _ _ _ X => n = 0 → Mw X → ∀ (ι : Ω →+* Qb p) (α : E →* MulAut P) (O : OpenSubgroup P) (ψ : O.toSubgroup →* ℂ_[p]) (m : ℕ) (N : Subgroup P) (d : O.toSubgroup) (Γ : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] (f : Γ →* E)
  (π : Γ →* RingAut (Qb p)) (g : Γ →* End ℚ_[p] (S.NewForms₂ p N (d.1 ^ p ^ m))) δ, (∀ e q, X.j (α e q) = e * X.j q * e⁻¹) → IsLocallyConstant ψ → N = ψ.ker.map O.toSubgroup.subtype → IsPrimitiveRoot (ψ d) (p ^ (m + 1)) → ψ ^ p ^ (m + 1) = 1 → IsIrreducibleAtCharacter (IR.cs α.range) ψ →
    Continuous f → (∀ z, IsOpen {γ | π γ z = z}) → (∀ γ y, ι (X.π (f γ) y) = π γ (ι y)) → (∀ γ (y : O.toSubgroup), ∃ h, ψ ⟨α (f γ) y, h⟩ = ψ y) → (∀ γ v, (g γ v).1 ∘ α (f γ) = v) → f δ = X.j d → π δ = 1 → S.IsCutOutOfCurves₂ π g
def SecondMarkedMotiveStatement : Prop := ForallIrreducibleMotiveData fun p _ Y _ _ _ _ G α P _ => ∀ (O : OpenSubgroup Y.Q) (l : O.toSubgroup →* Multiplicative ℤ_[p]), ∀ D ∈ LayerVertexGroups G O.toSubgroup, Continuous l → (∀ i g (y : O.toSubgroup), g * y.1 * g⁻¹ ∈ Cyc (G.c i) → l y = 1 → y = 1) →
  ∀ᶠ m in atTop, ∀ b (θ : ℂ_[p]) ψ, IsPrimitiveRoot θ (p ^ (m + 1)) → (∀ y, ψ y = θ ^ (l y).toAdd.appr (m + 1)) → IsIrreducibleAtCharacter (IR.cs α.range) ψ → Tm G α P l m D b → ProjectorCommutes G D α ψ b
def SecondReductionStatement₃ : Prop := ForallIrreducibleMotiveData fun _ _ _ _ _ _ _ _ _ _ x => ¬ x
def MotivesPassToFilledLevels : Prop := MotivicMarkedExtensions.ForallSubquotientData fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X X' r => FillsCusps₂ r (⋃₀ CuspGroups₄ X.S) (⋃₀ CuspGroups₄ X'.S) → Mw X → Mw X'
def ThirdMarkedMotiveStatement : Prop := ForallMarkedExtensions fun p _ _ _ K Ω _ _ _ _ _ _ _ _ _ _ X => Mw X → OnlyCuspsFiniteOrbits X → ∀ ι, G.TripodAuxCondition X ι → ∀ z ∉ ⋃₀ CuspGroups₄ X.S, ClassPreservedAt X ι z → ∃ (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) (_ : Pf Y.Q) (k : IntermediateField K Ω) (E' : Type) (_ : Group E') (_ : TopologicalSpace E') (_ : Pf E') (X' : Mx (cy p k Ω) Y.g 0 Y.Q E'),
  FiniteDimensional K k ∧ X'.S.a = Y.a ∧ X'.S.b = Y.b ∧ Mw X' ∧ OnlyCuspsFiniteOrbits X' ∧ G.TripodAuxCondition X' ι ∧ ∃ y ≠ 1, ClassPreservedAt X' ι y
def IrreducibleMotiveImplications : Prop := (VirtuallySolubleAction.FiniteOrbitOfAllLayers → IrreducibleLayersOfThisForm → TL) ∧ (V.ThirdGraphReductionStatement → ValuesMoveOnDeeperLevels → StartsAndBallsOnLayers) ∧ (StartsAndBallsOnLayers → FirstMarkedMotiveStatement) ∧ (S.CutOutDescentToPadics → J5) ∧ (J5 → S.L7 → S.L8 → SecondMarkedMotiveStatement) ∧ (ActionNotSoluble → TL → IrreducibleOffFinitelyManyWalls → FirstMarkedMotiveStatement → SecondMarkedMotiveStatement → K4 → SecondReductionStatement₃) ∧ (MotivesPassToFilledLevels → ThirdMarkedMotiveStatement) ∧ (ThirdMarkedMotiveStatement → SecondReductionStatement₃ → IrreducibleMotivesGiveCurve)
end ProPGrothendieck.MotivicMarkedExtensions.IrreducibleMotivesCurve
