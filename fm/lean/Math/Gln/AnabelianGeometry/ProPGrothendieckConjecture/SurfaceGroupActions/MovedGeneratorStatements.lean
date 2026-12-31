import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PuncturedLine
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.FreeProPActionStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.UniformAction.BasePoint
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CocycleClause.SimilitudeLifting
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.Statement

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom EventuallyMatrixRelation isBasePointData)
open ProPGrothendieck.SurfaceGroupOuterActions.A (dv)
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
section
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {σ n : Type} [Fintype n] [DecidableEq n] (ρ : X.Q →* Matrix n n (PS p σ))
def IsGeneratorMovedFamily (ρ' : X.Q →* Matrix n n (PS p (σ ⊕ X.I × n × n))) : Prop := IsIntegralFamily₂ ρ' ∧ IsRestrictionToZero₂ ρ' ρ ∧ ∀ i k l I, (∀ J : σ →₀ ℕ, I ≠ J.mapDomain .inl) → ρ' (X.z i) k l I = if I = .single (.inr (i, k, l)) 1 then 1 else 0
variable {Γ E : Type} [Group Γ] [TopologicalSpace Γ] [Group E] [TopologicalSpace E] (r : Γ →* padicAbsGaloisGroup p) (B : Subgroup Γ) (In : Γ → Prop) (pr : E →* X.E) (π : E →* Γ) (rb : X.E →* padicAbsGaloisGroup p)
def IsLowerFrame : Prop := isBasePointData r B In ∧ Continuous pr ∧ Continuous π ∧ Continuous rb ∧ Function.Surjective pr ∧ IsOpenMap π ∧ (∀ e, rb (pr e) = r (π e)) ∧ (∀ a, X.χ a = padicCyclotomicChar (rb a)) ∧ X.G ≤ rb.ker ∧
  (∀ a, X.κ a = 1 → rb a = 1 → a = 1) ∧ (∀ q, ∃ e, pr e = X.j q ∧ π e = 1) ∧ ∀ e, In (π e) → ∃ q, X.κ (pr e) = X.κ (X.j q)
end
def BoundedOrbitDichotomy : Prop := ForAllFreeProPFrames fun p _ X => ∀ y : X.Q, (∀ j, ∃ c, HasOrbitRank₂ y c j) ∨ ∃ i, ∀ (σ n : Type) [Finite σ] [Fintype n] [DecidableEq n] (ρ : X.Q →* Matrix n n (PS p σ)) w, IsIntegralFamily₂ ρ → HasOrderWithLeadingTerm w i 0 → (cw (ev w) ρ y).trace = 0
def SectionOperators : Prop := ForAllFreeProPFrames fun p _ X => ∀ (Γ E : Type) [Group Γ] [TopologicalSpace Γ] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] r (B : Subgroup Γ) In (pr : E →* X.E) π rb, IsLowerFrame r B In pr π rb →
  (∃ (H : Subgroup (padicInertiaSubgroup p)) (s : H →* X.E), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ Continuous s ∧ ∀ t, rb (s t) = t ∧ ∃ e, pr e = s t ∧ π e ∈ B) ∧ ∀ (H : Subgroup (padicInertiaSubgroup p)) (s : H →* X.E),
    IsOpen (H : Set (padicInertiaSubgroup p)) → Continuous s → (∀ t, rb (s t) = t ∧ ∃ e, pr e = s t ∧ π e ∈ B) → ∃ Θ, IsInertiaSectionWithSenOperators₂ s Θ ∧ IsRigidFamily₃ Θ ∧ ∀ (n : Type) [Fintype n] [DecidableEq n] (ρ : X.E →* Matrix n n ℚ_[p]), IsVirtuallyOuterRep ρ →
      ∀ (w : n → ℤ) (P : GL n ℂ_[p]), Θ n ρ * P.1 = P.1 * diagonal (fun i => (w i : ℂ_[p])) → EventuallyMatrixRelation (π ⁻¹' B) (r ∘ π) (ρ ∘ pr) fun c P P' => P' = P * diagonal fun i => c ^ w i
def LocalCurveComparison : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : IntermediateField ℚ_[p] (PadicAlgCl p)) (Q E : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] (j : Q →* E) (π : E →* k.fixingSubgroup) (g n : ℕ) (α β : Fin g → Q) (x : Fin n → Q), FiniteDimensional ℚ_[p] k → p ≠ 2 → ProP p Q → Continuous π → Continuous j →
  Function.Injective j → Function.Surjective π → π.ker = j.range → CuspedSurfaceGroupWeights.MarkSys p α β x → CrossedProductExtension.IsCurveE p j π x g →
  SurfaceActionLimitTower.IsHyperbolicCurveOuterAction p {p} (insert {1} {S | ∃ c q, S = ProcyclicUniformWeights.Cyc (q * x c * q⁻¹)}) fun (σ : PadicAlgCl p ≃ₐ[k] PadicAlgCl p) c => ∃ e, ⇑σ = (π e).1 ∧ ∀ q, j (c q) = e * j q * e⁻¹
def BasePointsGroupTheoretic : Prop := ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (F : IntermediateField K Ω) D, p ≠ 2 → Cv F D →
  ∃ (r : (Ω ≃ₐ[F] Ω) →* padicAbsGaloisGroup p) (ι : algebraicClosure K Ω ≃+* PadicAlgCl p), (∀ c : ℚ_[p], ι (algebraMap K _ (algebraMap _ K c)) = algebraMap _ _ c) ∧ (∀ (s : Ω ≃ₐ[F] Ω) (a b : algebraicClosure K Ω), (b : Ω) = s a → ι b = r s (ι a)) ∧
    ∀ V B, SurfaceActionLimitTower.LiesOverPointOutsideDivisor D V → (∀ s : Ω ≃ₐ[F] Ω, s ∈ B ↔ ∀ y, s y ∈ V ↔ y ∈ V) → isBasePointData r B fun s => ∃ W, SurfaceActionLimitTower.LiesOverPointOutsideDivisor D W ∧ ∀ y ∈ W, W.valuation (s y - y) < 1
def lp {R : Type} [MonoidWithZero R] {k : ℕ} (M : Fin k ⊕ Fin k → R) : Option (Fin k) → R
  | none => Ring.inverse (List.ofFn fun c => M (.inl c)).prod
  | some c => Ring.inverse (M (.inr c)) * M (.inl c) * M (.inr c)
def cz {A n : Type} [CommRing A] [Fintype n] [DecidableEq n] {k : ℕ} (r D D' : Fin k ⊕ Fin k → Matrix n n A) : A :=
  ∑ c, ((lp (fun i => (!![r i, D i, 0; 0, r i, D' i; 0, 0, r i] : Matrix (Fin 3) (Fin 3) (Matrix n n A))) c) 0 2 * Ring.inverse (lp r c)).trace
def sz {R : Type} [CommRing R] {k : ℕ} (o : Fin k) : FreeMagma {c // c ≠ o} → Fin k → FreeAlgebra R (Fin k)
  | .of a => fun c => if c = a then .ι R o else if c = o then .ι R a.1 else 0
  | .mul v w => fun c => dv (fun d => sz o v d * .ι R d - .ι R d * sz o v d) (sz o w c) - dv (fun d => sz o w d * .ι R d - .ι R d * sz o w d) (sz o v c) - (sz o v c * sz o w c - sz o w c * sz o v c)
def IsGoodMovePoint {C n : Type} [Field C] [Fintype n] [DecidableEq n] {k : ℕ} (o : Fin k) (i : ℕ) (Y : Fin k → Matrix n n C) : Prop := (∀ Z, (∀ c, Z * Y c = Y c * Z) → ∃ s, Z = scalar n s) ∧
  (∀ A, (A = ∑ c, Y c ∨ A ∈ Set.range Y) → LinearIndependent C fun m : Fin (Fintype.card n) => A ^ (m : ℕ)) ∧ ∀ ζ : Fin k → Matrix n n C, ∑ c, ⁅ζ c, Y c⁆ = 0 →
    ((∀ v w, i < v.length → i < w.length → ∀ y, (y = du Y fun c => ⁅ζ c, Y c⁆) → (∑ c, (y c * ⁅FreeAlgebra.lift C y (sz o v c), FreeAlgebra.lift C y (sz o w c)⁆).trace).snd = 0) → ∃ Z, ∀ c, ⁅ζ c - Z, Y c⁆ = 0) ∧
    ζ ∈ Submodule.span C {η | (∃ Z, ∀ c, ⁅η c - Z, Y c⁆ = 0) ∨ ∃ v, i < v.length ∧ η = FreeAlgebra.lift C Y ∘ sz o v}
structure MarkedLineFrame {p : ℕ} [Fact p.Prime] (X : Fr p) where
  k : ℕ
  o : Fin k
  B : Fr p
  e : Fin k ⊕ Fin k ≃ X.I
  e' : Fin k ≃ B.I
  u : Option (Fin k) → Multiplicative ℤ_[p] →* X.Q
  v : Option (Fin k) → Multiplicative ℤ_[p] →* B.Q
  i : B.Q →* B.J
  f : B.Q →* X.Q
  φ : X.E →* B.E
  big : 3 ≤ k
  con : (∀ c, Continuous (u c) ∧ Continuous (v c)) ∧ Continuous f ∧ Continuous φ
  gen : (∀ c, f (B.z (e' c)) = X.z (e (.inl c)) ∧ v (some c) (.ofAdd 1) = B.z (e' c) ∧ ∀ s, X.z (e (.inr c)) * u (some c) s = f (v (some c) s) * X.z (e (.inr c))) ∧
    v none (.ofAdd 1) * (List.ofFn (B.z ∘ e')).prod = 1 ∧ u none = f.comp (v none)
  lop : ∀ a c, (∀ s, X.κ a (u c (.ofAdd s)) = u c (.ofAdd (X.χ a * s))) ∧ ∀ d, X.κ a (X.z (e (.inr d))) * (X.z (e (.inr d)))⁻¹ ∈ f.range
  cen : ∀ y, ∀ a ∈ X.G, Commute (X.j y) a
  auxiliaryFullCondition : IsFibreMap B i ∧ (∀ a y, f (B.κ (φ a) y) = X.κ a (f y)) ∧ B.χ.comp φ = X.χ ∧ X.G.map φ ≤ B.G ∧ φ.range ⊔ B.j.range = ⊤
  psh : ∀ d ≠ o, ∃ a ∈ X.G, ∃ b : ℤ_[p], b ≠ 0 ∧ ∀ l : X.Q →* Multiplicative ℤ_[p], Continuous l → ∀ c, (l (X.κ a (X.z (e (.inr c))) / X.z (e (.inr c)))).toAdd =
    if c = d then b * (l (X.z (e (.inl o)))).toAdd else if c = o then b * (l (X.z (e (.inl d)))).toAdd else 0
section
variable {p : ℕ} [Fact p.Prime] {X : Fr p} (M : MarkedLineFrame X) {σ n : Type} [Fintype n] [DecidableEq n] (ρ : X.Q →* Matrix n n (PS p σ))
abbrev MarkedLineFrame.z : Fin M.k ⊕ Fin M.k → X.Q := X.z ∘ M.e
abbrev MarkedLineFrame.x (c : Option (Fin M.k)) : X.Q := M.u c (.ofAdd 1)
def MarkedLineFrame.S : Set M.B.Q := ⋃ c, Set.range (M.v c)
def MarkedLineFrame.dF (w w' : WordCombination X) (D : X.Q → Matrix n n (PS p σ)) : PS p σ :=
  (cz (du (ρ ∘ M.z) (D ∘ M.z)) (du (cw (ev w) ρ ∘ M.z) (cw (ev w) D ∘ M.z)) (du (cw (ev w') ρ ∘ M.z) (cw (ev w') D ∘ M.z))).snd
def MarkedLineFrame.Gd (i : ℕ) : Prop := HasScalarCommutant₃ (ρ.comp M.f) ∧ (∀ c, LinearIndependent (PS p σ) fun m : Fin (Fintype.card n) => ρ (M.x c) ^ (m : ℕ)) ∧ ∀ D, IsFamilyDerivation ρ D → (∀ c, D (M.x c) = 0) →
  ((∀ w w', M.dF ρ w w' D = 0) → IsInnerUpToScalar₂ (ρ.comp M.f) (D ∘ M.f)) ∧ ∃ (s : PS p σ) (c : WordCombination X →₀ PS p σ), s ≠ 0 ∧ (∀ w ∈ c.support, HasOrderWithLeadingTerm w i 0) ∧
    IsInnerUpToScalar₂ (ρ.comp M.f) fun y => s • D (M.f y) - c.sum fun w a => a • cw (ev w) ρ (M.f y)
end
def ForAllMarkedLineFrames (T : ∀ (p : ℕ) [Fact p.Prime] (X : Fr p), MarkedLineFrame X → Prop) : Prop := ForAllFreeProPFrames fun p _ X => ∀ M, T p X M
def ForAllMarkedLineOperators (T : ∀ (p : ℕ) [Fact p.Prime] (X : Fr p) (M : MarkedLineFrame X), Fam p X.E → Fam p M.B.E → Prop) : Prop := ForAllMarkedLineFrames fun p _ X M => ∀ (H : Subgroup (padicInertiaSubgroup p)) (s : H →* X.E) Θ Θ',
  IsInertiaSectionWithSenOperators₂ s Θ → IsRigidFamily₃ Θ → IsInertiaSectionWithSenOperators₂ (M.φ.comp s) Θ' → IsRigidFamily₃ Θ' → T p X M Θ Θ'
def LieWordsAgainstMatrix : Prop := ∀ (C n J : Type) [Field C] [CharZero C] [Fintype n] [DecidableEq n] (Y dY : J → Matrix n n C) (ξ dξ : Matrix n n C) (i : ℕ) (L : FreeMagma J → Matrix n n (DualNumber C)),
  (∀ a, L (.of a) = du Y dY a) → (∀ v w, L (v * w) = ⁅L v, L w⁆) → (¬ ∃ s, ξ = scalar n s) → (∀ A : Matrix n n C, A.trace = 0 → A ∈ LieSubalgebra.lieSpan C _ (insert 1 (Set.range Y))) →
  (∀ v w, i < v.length → i < w.length → (L (v * w) * du (fun _ => ξ) (fun _ => dξ) ()).trace.snd = 0) → ∃ Z : Matrix n n C, (∃ s, dξ = ⁅Z, ξ⁆ + scalar n s) ∧ ∀ a, ∃ s, dY a = ⁅Z, Y a⁆ + scalar n s
def SymbolsAreGradients : Prop := ∀ (C n : Type) [Field C] [Fintype n] [DecidableEq n] (k : ℕ) (o : Fin k) (Y η : Fin k → Matrix n n C) v w, ∑ c, ⁅FreeAlgebra.lift C Y (sz o v c), Y c⁆ = 0 ∧
  (∑ c, (du Y η c * ⁅FreeAlgebra.lift C (du Y η) (sz o v c), FreeAlgebra.lift C (du Y η) (sz o w c)⁆).trace).snd = -∑ c, (η c * FreeAlgebra.lift C Y (sz o (v * w) c)).trace
def MatrixTupleExistence : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : Type) [Fintype n] [DecidableEq n] [Nontrivial n] (k i : ℕ) (o : Fin k), 3 ≤ k → ∃ Y : Fin k → Matrix n n ℂ_[p], IsGoodMovePoint o i Y ∧ ∀ c l m, ‖Y c l m‖ ≤ 1
def WordsKillLoops : Prop := ForAllMarkedLineFrames fun p _ X M => (∀ (w : WordCombination X) c f, HasGeometricDecay f → ev w f (M.x c) = 0) ∧ ∀ v w, ∃ (a : ℚ_[p]) (t : WordCombination X) (δ : X.I → GeneratorFreeAlgebra₂ X), a ≠ 0 ∧ HasOrderWithLeadingTerm t ((v * w).length - 1) δ ∧
  ∀ c, δ (M.e (.inl c)) = 0 ∧ δ (M.e (.inr c)) = a • FreeAlgebra.lift ℚ_[p] (fun d => FreeAlgebra.ι ℚ_[p] (M.e (.inl d))) (sz M.o (v * w) c)
def FramingIndependence : Prop := ForAllMatrixFamilies fun _ _ X _ _ _ _ ρ => ∀ (M : MarkedLineFrame X) D w w', IsFamilyDerivation ρ D → (∀ c, D (M.x c) = 0) → IsInnerUpToScalar₂ (ρ.comp M.f) (D ∘ M.f) → M.dF ρ w w' D = 0
def MarkedLineLeadingTerm : Prop := ForAllMarkedLineFrames fun p _ X M => ∀ (n : Type) [Fintype n] [DecidableEq n] [Nonempty n] (α : X.Q →* Matrix n n (PS p Unit)) i Y, IsIntegralFamily₂ α → (∀ c, α (M.z (.inr c)) = 1 ∧
  α (M.z (.inl c)) = 1 + (MvPowerSeries.X () : PS p Unit) • (Y c).map MvPowerSeries.C) → IsGoodMovePoint M.o (i + 1) Y → M.Gd α i
def GoodnessSpecialisation : Prop := ForAllMatrixFamilies fun p _ _ σ _ _ _ ρ => ∀ (M : MarkedLineFrame _) i, (∀ (t : σ → ℂ_[p]) ρ', IsSpecialisationAt ρ t ρ' → M.Gd ρ' i → M.Gd ρ i) ∧ (M.Gd ρ i → ∃ t ρ', IsSpecialisationAt ρ t ρ' ∧ M.Gd ρ' i)
def GoodThickeningExists : Prop := ForAllMatrixFamilies fun _ _ _ _ n _ _ ρ => (∃ ρ', IsGeneratorMovedFamily ρ ρ') ∧ ∀ (M : MarkedLineFrame _) ρ' i, Nontrivial n → IsGeneratorMovedFamily ρ ρ' → M.Gd ρ' i
def OperatorDifferentialVanishes : Prop := ForAllMatrixFamilies fun _ _ X _ _ _ _ ρ => ∀ (M : MarkedLineFrame X) ν T, IsNaturalTensorDerivation X.χ 0 ν → CommutesWithGeometric ν → IsOperatorOfFamily ν T → HasFiniteImageAtOrigin₂ ρ → ∀ w w', M.dF ρ w w' (cw T ρ) = 0
def OperatorKillsTraces : Prop := ForAllMatrixFamilies fun _ _ X _ _ _ _ ρ => ∀ (M : MarkedLineFrame X) ν T, IsNaturalTensorDerivation X.χ 0 ν → CommutesWithGeometric ν → IsOperatorOfFamily ν T → HasFiniteImageAtOrigin₂ ρ → ∀ y, (cw T ρ (M.f y)).trace = 0
def TraceKillingKillsHoms : Prop := ForAllFreeProPFrames fun p _ X => ∀ w ν T (O : Subgroup X.Q) f, IsNaturalTensorDerivation X.χ w ν → IsOperatorOfFamily ν T → (∀ (n : Type) [Fintype n] [DecidableEq n] [Nonempty n] (ρ : X.Q →* Matrix n n (PS p Unit)), IsIntegralFamily₂ ρ → HasFiniteImageAtOrigin₂ ρ → ∀ y, (cw T ρ y).trace = 0) →
  IsOpenStableSubgroup₂ O → O.Normal → IsZeroExtendedHom O f → T f = 0
def TT : Prop := ForAllMarkedLineOperators fun _ _ X M Θ Θ' => ∀ ν ν' T T' (O : Subgroup X.Q) c f, IsNilpotentPart₂ Θ ν → IsNilpotentPart₂ Θ' ν' → IsOperatorOfFamily ν T → IsOperatorOfFamily ν' T' → IsOpen (O : Set X.Q) → IsKilledByIteratedDifferences O c f → T' (f ∘ M.f) = T f ∘ M.f
def MovedFamilyDerivationProperty : Prop := ForAllMatrixFamilies fun p _ _ σ _ _ _ ρ => ∀ (M : MarkedLineFrame _) ρ' D, IsGeneratorMovedFamily ρ ρ' → HasScalarCommutant₃ (ρ.comp M.f) → IsFamilyDerivation ρ D → (∀ c, D (M.x c) = 0) → ∃ (s : PS p σ) (D' : _), s ≠ 0 ∧ IsFamilyDerivation ρ' D' ∧ (∀ c, D' (M.x c) = 0) ∧ IsRestrictionToZero₂ D' (s • D)
def MarkedInducedFamilyExists : Prop := ForAllFreeProPFrames fun p _ X => ∀ g m (α β : Fin g → X.Q) (x : Fin m → X.Q) (O : OpenNormalSubgroup X.Q) y, CuspedSurfaceGroupWeights.MarkSys p α β x → AvoidsConjugacyClasses (⋃ c, ProcyclicUniformWeights.Cyc (x c)) O.toSubgroup y →
  ∃ (d k : ℕ) (ρ : X.Q →* Matrix (Fin (k + 3)) (Fin (k + 3)) (PS p (Fin d))) (D : _), IsIntegralFamily₂ ρ ∧ HasScalarCommutant₃ ρ ∧ IsFamilyDerivation ρ D ∧ (∀ c, ∃ U, D (x c) = U * ρ (x c) - ρ (x c) * U) ∧ (D y).trace ≠ 0
def MarkedLoopsGood : Prop := ForAllMarkedLineFrames fun _ _ _ M => Go' M.S
def TwoRamifiedPoints : Prop := ForAllMarkedLineFrames fun p _ _ M => ∀ Θ T (O : Subgroup M.B.Q) (θ : M.B.Q →* ℂ_[p]) f a b, IsNaturalTensorDerivation M.B.χ 1 Θ → IsOperatorOfFamily Θ T → IsOpenStableSubgroup₂ O → (∀ y ∈ O, θ y = 1) → (∀ c, c ≠ a → c ≠ b → θ (M.v c (.ofAdd 1)) = 1) →
  IsZeroExtendedHom O f → (∀ g y, f (g * y * g⁻¹) = θ g * f y) → T f = -f
def VanishingTracesOperatorProperty : Prop := ForAllMarkedLineFrames fun _ _ _ M => ∀ Θ, IsNaturalTensorDerivation M.B.χ 1 Θ → TracesVanishOutsideClasses M.i M.S Θ → ∀ (ι : Type) [Fintype ι] [DecidableEq ι] ρ φ O, TransformsBy₂ ρ φ → IsHomomorphismBasis O φ → ∀ z, (Θ ι ρ).charpoly.IsRoot z → z = 0 ∨ z = -1
def MarkedLineWeightsZeroOne : Prop := ForAllMarkedLineOperators fun _ _ _ _ _ Θ => ∀ (ι : Type) [Fintype ι] [DecidableEq ι] ρ φ O, TransformsBy₂ ρ φ → IsHomomorphismBasis O φ → Θ ι ρ * Θ ι ρ = -Θ ι ρ
def NodeFourPointClassSplits : Prop := ∀ (p : ℕ) [Fact p.Prime] (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (π : E →* Γ) (n : ℕ)
  (x : Fin n → π.ker) (o : Fin n), p ≠ 2 → MarkedGraphOfGroups.Hyp p π (NodalSurfaceGroup.nl _) (NodalSurfaceGroup.nl _) x → ¬ ClosedSurfaceGroups.NoStableNoncuspidalClassInExtension p π x → ∃ i i' k a, i ≠ i' ∧ k ≠ o ∧ MarkedLine.MarkIndicesDistinct i i' o k ∧ ∀ e, MarkedLine.ka p x i i' o k (MulAut.conjNormal e) = (MarkedGraphOfGroups.chE π e - 1) * a
def NonsplittingPointExists : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → MarkedLine.ForallCurvesOverPadicFields p fun _ Ω _ _ _ F D _ => ∀ (I : Type) [Finite I] (c : I → (Ω ≃ₐ[F] Ω) → ℤ_[p]), (∀ i, MarkedLine.IsCyclotomicCocycle p (c i) ∧ MarkedLine.IsUnramifiedOutside₃ p D (c i) ∧ ∃ s ∈ ProPGrothendieck.Ge F, c i s ≠ 0) →
  ∃ V, SurfaceActionLimitTower.LiesOverPointOutsideDivisor D V ∧ ∀ i a, ∃ s : Ω ≃ₐ[F] Ω, (∀ y, s y ∈ V ↔ y ∈ V) ∧ c i s ≠ (ProPGrothendieck.ck p s - 1) * a
def FramesAndWeightsAtPoint : Prop := ∀ (p : ℕ) [Fact p.Prime] (Γ Q E : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [T2Space Γ] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] r (B : Subgroup Γ) In (n : ℕ) (x : Fin (n + 1) → Q) (j : Q →* E) (π : E →* Γ) (κ : E →* MulAut Q),
  p ≠ 2 → 3 ≤ n → ProPGrothendieck.IsProPPuncturedSphereGroup p x → ProP p Q → isBasePointData r B In → Continuous j → Function.Injective j → Continuous π → Function.Surjective π → π.ker = j.range → (∀ e q, j (κ e q) = e * j q * e⁻¹) →
  (∀ e, In (π e) → ∃ q, κ e = MulAut.conj q) → (∀ e, MarkedLine.PreservesMarks p x (κ e) (padicCyclotomicChar (r (π e)) : ℤ_[p]ˣ)) → (∀ i ≠ .last n, ∃ (e : E) (t : _ → Q) (a : ℤ_[p]), r (π e) = 1 ∧ a ≠ 0 ∧ ∀ c, κ e (x c) = t c * x c * (t c)⁻¹ ∧
    ∀ l : Q →* Multiplicative ℤ_[p], Continuous l → (l (t c)).toAdd = if c = i then a * (l (x (.last n))).toAdd else if c = .last n then a * (l (x i)).toAdd else 0) →
  ∀ (O : OpenSubgroup Q) (f : O →* Multiplicative ℂ_[p]), Continuous f → (fun u => (f u).toAdd) ∈ Submodule.span ℂ_[p] {ψ : O → ℂ_[p] | Continuous ψ ∧ (∀ u v, ψ (u * v) = ψ u + ψ v) ∧ ∃ m : ℕ, m ≤ 1 ∧
    ∀ᶠ e in nhds (1 : E), π e ∈ B → ∀ u v : O, (v : Q) = κ e u → ψ v = zC p (padicCyclotomicChar (r (π e))) ^ m * r (π e) • ψ u}
def OfZ : Prop := (LogarithmConvergenceBounds₂ → WordsAreLogarithmCombinations₂ → FamiliesFromGenerators₂ → K0 → StableNormalLevels → BoundedOrbitDichotomy) ∧ (LieWordsAgainstMatrix → SymbolsAreGradients → MatrixTupleExistence) ∧ (LogarithmConvergenceBounds₂ → K0 → FamiliesFromGenerators₂ → WordsKillLoops ∧ (WordsKillLoops → FramingIndependence) ∧ (WordsKillLoops → FramingIndependence → MarkedLineLeadingTerm ∧ GoodnessSpecialisation)) ∧ (FamiliesFromGenerators₂ → MatrixTupleExistence → MarkedLineLeadingTerm → GoodnessSpecialisation → GoodThickeningExists) ∧ (LogarithmConvergenceBounds₂ → FamiliesFromGenerators₂ → K0 → FamilyOperatorExists → OperatorCommutesWithWords → KX → OperatorDifferentialVanishes) ∧
  (FamiliesFromGenerators₂ → FamilyOperatorExists → KX → OperatorDifferentialVanishes → GoodThickeningExists → OperatorKillsTraces) ∧ (LogarithmConvergenceBounds₂ → FamiliesFromGenerators₂ → FamilyOperatorExists → LayerCohomologyBasis → TraceKillingKillsHoms) ∧ (LogarithmConvergenceBounds₂ → TT) ∧ (FamiliesFromGenerators₂ → MovedFamilyDerivationProperty ∧ MarkedInducedFamilyExists) ∧ (LogarithmConvergenceBounds₂ → FamiliesFromGenerators₂ → GoodThickeningExists → BoundedOrbitDichotomy → MovedFamilyDerivationProperty → MarkedInducedFamilyExists → MarkedLoopsGood) ∧ (LayerCohomologyBasis → TwoRamifiedPoints) ∧ (FamilyOperatorExists → StableNormalLevels → LayerCohomologyBasis → AV → TwoRamifiedPoints → VanishingTracesOperatorProperty) ∧
  (FamiliesFromGenerators₂ → FamilyOperatorExists → JordanDecomposition₂ → LayerCohomologyBasis → TraceVanishingOfRigid → OperatorKillsTraces → TraceKillingKillsHoms → TT → MarkedLoopsGood → VanishingTracesOperatorProperty → MarkedLineWeightsZeroOne) ∧ (StableNormalLevels → LayerCohomologyBasis → SectionOperators → MarkedLineWeightsZeroOne → FramesAndWeightsAtPoint) ∧ (BasePointsGroupTheoretic → FramesAndWeightsAtPoint → NodeFourPointClassSplits → NonsplittingPointExists → LocalCurveComparison → SurfaceActionLimitTower.HyperbolicOneFibreCriterion → SurfaceActionLimitTower.GenusZeroDenseImageCriterion)
end ProPGrothendieck.SurfaceGroupOuterActions.K
