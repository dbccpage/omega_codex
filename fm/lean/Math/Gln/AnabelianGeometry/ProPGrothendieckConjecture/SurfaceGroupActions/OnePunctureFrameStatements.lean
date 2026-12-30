import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePunctureFreeGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.MovedGeneratorStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.CurveFamilies

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom EventuallyMatrixRelation isBasePointData)
open ProPGrothendieck.SurfaceGroupOuterActions.A (dv fq)
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
structure OnePunctureFrame {p : ℕ} [Fact p.Prime] (X : Fr p) where
  C : SurfaceGroupOuterActions.Fr p
  B : Fr p
  e : C.I ≃ X.I
  u : Multiplicative ℤ_[p] →* X.Q
  q : X.Q →* C.Q
  ψ : X.E →* C.E
  i : B.Q →* B.J
  f : X.Q ≃* B.Q
  φ : X.E →* B.E
  con : Continuous u ∧ Continuous q ∧ Continuous ψ ∧ Continuous f ∧ Continuous φ
  lop : u (.ofAdd 1) = rel (X.z ∘ e ∘ .inl) (X.z ∘ e ∘ .inr) ∧ ∀ a s, X.κ a (u (.ofAdd s)) = u (.ofAdd (X.χ a * s))
  cen : ∀ y, ∀ a ∈ X.G, Commute (X.j y) a
  cap : q ∘ X.z ∘ e = C.z ∧ (∀ a y, q (X.κ a y) = C.κ (ψ a) (q y)) ∧ C.χ.comp ψ = X.χ ∧ X.G.map ψ ⊔ C.j.range = C.G ∧ ψ.range ⊔ C.j.range = ⊤
  auxiliaryFullCondition : IsFibreMap B i ∧ (∀ a y, f (X.κ a y) = B.κ (φ a) (f y)) ∧ B.χ.comp φ = X.χ ∧ X.G.map φ ≤ B.G ∧ φ.range ⊔ B.j.range = ⊤
def ck {A n : Type} [CommRing A] [Fintype n] [DecidableEq n] {g : ℕ} (r D D' : Fin g ⊕ Fin g → Matrix n n A) : A :=
  let M i : Matrix (Fin 3) (Fin 3) (Matrix n n A) := !![r i, D i, 0; 0, r i, D' i; 0, 0, r i]
  let R := (List.ofFn fun i => M (.inl i) * M (.inr i) * Ring.inverse (M (.inl i)) * Ring.inverse (M (.inr i))).prod
  (R 0 2 * Ring.inverse (R 0 0)).trace
def IsGoodMatrixTuple {C n : Type} [Field C] [Fintype n] [DecidableEq n] {g : ℕ} (m : ℕ) (Y : Fin g ⊕ Fin g → Matrix n n C) : Prop := mu Y Y = 0 ∧ (∀ Z, (∀ k, Z * Y k = Y k * Z) → ∃ s, Z = scalar n s) ∧ (∃ k, (Y k).trace ≠ 0) ∧
  ∀ (l₀ : ℕ) ξ, (∀ x u : Fin g ⊕ Fin g → C, mu x u = 0 → ∀ l ≥ l₀, (fq (m * l) (∑ k, x k • du Y ξ k) (∑ k, u k • du Y ξ k)).snd = 0) → ∃ (Z : Matrix n n C) (s : _ → C), ∀ k, ξ k = Z * Y k - Y k * Z + scalar n (s k)
section
variable {p : ℕ} [Fact p.Prime] {X : Fr p} (M : OnePunctureFrame X) {σ n : Type} [Fintype n] [DecidableEq n] (ρ : X.Q →* Matrix n n (PS p σ))
abbrev OnePunctureFrame.z : M.C.I → X.Q := X.z ∘ M.e
abbrev OnePunctureFrame.x : X.Q := M.u (.ofAdd 1)
abbrev OnePunctureFrame.ι : M.C.I → GeneratorFreeAlgebra₂ X := FreeAlgebra.ι ℚ_[p] ∘ M.e
def OnePunctureFrame.dF (w w' : WordCombination X) (D : X.Q → Matrix n n (PS p σ)) : PS p σ :=
  (ck (du (ρ ∘ M.z) (D ∘ M.z)) (du (cw (ev w) ρ ∘ M.z) (cw (ev w) D ∘ M.z)) (du (cw (ev w') ρ ∘ M.z) (cw (ev w') D ∘ M.z))).snd
def OnePunctureFrame.Gd (i : ℕ) : Prop := HasScalarCommutant₃ ρ ∧ ∀ D, IsFamilyDerivation ρ D → ((∀ w w', M.dF ρ w w' D = 0) → IsInnerUpToScalar₂ ρ D) ∧ (D M.x = 0 → ∃ (s : PS p σ) (t : X.Q → PS p σ) (c : WordCombination X →₀ PS p σ), s ≠ 0 ∧
  (∀ w ∈ c.support, HasOrderWithLeadingTerm w i 0) ∧ ∀ y, s • D y = t y • ρ y + c.sum fun w a => a • cw (ev w) ρ y)
def OnePunctureFrame.IsGoodMomentZeroPoint (i : ℕ) (Y : X.I → Matrix n n ℂ_[p]) : Prop := mu (Y ∘ M.e) (Y ∘ M.e) = 0 ∧ (∀ Z, (∀ k, Z * Y k = Y k * Z) → ∃ s, Z = scalar n s) ∧ ∀ ξ, ((∀ m m' δ δ', IsHomogeneousLeadingTerm₂ m δ → IsHomogeneousLeadingTerm₂ m' δ' →
    (mu (FreeAlgebra.lift ℚ_[p] (du Y ξ) ∘ δ ∘ M.e) (FreeAlgebra.lift ℚ_[p] (du Y ξ) ∘ δ' ∘ M.e)).trace.snd = 0) → ∃ Z, ∀ k, ξ k = Z * Y k - Y k * Z) ∧ (mu (Y ∘ M.e) (ξ ∘ M.e) + mu (ξ ∘ M.e) (Y ∘ M.e) = 0 →
  ξ ∈ Submodule.span ℂ_[p] {ζ | (∀ k, ∃ s, ζ k = scalar n s) ∨ ∃ m > i, ∃ δ, IsHomogeneousLeadingTerm₂ m δ ∧ ζ = FreeAlgebra.lift ℚ_[p] Y ∘ δ})
variable (V : Subgroup X.Q)
def ex (f : V → ℂ_[p]) : X.F := fun y => if h : y ∈ V then f ⟨y, h⟩ else 0
variable {V} [Fintype σ] (y : σ → V) (ch : V →* PS p σ) (c : σ → V → PS p σ)
def IsUniversalCharacterData : Prop := IsOpen (V : Set X.Q) ∧ (∀ (P : Type) [Group P] [Finite P], IsPGroup p P → ∀ α : σ → P, ∃! t : V →* P, IsLocallyConstant t ∧ t ∘ y = α) ∧
  (∀ k, ch (y k) = MvPowerSeries.C (ch (y k) 0) + MvPowerSeries.X k) ∧ (∀ I, (Continuous fun v => ch v I) ∧ ∀ k, Continuous fun v => c k v I) ∧ IsLocallyConstant (ch · 0) ∧
  ∀ k, (∀ v w, c k (v * w) = c k v + ch v * c k w) ∧ ∀ l, c k (y l) = if k = l then 1 else 0
def mt (T : X.F → X.F) : Matrix σ σ (PS p σ) := .of fun l k I => T (ex V fun v => c k v I) (y l)
def ColumnsAreCoboundaryMultiples (Z : Matrix σ σ (PS p σ)) : Prop := ∀ k l m, Z k m * (ch (y l) - 1) = Z l m * (ch (y k) - 1)
def WordsHaveScalarCommutant : Prop := ∀ Z : Matrix σ σ (PS p σ), ColumnsAreCoboundaryMultiples y ch (.of fun k _ => (Z *ᵥ fun l => ch (y l) - 1) k) →
  (∀ w : WordCombination X, (∀ f, IsZeroExtendedHom V f → ev w f = 0) → ColumnsAreCoboundaryMultiples y ch (Z * mt y c (ev w) - mt y c (ev w) * Z)) → ∃ s t, s ≠ 0 ∧ ColumnsAreCoboundaryMultiples y ch (s • Z - scalar σ t)
def HasIntegerEigenvalues (T : X.F → X.F) (W : Set X.F) : Prop := ∀ f ∈ W, f ≠ 0 → ∀ z : ℂ_[p], T f = z • f → ∃ k : ℤ, z = k
def OnePunctureFrame.O1 (V : Subgroup X.Q) : Prop := V.Normal ∧ V.index = p ∧ IsOpen (V : Set X.Q) ∧ ∃ o, ∀ i ≠ .inl o, M.z i ∈ V
end
def ForAllOnePunctureFrames (T : ∀ (p : ℕ) [Fact p.Prime] (X : Fr p), OnePunctureFrame X → Prop) : Prop := ForAllFreeProPFrames fun p _ X => ∀ M, T p X M
def ForAllRigidFrameOperators (T : ∀ (p : ℕ) [Fact p.Prime] (X : Fr p) (M : OnePunctureFrame X) (H : Subgroup (padicInertiaSubgroup p)), (H →* X.E) → Fam p X.E → Fam p M.B.E → Prop) : Prop := ForAllOnePunctureFrames fun p _ X M => ∀ H s Θ Θ' Θ'',
  IsInertiaSectionWithSenOperators₂ s Θ → IsRigidFamily₃ Θ → IsInertiaSectionWithSenOperators₂ (M.φ.comp s) Θ' → IsRigidFamily₃ Θ' → SurfaceGroupOuterActions.IsInertiaSectionWithSenOperators (M.ψ.comp s) Θ'' → SurfaceGroupOuterActions.IsRigidFamily₂ Θ'' → T p X M H s Θ Θ'
def GradedRingFree : Prop := ForAllFreeProPFrames fun p _ X => ∀ m (δ : X.I → GeneratorFreeAlgebra₂ X), (∀ i, δ i ∈ Submodule.span ℚ_[p] (Set.range (FreeAlgebra.ι ℚ_[p] : X.I → GeneratorFreeAlgebra₂ X)) ^ (m + 1)) → HasOrderWithLeadingTerm 0 m δ → δ = 0
def LeadingTermCalculus₂ : Prop := ForAllOnePunctureFrames fun p _ X M => (∃ e : X.E →₀ ℚ_[p], ∀ f, IsKilledByIteratedDifferences ⊤ 2 f → f 1 = 0 → eu e f = f) ∧ (∀ A ∈ LieAlgebra.Symplectic.sp (Fin M.C.g) ℚ_[p], ∀ δ, (∀ i, δ (M.e i) = ∑ k, A i k • M.ι k) → IsHomogeneousLeadingTerm₂ 0 δ) ∧
  (∀ m (δ δ' : X.I → GeneratorFreeAlgebra₂ X) (c : ℚ_[p]), IsHomogeneousLeadingTerm₂ m δ → IsHomogeneousLeadingTerm₂ m δ' → IsHomogeneousLeadingTerm₂ m (δ + c • δ')) ∧ (∀ m m' (δ δ' : X.I → GeneratorFreeAlgebra₂ X), IsHomogeneousLeadingTerm₂ m δ → IsHomogeneousLeadingTerm₂ m' δ' → IsHomogeneousLeadingTerm₂ (m + m') fun i => dv δ (δ' i) - dv δ' (δ i)) ∧
  (∀ m (δ : X.I → GeneratorFreeAlgebra₂ X), IsHomogeneousLeadingTerm₂ m δ → mu (δ ∘ M.e) M.ι + mu M.ι (δ ∘ M.e) = 0) ∧ ∀ (w : WordCombination X) f, HasGeometricDecay f → ev w f M.x = 0
def LeadingTermsLift : Prop := ForAllOnePunctureFrames fun p _ X M => ∀ m δ₀, SurfaceGroupOuterActions.IsHomogeneousLeadingTerm (X := M.C) m δ₀ → ∃ (δ : X.I → GeneratorFreeAlgebra₂ X) (v : GeneratorFreeAlgebra₂ X), IsHomogeneousLeadingTerm₂ m δ ∧ v ∈ LieSubalgebra.lieSpan ℚ_[p] (GeneratorFreeAlgebra₂ X) (Set.range M.ι) ∧
  ∀ i, δ (M.e i) - FreeAlgebra.lift ℚ_[p] M.ι (δ₀ i) - ⁅v, M.ι i⁆ ∈ TwoSidedIdeal.span {mu M.ι M.ι}
def N1 : Prop := ForAllOnePunctureFrames fun p _ X M => ∃ m ≥ 1, Even m ∧ ∃ (o : Fin M.C.g) (η : ℝ), 0 < η ∧ ∀ S ∈ symplecticGroup (Fin M.C.g) ℚ_[p], (∀ i k, ‖(S - 1) i k‖ ≤ η) → ∀ y : M.C.I → GeneratorFreeAlgebra₂ X, (∀ i, y i = ∑ k, S i k • M.ι k) →
  ∀ l ≥ 1, ∀ A ∈ LieAlgebra.Symplectic.sp (Fin M.C.g) ℚ_[p], SurfaceGroupOuterActions.A.IsSupportedOffHandle o A → ∃ δ, IsHomogeneousLeadingTerm₂ (m * l) δ ∧ (∀ i ≠ .inr o, ∑ k, S i k • δ (M.e k) = (fun t => ⁅y (.inl o), t⁆)^[m * l] (∑ k, A i k • y k)) ∧
    ∀ (φ : GeneratorFreeAlgebra₂ X →ₐ[ℚ_[p]] ℚ_[p]) i, φ (δ i) = 0
def C4 : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : Type) [Fintype n] [DecidableEq n] (g m : ℕ), 2 ≤ g → 1 ≤ m → Even m → 3 ≤ Fintype.card n → ∃ Y : Fin g ⊕ Fin g → Matrix n n ℂ_[p], IsGoodMatrixTuple m Y
def C5 : Prop := ForAllOnePunctureFrames fun p _ X M => ∃ m ≥ 1, Even m ∧ ∀ (n : Type) [Fintype n] [DecidableEq n] i (Y : X.I → Matrix n n ℂ_[p]), IsGoodMatrixTuple m (Y ∘ M.e) → M.IsGoodMomentZeroPoint i Y
def OneParameterFamilyStatement : Prop := ForAllOnePunctureFrames fun p _ X M => ∀ (n : Type) [Fintype n] [DecidableEq n] [Nonempty n] (α : X.Q →* Matrix n n (PS p Unit)) i, IsIntegralFamily₂ α → (∀ y k l, (α y - 1) k l 0 = 0) →
  M.IsGoodMomentZeroPoint i (fun k => of fun l m => α (X.z k) l m (.single () 1)) → M.Gd α i
def GoodFamilyIdentityPrinciple : Prop := ForAllMatrixFamilies fun p _ _ σ _ _ _ ρ => ∀ (M : OnePunctureFrame _) i (t : σ → ℂ_[p]), (∀ ρ', IsSpecialisationAt ρ t ρ' → M.Gd ρ' i → M.Gd ρ i) ∧
  (M.Gd ρ i → ∃ t' ρ', IsSpecialisationAt ρ t' ρ' ∧ M.Gd ρ' i)
def MovedGeneratorFamilyGood : Prop := ForAllMatrixFamilies fun _ _ _ _ n _ _ ρ => (∃ ρ', IsGeneratorMovedFamily ρ ρ') ∧ ∀ (M : OnePunctureFrame _) ρ' i, 3 ≤ Fintype.card n → IsGeneratorMovedFamily ρ ρ' → M.Gd ρ' i
def CommutingDerivationFamilyProperty : Prop := ForAllMatrixFamilies fun _ _ X _ _ _ _ ρ => ∀ (M : OnePunctureFrame X) ν T, IsNaturalTensorDerivation X.χ 0 ν → CommutesWithGeometric ν → IsOperatorOfFamily ν T → HasFiniteImageAtOrigin₂ ρ → ∀ w w', M.dF ρ w w' (cw T ρ) = 0
def OnePunctureCommutingDerivation : Prop := ForAllOnePunctureFrames fun p _ X _ => ∀ ν T, IsNaturalTensorDerivation X.χ 0 ν → CommutesWithGeometric ν → IsOperatorOfFamily ν T → FiniteImageFamilyCondition p T
def LF : Prop := ForAllMatrixFamilies fun p _ _ σ _ _ _ ρ => ∀ (M : OnePunctureFrame _) ρ' D, IsGeneratorMovedFamily ρ ρ' → HasScalarCommutant₃ ρ → IsFamilyDerivation ρ D → D M.x = 0 → ∃ (s : PS p σ) (D' : _), s ≠ 0 ∧ IsFamilyDerivation ρ' D' ∧ D' M.x = 0 ∧ IsRestrictionToZero₂ D' (s • D)
def InducedFamilyExists : Prop := ForAllOnePunctureFrames fun p _ X M => ∀ (O : OpenNormalSubgroup X.Q) y, AvoidsConjugacyClasses (Set.range M.u) O.toSubgroup y → ∃ (d k : ℕ) (ρ : X.Q →* Matrix (Fin (k + 3)) (Fin (k + 3)) (PS p (Fin d))) (D : _),
  IsIntegralFamily₂ ρ ∧ HasScalarCommutant₃ ρ ∧ IsFamilyDerivation ρ D ∧ D M.x = 0 ∧ (D y).trace ≠ 0
def G0 : Prop := ForAllOnePunctureFrames fun _ _ _ M => ∀ y c j, (SurfaceGroupOuterActions.HasOrbitRank (M.q y) c j → HasOrbitRank₂ y c j) ∧ (HasOrbitRank₂ y c j → HasOrbitRank₂ (M.f y) c j)
def PunctureLoopGood : Prop := ForAllOnePunctureFrames fun _ _ _ M => Go' (Set.range (M.f ∘ M.u))
def UniversalCharacterExists₂ : Prop := ForAllFreeProPFrames fun p _ X => ∀ V : Subgroup X.Q, IsOpen (V : Set X.Q) → ∃ (d : ℕ) (y : Fin d → V), ∀ θ : V →* ℂ_[p], IsLocallyConstant θ → ∃ ch c, IsUniversalCharacterData y ch c ∧ ∀ v, ch v 0 = θ v
def CommutantIndependentOfCentre : Prop := ForAllFreeProPFrames fun p _ X => ∀ (σ : Type) [Fintype σ] (V : Subgroup X.Q) (y : σ → V) (ch ch' : V →* PS p σ) c c', IsUniversalCharacterData y ch c → IsUniversalCharacterData y ch' c' → WordsHaveScalarCommutant y ch c → WordsHaveScalarCommutant y ch' c'
def Cv (p : ℕ) [Fact p.Prime] {X : Fr p} (V : Subgroup X.Q) : Prop := ∀ (σ : Type) [Fintype σ] (y : σ → V) (ch : V →* PS p σ) c, IsUniversalCharacterData y ch c → WordsHaveScalarCommutant y ch c
def ScalarCommutantLevelExists : Prop := ForAllOnePunctureFrames fun p _ _ M => ∃ V, M.O1 V ∧ Cv p V
def IntegralWeightProjector : Prop := ForAllFreeProPFrames fun p _ X => ∀ Θ T, (∀ q, ∀ e ∈ X.G, Commute (X.j q) e) → IsNaturalTensorDerivation X.χ 1 Θ → IsRigidFamily₃ Θ → IsOperatorOfFamily Θ T → ∃ P : X.F →ₗ[ℂ_[p]] X.F, ∀ (O : Subgroup X.Q) c f, IsOpen (O : Set X.Q) → IsKilledByIteratedDifferences O c f →
  (∀ (z : ℂ_[p]) (k : ℕ), (fun h => T h - z • h)^[k] f = 0 → P f = if ∃ m : ℤ, z = m then f else 0) ∧ ∀ w, ev w (P f) = P (ev w f)
def IZ : Prop := ForAllFreeProPFrames fun p _ X => ∀ Θ T (σ : Type) [Fintype σ] (V : Subgroup X.Q) (y : σ → V) (ch : V →* PS p σ) c, (∀ q, ∀ e ∈ X.G, Commute (X.j q) e) → IsNaturalTensorDerivation X.χ 1 Θ → IsRigidFamily₃ Θ → IsOperatorOfFamily Θ T → IsUniversalCharacterData y ch c → WordsHaveScalarCommutant y ch c →
  HasIntegerEigenvalues T {f | IsZeroExtendedHom V f} → ∀ W, W = Submodule.span ℂ_[p] (Set.range fun k => ex V (c k · 0)) → HasIntegerEigenvalues T W ∨ ∀ f ∈ W, ∀ (k : ℤ) (m : ℕ), (fun h => T h - (k : ℂ_[p]) • h)^[m] f = 0 → ∃ a : ℂ_[p], f = a • ex V (ch · 0 - 1)
def I0 : Prop := ForAllRigidFrameOperators fun _ _ X M _ _ Θ _ => ∀ T (V : Subgroup X.Q), IsOperatorOfFamily Θ T → IsOpen (V : Set X.Q) → M.q.ker ≤ V → HasIntegerEigenvalues T {f | IsZeroExtendedHom V f}
def I1 : Prop := ForAllRigidFrameOperators fun p _ X M _ _ Θ _ => ∀ T (V N : Subgroup X.Q) (θ : V →* ℂ_[p]), IsOperatorOfFamily Θ T → M.O1 V → Cv p V → IsOpen (N : Set X.Q) → (∀ v : V, v.1 ∈ N → θ v = 1) → N ≤ V → N.Normal →
  (∃ (g : X.Q) (v : V), v.1 = g * M.x * g⁻¹ ∧ θ v = 1) → HasIntegerEigenvalues T {f | IsZeroExtendedHom N f ∧ ∀ (v : V) a, f (v * a * v⁻¹) = θ v * f a}
def IntegralWeightsOfTraceVanishing : Prop := ForAllRigidFrameOperators fun _ _ _ M _ _ Θ Θ' => TracesVanishOutsideClasses M.i (Set.range (M.f ∘ M.u)) Θ' → HasIntegralWeights₂ Θ
def WW : Prop := ForAllRigidFrameOperators fun p _ X _ H s _ _ => FreeProPHodgeTateWeights.openSubgroupHomologyHodgeTate p H X.Q (X.κ.comp s) ∧ CuspedSurfaceGroupWeights.OnlyWeightsZeroOne p (X.κ.comp s)
def EdgeSurvivesCapping : Prop := ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (g k : ℕ) (x : Fin 1 → F) (G : MarkedGraphOfGroups.CuspidalGraphOfGroups F k 1),
  p ≠ 2 → ProP p F → 2 ≤ g → 0 < k → G.Good p x g → ∃ (e : Fin k) (N : OpenNormalSubgroup F), x 0 ∈ N ∧ G.c e ∉ N
def OfV : Prop := (LogarithmConvergenceBounds₂ → FamiliesFromGenerators₂ → GradedRingFree) ∧ (LogarithmConvergenceBounds₂ → WordsAreLogarithmCombinations₂ → K0 → FamiliesFromGenerators₂ → GradedRingFree → LeadingTermCalculus₂) ∧ (LogarithmConvergenceBounds₂ → WordsAreLogarithmCombinations₂ → K0 → WordDecomposition₂ → LeadingTermLieRepresentative → LeadingTermCalculus₂ → LeadingTermsLift) ∧ (LeadingTermLieRepresentative → GradedRingFree → LeadingTermCalculus₂ → LeadingTermsLift → N1) ∧ (LeadingTermCalculus₂ → N1 → C5) ∧ (LogarithmConvergenceBounds₂ → FamiliesFromGenerators₂ → LeadingTermCalculus₂ → OneParameterFamilyStatement ∧ GoodFamilyIdentityPrinciple) ∧ (FamiliesFromGenerators₂ → C4 → C5 → OneParameterFamilyStatement → GoodFamilyIdentityPrinciple → MovedGeneratorFamilyGood) ∧
  (LogarithmConvergenceBounds₂ → FamiliesFromGenerators₂ → K0 → FamilyOperatorExists → OperatorCommutesWithWords → KX → CommutingDerivationFamilyProperty) ∧ (FamiliesFromGenerators₂ → FamilyOperatorExists → CommutingDerivationFamilyProperty → MovedGeneratorFamilyGood → TriangularFamilyScalarCentraliser → FamilyMinorsStatement → OnePunctureCommutingDerivation) ∧ (FamiliesFromGenerators₂ → LF ∧ UniversalCharacterExists₂) ∧ (MarkedInducedFamilyExists → InducedFamilyExists) ∧ (LogarithmConvergenceBounds₂ → G0) ∧ (FamiliesFromGenerators₂ → MovedGeneratorFamilyGood → BoundedOrbitDichotomy → LF → InducedFamilyExists → G0 → PunctureLoopGood) ∧ (LogarithmConvergenceBounds₂ → K0 → CommutantIndependentOfCentre) ∧
  (LogarithmConvergenceBounds₂ → WordsAreLogarithmCombinations₂ → StableNormalLevels → FamilyOperatorExists → IntegralWeightProjector) ∧ (LogarithmConvergenceBounds₂ → FamilyOperatorExists → OperatorGroupLawCompatibility → IntegralWeightProjector → IZ) ∧ (LogarithmConvergenceBounds₂ → FamilyOperatorExists → LayerCohomologyBasis → StableFunctionSpaceDescent → I0) ∧ (LogarithmConvergenceBounds₂ → FamilyOperatorExists → LayerCohomologyBasis → StableFunctionSpaceDescent → UniversalCharacterExists₂ → IZ → I0 → I1) ∧ (LogarithmConvergenceBounds₂ → FamilyOperatorExists → LayerCohomologyBasis → AV → ScalarCommutantLevelExists → I0 → I1 → IntegralWeightsOfTraceVanishing) ∧
  (FamilyOperatorExists → JordanDecomposition₂ → OnePunctureCommutingDerivation → MetabelianMultiplicationProperty → PunctureLoopGood → TraceVanishingOfRigid → IntegralWeightsOfTraceVanishing → G1 → UniformWeightsOfMetabelian₂ → WW) ∧ (LayerCohomologyBasis → SectionOperators → WW → EdgeSurvivesCapping → LocalCurveComparison → SurfaceActionLimitTower.OpenImageCriterion → CurveFamilyReduction.FamilyHasCurveFibres → SurfaceActionLimitTower.HyperbolicOneFibreCriterion → SurfaceActionLimitTower.OnePunctureOpenImageCriterion)
end ProPGrothendieck.SurfaceGroupOuterActions.K
