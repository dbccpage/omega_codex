import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OncePuncturedGenusOne
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.FirstOrderBlockStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Assembly.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Assembly.NormalClosureDefs

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.E
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom EventuallyMatrixRelation isBasePointData)
open ProPGrothendieck.SurfaceGroupOuterActions.A (dw fq)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
structure GenusData where
  g : ℕ
abbrev GenusData.I (C : GenusData) : Type := Fin C.g ⊕ Fin C.g
section
variable (p : ℕ) [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] (a b : Fin 1 → Q) (G : Set (MulAut Q))
def HasOpenImageGenusOne : Prop := ∃ N : ℕ, ∀ v w : Fin 1 → Q, (∀ l m : Q →* Multiplicative ℤ_[p], Continuous l → Continuous m → om p v w l m = om p a b l m) →
  (∀ l : Q →* Multiplicative ℤ_[p], Continuous l → ∀ i, (p : ℤ_[p]) ^ N ∣ (l (v i / a i)).toAdd ∧ (p : ℤ_[p]) ^ N ∣ (l (w i / b i)).toAdd) →
  ∃ e ∈ G, ∀ l : Q →* Multiplicative ℤ_[p], Continuous l → ∀ i, l (e (a i)) = l (v i) ∧ l (e (b i)) = l (w i)
def Tr (e : Q → Q) : Prop := ∀ l : Q →* Multiplicative ℤ_[p], Continuous l → ∀ y, l (e y) = l y
variable {p}
def IsLoopNormalizedCocycle (n : ℕ) (ψ : Q →* ℂ_[p]) (c : Q → ℂ_[p]) : Prop := Continuous ψ ∧ (∀ y, ψ y ^ p ^ n = 1) ∧ Continuous c ∧ c (rel a b) = 1 ∧ ∀ y z, c (y * z) = c y + ψ y * c z
variable (p)
def AgreeingCharactersOneClass (n : ℕ) : Prop := ∃ (y : Q) (l : Q →* Multiplicative ℤ_[p]), Continuous l ∧ (l y).toAdd = 1 ∧ ∀ (ψ ψ' : Q →* ℂ_[p]) c c', IsLoopNormalizedCocycle a b n ψ c → IsLoopNormalizedCocycle a b n ψ' c' → ψ y = ψ' y → ψ y ≠ 1 →
  ∀ e ∈ G, Tr p e → ∀ z z', (c (e z) - c z) * (ψ' z' - 1) = (c' (e z') - c' z') * (ψ z - 1)
end
structure OnePunctureMarking {p : ℕ} [Fact p.Prime] (X : Fr p) where
  B : Fr p
  e : Fin 1 ⊕ Fin 1 ≃ X.I
  u : Multiplicative ℤ_[p] →* X.Q
  i : B.Q →* B.J
  f : X.Q ≃* B.Q
  φ : X.E →* B.E
  con : Continuous u ∧ Continuous f ∧ Continuous φ
  lop : u (.ofAdd 1) = rel (X.z ∘ e ∘ .inl) (X.z ∘ e ∘ .inr) ∧ ∀ a s, X.κ a (u (.ofAdd s)) = u (.ofAdd (X.χ a * s))
  cen : ∀ y, ∀ a ∈ X.G, Commute (X.j y) a
  op : HasOpenImageGenusOne p (X.z ∘ e ∘ .inl) (X.z ∘ e ∘ .inr) (X.κ '' X.G)
  auxiliaryFullCondition : IsFibreMap B i ∧ (∀ a y, f (X.κ a y) = B.κ (φ a) (f y)) ∧ B.χ.comp φ = X.χ ∧ X.G.map φ ≤ B.G ∧ φ.range ⊔ B.j.range = ⊤
abbrev OnePunctureMarking.C {p : ℕ} [Fact p.Prime] {X : Fr p} (_ : OnePunctureMarking X) : GenusData := ⟨1⟩
def IsScalarCommutantPair {C n : Type} [Field C] [Fintype n] [DecidableEq n] (S : Set ℕ) (Y : Fin 1 ⊕ Fin 1 → Matrix n n C) : Prop := (∀ Z, (∀ k, Z * Y k = Y k * Z) → ∃ s : C, Z = scalar n s) ∧ (∃ k, (Y k).trace ≠ 0) ∧
  ∀ (l₀ : ℕ) ξ, (∀ x u : Fin 1 ⊕ Fin 1 → C, ∀ m ∈ S, l₀ ≤ m → (fq m (∑ k, x k • du Y ξ k) (∑ k, u k • du Y ξ k)).snd = 0) → ∃ (Z : Matrix n n C) (s : _ → C), ∀ k, ξ k = Z * Y k - Y k * Z + scalar n (s k)
section
variable {p : ℕ} [Fact p.Prime] {X : Fr p} (M : OnePunctureMarking X) {σ n : Type} [Fintype n] [DecidableEq n] (ρ : X.Q →* Matrix n n (PS p σ))
abbrev OnePunctureMarking.z : M.C.I → X.Q := X.z ∘ M.e
abbrev OnePunctureMarking.x : X.Q := M.u (.ofAdd 1)
abbrev OnePunctureMarking.ι : M.C.I → GeneratorFreeAlgebra₂ X := FreeAlgebra.ι ℚ_[p] ∘ M.e
def OnePunctureMarking.dF (w w' : WordCombination X) (D : X.Q → Matrix n n (PS p σ)) : PS p σ :=
  (ck (du (ρ ∘ M.z) (D ∘ M.z)) (du (cw (ev w) ρ ∘ M.z) (cw (ev w) D ∘ M.z)) (du (cw (ev w') ρ ∘ M.z) (cw (ev w') D ∘ M.z))).snd
def OnePunctureMarking.Gd (i : ℕ) : Prop := HasScalarCommutant₃ ρ ∧ ∀ D, IsFamilyDerivation ρ D → ((∀ w w', M.dF ρ w w' D = 0) → IsInnerUpToScalar₂ ρ D) ∧ (D M.x = 0 → ∃ (s : PS p σ) (t : X.Q → PS p σ) (c : WordCombination X →₀ PS p σ), s ≠ 0 ∧
  (∀ w ∈ c.support, HasOrderWithLeadingTerm w i 0) ∧ ∀ y, s • D y = t y • ρ y + c.sum fun w a => a • cw (ev w) ρ y)
def OnePunctureMarking.IsScalarCommutantConePoint (i : ℕ) (Y : X.I → Matrix n n ℂ_[p]) : Prop := (∀ Z, (∀ k, Z * Y k = Y k * Z) → ∃ s, Z = scalar n s) ∧ ∀ ξ, ((∀ m m' δ δ', IsHomogeneousLeadingTerm₂ m δ → IsHomogeneousLeadingTerm₂ m' δ' →
    (mu (FreeAlgebra.lift ℚ_[p] (du Y ξ) ∘ δ ∘ M.e) (FreeAlgebra.lift ℚ_[p] (du Y ξ) ∘ δ' ∘ M.e)).trace.snd = 0) → ∃ Z, ∀ k, ξ k = Z * Y k - Y k * Z) ∧ (mu (Y ∘ M.e) (ξ ∘ M.e) + mu (ξ ∘ M.e) (Y ∘ M.e) = 0 →
  ξ ∈ Submodule.span ℂ_[p] {ζ | (∀ k, ∃ s, ζ k = scalar n s) ∨ ∃ m > i, ∃ δ, IsHomogeneousLeadingTerm₂ m δ ∧ ζ = FreeAlgebra.lift ℚ_[p] Y ∘ δ})
def OnePunctureMarking.O1 (V : Subgroup X.Q) : Prop := V.Normal ∧ V.index = p ∧ IsOpen (V : Set X.Q) ∧ ∃ o, ∀ i ≠ .inl o, M.z i ∈ V
variable (o : Fin M.C.g)
abbrev OnePunctureMarking.J : Type := {i : M.C.I // i ≠ .inl o}
structure LineCharacters where
  ch : rootsOfUnity p ℂ_[p] → X.Q →* PS p Unit
  c : rootsOfUnity p ℂ_[p] → M.J o → X.Q → PS p Unit
  con : ∀ ζ I, (Continuous fun y => ch ζ y I) ∧ ∀ k, Continuous fun y => c ζ k y I
  val : ∀ ζ i, ch ζ (M.z i) = (if i = .inl o then (ζ.1 : ℂ_[p]) • (1 + MvPowerSeries.X ()) else 1) ∧ ∀ k, c ζ k (M.z i) = if i = k.1 then 1 else 0
  cocycleMul : ∀ ζ k x y, c ζ k (x * y) = c ζ k x + ch ζ x * c ζ k y
variable {M o} (L : LineCharacters M o)
def LineCharacters.W : Set (WordCombination X) := {w | ∀ ζ f, Continuous f → (∀ x y, f (x * y) = f x + L.ch ζ x 0 * f y) → ev w f = 0}
def LineCharacters.α (ζ : rootsOfUnity p ℂ_[p]) (w : WordCombination X) : PS p Unit := SurfaceGroupOuterActions.M.cf (ev w) (L.c ζ ⟨.inr o, Sum.inr_ne_inl⟩) (M.z (.inl o))
def LineCharacters.FormsPairwiseIndependent : Prop := ∀ ζ ζ' (r s : PS p Unit), ζ ≠ ζ' → (∀ w ∈ L.W, r * L.α ζ w = s * L.α ζ' w) → r = 0
end
def OnePunctureMarking.TwoMinorsCondition {p : ℕ} [Fact p.Prime] {X : Fr p} (M : OnePunctureMarking X) {σ n : Type} [Fintype n] [DecidableEq n] (b : Prop) (ρ : X.Q →* Matrix n n (PS p σ)) (i : ℕ) : Prop := HasScalarCommutant₃ ρ ∧
  (∃ (D : Fin ((2 * M.C.g - 1) * Fintype.card n ^ 2 + 1) → X.Q → Matrix n n (PS p σ)) (w w' : _ → WordCombination X),
    (∀ j, IsFamilyDerivation ρ (D j) ∧ (b → ∃ (m : M.C.I) (k l : n), D j ∘ M.z = Pi.single (M := fun _ => Matrix n n (PS p σ)) m (single k l 1))) ∧ (of fun k j => M.dF ρ (w k) (w' k) (D j)).det ≠ 0) ∧
  ∃ (v : Fin ((2 * M.C.g - 1) * Fintype.card n ^ 2 + 1) → M.C.I → Matrix n n (PS p σ)) (s : _ → M.C.I × n × n), (of fun k j => v j (s k).1 (s k).2.1 (s k).2.2).det ≠ 0 ∧
    ∀ j, (∃ k, v j = Pi.single k (ρ (M.z k))) ∨ ∃ w, HasOrderWithLeadingTerm w i 0 ∧ v j = cw (ev w) ρ ∘ M.z
def ForAllMarkings (T : ∀ (p : ℕ) [Fact p.Prime] (X : Fr p), OnePunctureMarking X → Prop) : Prop := ForAllFreeProPFrames fun p _ X => ∀ M, T p X M
def ForAllMarkedRigidPoints (T : ∀ (p : ℕ) [Fact p.Prime] (X : Fr p) (M : OnePunctureMarking X) (H : Subgroup (padicInertiaSubgroup p)), (H →* X.E) → Fam p X.E → Fam p M.B.E → Prop) : Prop := ForAllMarkings fun p _ X M => ∀ H s Θ Θ',
  IsInertiaSectionWithSenOperators₂ s Θ → IsRigidFamily₃ Θ → IsInertiaSectionWithSenOperators₂ (M.φ.comp s) Θ' → TracesVanishOutsideClasses M.i (Set.range (M.f ∘ M.u)) Θ' → T p X M H s Θ Θ'
def ForAllLineCharacters (T : ∀ (p : ℕ) [Fact p.Prime] (X : Fr p) (M : OnePunctureMarking X) (o : Fin M.C.g), LineCharacters M o → Prop) : Prop := ForAllMarkings fun p _ X M => ∀ o L, T p X M o L
def LineCharactersExist : Prop := ForAllMarkings fun _ _ _ M => ∀ o, Nonempty (LineCharacters M o) ∧ ∃ V, M.O1 V ∧ ∀ i ≠ .inl o, M.z i ∈ V
def ChangeOfCentre : Prop := ForAllLineCharacters fun p _ _ M o L => ∃ (A : Subalgebra ℂ_[p] (PS p Unit)) (τ : rootsOfUnity p ℂ_[p] →* (A ≃ₐ[ℂ_[p]] A)), ∀ (R : (_ → PS p Unit) → Prop),
  (∀ f, R f ↔ ∀ ζ, ∃ h : f ζ ∈ A, ∀ η, (τ η ⟨_, h⟩).1 = f (η * ζ)) → ∀ y w, (R fun ζ => L.ch ζ y) ∧ (∀ k, R fun ζ => SurfaceGroupOuterActions.M.cf (ev w) (L.c ζ k) y) ∧
    ∀ ε k l (d : _ → _ → PS p Unit), (∀ ζ, (∀ I, Continuous fun x => d ζ x I) ∧ (∀ i, d ζ (M.z i) = 0) ∧ ∀ x y, d ζ (x * y) = d ζ x + L.ch (ε * ζ) x * d ζ y + L.c ε l x 0 • (L.ch ζ x * L.c ζ (k : M.J o) y)) →
      R fun ζ => SurfaceGroupOuterActions.M.cf (ev w) (d ζ) y
def LeadingTermCalculus : Prop := ForAllMarkings fun p _ X M => (∃ e : X.E →₀ ℚ_[p], ∀ f, IsKilledByIteratedDifferences ⊤ 2 f → f 1 = 0 → eu e f = f) ∧ (∀ A ∈ LieAlgebra.Symplectic.sp (Fin M.C.g) ℚ_[p], ∀ δ, (∀ i, δ (M.e i) = ∑ k, A i k • M.ι k) → IsHomogeneousLeadingTerm₂ 0 δ) ∧
  (∀ m (δ δ' : X.I → GeneratorFreeAlgebra₂ X) (c : ℚ_[p]), IsHomogeneousLeadingTerm₂ m δ → IsHomogeneousLeadingTerm₂ m δ' → IsHomogeneousLeadingTerm₂ m (δ + c • δ')) ∧ (∀ m m' (δ δ' : X.I → GeneratorFreeAlgebra₂ X), IsHomogeneousLeadingTerm₂ m δ → IsHomogeneousLeadingTerm₂ m' δ' → IsHomogeneousLeadingTerm₂ (m + m') fun i => dw δ (δ' i) - dw δ' (δ i)) ∧
  (∀ m (δ : X.I → GeneratorFreeAlgebra₂ X), IsHomogeneousLeadingTerm₂ m δ → mu (δ ∘ M.e) M.ι + mu M.ι (δ ∘ M.e) = 0) ∧ ∀ (w : WordCombination X) f, HasGeometricDecay f → ev w f M.x = 0
def TwoMinorsCriterion : Prop := ForAllMatrixFamilies fun _ _ _ _ _ _ _ ρ => ∀ (M : OnePunctureMarking _) i, (M.Gd ρ i → M.TwoMinorsCondition True ρ i) ∧ (M.TwoMinorsCondition False ρ i → M.Gd ρ i)
def MarkedLeadingTerms : Prop := ForAllMarkings fun p _ X M => ∀ (n : Type) [Fintype n] [DecidableEq n] [Nonempty n] (α : X.Q →* Matrix n n (PS p Unit)) i, IsIntegralFamily₂ α → (∀ y k l, (α y - 1) k l 0 = 0) →
  M.IsScalarCommutantConePoint i (fun k => of fun l m => α (X.z k) l m (.single () 1)) → M.Gd α i
def MarkedFamilyIdentityPrinciple : Prop := ForAllMatrixFamilies fun p _ _ σ _ _ _ ρ => ∀ (M : OnePunctureMarking _) i (t : σ → ℂ_[p]), (∀ ρ', IsSpecialisationAt ρ t ρ' → M.Gd ρ' i → M.Gd ρ i) ∧
  (M.Gd ρ i → ∃ t' ρ', IsSpecialisationAt ρ t' ρ' ∧ M.Gd ρ' i)
def GoodMarkedFamilyExists : Prop := ForAllMatrixFamilies fun _ _ _ _ n _ _ ρ => (∃ ρ', IsGeneratorMovedFamily ρ ρ') ∧ ∀ (M : OnePunctureMarking _) ρ' i, 3 ≤ Fintype.card n → IsGeneratorMovedFamily ρ ρ' → M.Gd ρ' i
def MarkedFamilyOperatorStatement : Prop := ForAllMatrixFamilies fun _ _ X _ _ _ _ ρ => ∀ (M : OnePunctureMarking X) ν T, IsNaturalTensorDerivation X.χ 0 ν → CommutesWithGeometric ν → IsOperatorOfFamily ν T → HasFiniteImageAtOrigin₂ ρ → ∀ w w', M.dF ρ w w' (cw T ρ) = 0
def OperatorFiniteImageCondition : Prop := ForAllMarkings fun p _ X _ => ∀ ν T, IsNaturalTensorDerivation X.χ 0 ν → CommutesWithGeometric ν → IsOperatorOfFamily ν T → FiniteImageFamilyCondition p T
def LF : Prop := ForAllMatrixFamilies fun p _ _ σ _ _ _ ρ => ∀ (M : OnePunctureMarking _) ρ' D, IsGeneratorMovedFamily ρ ρ' → HasScalarCommutant₃ ρ → IsFamilyDerivation ρ D → D M.x = 0 → ∃ (s : PS p σ) (D' : _), s ≠ 0 ∧ IsFamilyDerivation ρ' D' ∧ D' M.x = 0 ∧ IsRestrictionToZero₂ D' (s • D)
def MarkedLargeOrbits : Prop := ForAllMarkings fun _ _ _ M => Go' (Set.range (M.f ∘ M.u))
def MarkedSubgroupExists : Prop := ForAllMarkings fun p _ _ M => ∃ V, M.O1 V ∧ Cv p V
def I1 : Prop := ForAllMarkedRigidPoints fun p _ X M _ _ Θ _ => ∀ T (V N : Subgroup X.Q) (θ : V →* ℂ_[p]), IsOperatorOfFamily Θ T → M.O1 V → Cv p V → IsOpen (N : Set X.Q) → (∀ v : V, v.1 ∈ N → θ v = 1) → N ≤ V → N.Normal →
  (∃ (g : X.Q) (v : V), v.1 = g * M.x * g⁻¹ ∧ θ v = 1) → HasIntegerEigenvalues T {f | IsZeroExtendedHom N f ∧ ∀ (v : V) a, f (v * a * v⁻¹) = θ v * f a}
def WW : Prop := ForAllMarkedRigidPoints fun p _ X _ H s _ _ => FreeProPHodgeTateWeights.openSubgroupHomologyHodgeTate p H X.Q (X.κ.comp s) ∧ CuspedSurfaceGroupWeights.OnlyWeightsZeroOne p (X.κ.comp s)
def MarkedIntegralWeights : Prop := ForAllMarkedRigidPoints fun _ _ _ _ _ _ Θ _ => HasIntegralWeights₂ Θ
def SymplecticMovesLeadingTerms : Prop := ForAllMarkings fun p _ X M => ∃ η > (0 : ℝ), ∀ S ∈ symplecticGroup (Fin 1) ℚ_[p], (∀ i k, ‖(S - 1) i k‖ ≤ η) → ∀ m (δ δ' : X.I → GeneratorFreeAlgebra₂ X), IsHomogeneousLeadingTerm₂ m δ →
  (∀ i, ∑ k, S i k • δ' (M.e k) = FreeAlgebra.lift ℚ_[p] (fun j => ∑ k, S (M.e.symm j) k • M.ι k) (δ (M.e i))) → IsHomogeneousLeadingTerm₂ m δ'
def LA : Prop := ∀ (p : ℕ) [Fact p.Prime] (t f : PowerSeries ℂ_[p]) (g P : Polynomial ℂ_[p]), t.constantCoeff = 0 → (1 + .X) * PowerSeries.derivative (R := ℂ_[p]) t = 1 → SurfaceGroupOuterActions.B.ConvergesOnOpenPolydisc₄ (σ := Unit) f → g ≠ 0 →
  t * f = g * Polynomial.aeval t P → P.coeff 0 = 0
def N0 : Prop := ForAllMarkings fun p _ X M => {m | ∃ δ : X.I → GeneratorFreeAlgebra₂ X, IsHomogeneousLeadingTerm₂ m δ ∧ FreeAlgebra.lift ℚ_[p] (fun j => if j = M.e (.inl 0) then !![1, 0; 0, 0] else !![0, (1 : ℚ_[p]); 0, 0]) (δ (M.e (.inl 0))) 0 1 ≠ 0}.Infinite
def N1 : Prop := ForAllMarkings fun p _ X M => {m | Even m ∧ ∃ δ : X.I → GeneratorFreeAlgebra₂ X, IsHomogeneousLeadingTerm₂ m δ ∧ δ (M.e (.inl 0)) = (fun t => ⁅M.ι (.inl 0), t⁆)^[m] (M.ι (.inr 0)) ∧ ∀ (φ : GeneratorFreeAlgebra₂ X →ₐ[ℚ_[p]] ℚ_[p]) i, φ (δ i) = 0}.Infinite
def C4 : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : Type) [Fintype n] [DecidableEq n] (S : Set ℕ), S.Infinite → (∀ m ∈ S, Even m) → 3 ≤ Fintype.card n → ∃ Y : Fin 1 ⊕ Fin 1 → Matrix n n ℂ_[p], IsScalarCommutantPair S Y
def C5 : Prop := ForAllMarkings fun p _ X M => ∃ S : Set ℕ, S.Infinite ∧ (∀ m ∈ S, Even m) ∧ ∀ (n : Type) [Fintype n] [DecidableEq n] i (Y : X.I → Matrix n n ℂ_[p]), IsScalarCommutantPair S (Y ∘ M.e) → M.IsScalarCommutantConePoint i Y
def InducedFamilyExtraLine : Prop := ForAllMarkings fun p _ X M => ∀ (O : OpenNormalSubgroup X.Q) y, AvoidsConjugacyClasses (Set.range M.u) O.toSubgroup y → ∃ (d k : ℕ) (ρ : X.Q →* Matrix (Fin (k + 3)) (Fin (k + 3)) (PS p (Fin d))) (D : _),
  IsIntegralFamily₂ ρ ∧ HasScalarCommutant₃ ρ ∧ IsFamilyDerivation ρ D ∧ D M.x = 0 ∧ (k + 3 : ℕ) * (D y).trace ≠ (ρ y).trace * (D y * ρ y⁻¹).trace
def I0 : Prop := ForAllMarkedRigidPoints fun _ _ X M _ _ Θ _ => ∀ T (V : Subgroup X.Q), IsOperatorOfFamily Θ T → IsOpen (V : Set X.Q) → Kx M.x ≤ V → HasIntegerEigenvalues T {f | IsZeroExtendedHom V f}
def NP : Prop := ForAllLineCharacters fun _ _ _ _ _ L => L.FormsPairwiseIndependent
def IndependentFormsCriterion : Prop := ForAllLineCharacters fun p _ _ M _ L => ∀ V, M.O1 V → L.FormsPairwiseIndependent → Cv p V
def A2 (T : ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q], (_ _ : Fin 1 → Q) → (Multiplicative ℤ_[p] →* Q) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] (a b : Fin 1 → Q) (u : Multiplicative ℤ_[p] →* Q),
    p ≠ 2 → ProP p Q → SurfaceActionLimitTower.F2 p a b → Continuous u → u (.ofAdd 1) = rel a b → T p Q a b u
def CuspLoopProperties : Prop := A2 fun p _ Q _ _ _ a b u => CuspedSurfaceGroupWeights.MarkSys p a b (fun _ : Fin 1 => (rel a b)⁻¹) ∧ u.range = Cyc (rel a b) ∧ (∀ d, d * rel a b * d⁻¹ ∈ u.range → d ∈ u.range) ∧
  ∀ (κ : Q →* Q) q c, Continuous κ → κ (rel a b) = q * u (.ofAdd c) * q⁻¹ → (∀ s, κ (u (.ofAdd s)) = q * u (.ofAdd (c * s)) * q⁻¹) ∧
    ∀ l m : Q →* Multiplicative ℤ_[p], Continuous l → Continuous m → om p (κ ∘ a) (κ ∘ b) l m = c * om p a b l m
def WeightsAtPoint : Prop := A2 fun p _ Q _ _ _ a b u => ∀ (Γ E : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [T2Space Γ] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
  r (B : Subgroup Γ) In (j : Q →* E) (π : E →* Γ) (κ : E →* MulAut Q), isBasePointData r B In → Continuous j → Function.Injective j → Continuous π → Function.Surjective π → π.ker = j.range →
  (∀ e q, j (κ e q) = e * j q * e⁻¹) → (∀ e, In (π e) → ∃ q, κ e = MulAut.conj q) → (∀ e, ∃ q, κ e (rel a b) = q * u (.ofAdd (padicCyclotomicChar (r (π e)) : ℤ_[p]ˣ)) * q⁻¹) →
  HasOpenImageGenusOne p a b (κ '' {e | r (π e) = 1}) → HasWeightsZeroOneAlong p (fun e => κ e) (r ∘ π) (π ⁻¹' B)
def IsOneLoop {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] (x : Q) (G : Set (MulAut Q)) : Prop := ∃ y t : Q, (Subgroup.closure {y, t}).topologicalClosure = ⊤ ∧
  ∀ D, D = (Subgroup.closure {y, t * y * t⁻¹}).topologicalClosure → x ∈ D ∧ ∀ e ∈ G, e x ∈ Cyc x → ∀ d ∈ D, e d ∈ D
def CurveOrNode : Prop := A4 fun p _ _ _ _ _ _ _ _ g n _ _ x _ r κ => g = 1 → n = 1 → ∀ c, IsOneLoop (x c) (Set.range κ) ∨ ∃ k : IntermediateField ℚ_[p] (PadicAlgCl p), FiniteDimensional ℚ_[p] k ∧ k.fixingSubgroup = r.range ∧
  SurfaceActionLimitTower.IsHyperbolicCurveOuterAction p {p} (insert {1} {S | ∃ c q, S = Cyc (q * x c * q⁻¹)}) fun (σ : PadicAlgCl p ≃ₐ[k] PadicAlgCl p) c => ∃ e, ⇑σ = r e ∧ c = κ e
def NonSplitPoint : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → MarkedLine.ForallCurvesOverPadicFields p fun _ Ω _ _ _ F D _ => ∀ (U : OpenSubgroup (Ω ≃ₐ[F] Ω)) (I : Type) [Finite I] (c : I → U → PadicAlgCl p),
  (∀ i, Continuous (c i) ∧ FiniteDimensional ℚ_[p] (Submodule.span ℚ_[p] (Set.range (c i))) ∧ (∀ s t, c i (s * t) = c i s + (ProPGrothendieck.ck p s.1 : ℚ_[p]) • c i t) ∧
    (∀ V, SurfaceActionLimitTower.LiesOverPointOutsideDivisor D V → ∀ s : U, (∀ y ∈ V, V.valuation (s.1 y - y) < 1) → c i s = 0) ∧ ∃ s : U, s.1 ∈ ProPGrothendieck.Ge F ∧ c i s ≠ 0) →
  ∃ V, SurfaceActionLimitTower.LiesOverPointOutsideDivisor D V ∧ ∀ i a, ∃ s : U, (∀ y, s.1 y ∈ V ↔ y ∈ V) ∧ c i s ≠ ((ProPGrothendieck.ck p s.1 : ℚ_[p]) - 1) • a
def NodesAtAllPoints : Prop := A2 fun p _ Q _ _ _ a b u => MarkedLine.ForallCurvesOverPadicFields p fun _ Ω _ _ _ F D _ => ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] (π : E →* (Ω ≃ₐ[F] Ω)) (κ : E →* MulAut Q) n,
  Continuous π → Function.Surjective π → (Continuous fun z : E × Q => κ z.1 z.2) → (∀ e, κ e (rel a b) = u (.ofAdd (ProPGrothendieck.ck p (π e)))) →
  (∀ V, SurfaceActionLimitTower.LiesOverPointOutsideDivisor D V → IsOneLoop (rel a b) (κ '' {e | ∀ y, π e y ∈ V ↔ y ∈ V}) ∧ ∀ e, (∀ y ∈ V, V.valuation (π e y - y) < 1) → ∃ s, κ e = MulAut.conj (u s)) → AgreeingCharactersOneClass p a b (κ '' {e | π e ∈ ProPGrothendieck.Ge F}) n
def A5 (T : ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q], (_ _ : Fin 1 → Q) → Set (MulAut Q) → Prop → Prop) : Prop := A2 fun p _ Q _ _ _ a b _ => ∀ (G : Subgroup (MulAut Q))
  (ch : Q →* PS p Unit) (c : Q → PS p Unit), (∀ e ∈ G, Continuous e ∧ e (rel a b) = rel a b) → HasOpenImageGenusOne p a b G → (∀ I, (Continuous fun y => ch y I) ∧ Continuous fun y => c y I) → ch (a 0) = 1 + MvPowerSeries.X () →
    ch (b 0) = 1 → c (a 0) = 0 → c (b 0) = 1 → (∀ y z, c (y * z) = c y + ch y * c z) → T p Q a b G (∀ e ∈ G, Tr p e → ∃ k : ℂ_[p], c (e (a 0)) = k • MvPowerSeries.X () ^ 2)
def P1 : Prop := A5 fun p _ _ _ _ a b G h => (∀ n, AgreeingCharactersOneClass p a b G n) → h
def P2 : Prop := A5 fun _ _ _ _ _ _ _ _ h => ¬ h
def OfE : Prop := (LeadingTermCalculus → LineCharactersExist → LA → N0) ∧ (LeadingTermCalculus → N0 → N1) ∧ (LeadingTermCalculus → SymplecticMovesLeadingTerms → N1 → C5) ∧ (LeadingTermCalculus → TwoMinorsCriterion ∧ (TwoMinorsCriterion → MarkedLeadingTerms ∧ MarkedFamilyIdentityPrinciple)) ∧ (C4 → C5 → MarkedLeadingTerms → MarkedFamilyIdentityPrinciple → GoodMarkedFamilyExists) ∧ (MarkedFamilyOperatorStatement → GoodMarkedFamilyExists → OperatorFiniteImageCondition) ∧ (GoodMarkedFamilyExists → LF → InducedFamilyExtraLine → MarkedLargeOrbits) ∧ (LeadingTermCalculus → ChangeOfCentre → LA → N1 → NP) ∧
  (LeadingTermCalculus → IndependentFormsCriterion) ∧ (LineCharactersExist → NP → IndependentFormsCriterion → MarkedSubgroupExists) ∧ (I0 → I1) ∧ (MarkedSubgroupExists → I0 → I1 → MarkedIntegralWeights) ∧ (OperatorFiniteImageCondition → MarkedIntegralWeights → WW) ∧ (CuspLoopProperties → MarkedLargeOrbits → WW → WeightsAtPoint) ∧ (CuspLoopProperties → NonSplitPoint → NodesAtAllPoints) ∧ (LA → P2) ∧ (CuspLoopProperties → WeightsAtPoint → CurveOrNode → NodesAtAllPoints → P1 → P2 → SurfaceActionLimitTower.HyperbolicOneFibreCriterion → SurfaceActionLimitTower.FLe)
end ProPGrothendieck.SurfaceGroupOuterActions.K.E
