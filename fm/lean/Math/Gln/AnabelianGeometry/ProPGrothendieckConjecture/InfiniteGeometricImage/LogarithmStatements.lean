import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.SolubleCaseStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.PolynomialLayers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.TameDefs

noncomputable section
namespace ProPGrothendieck.SO.F
open Filter Topology Matrix AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup Ac)
open ProPGrothendieck.SurfaceGroupOuterActions (Fam bc IsNaturalTensorDerivation)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open ProPGrothendieck.VirtuallySolubleAction (HoldsForPowersOnAllLayers br IsPolynomialAlongLayer)
def lm {A : Type} (p : ℕ) [Fact p.Prime] [Ring A] [Algebra ℂ_[p] A] [TopologicalSpace A] (a : A) : A := limUnder atTop fun k : ℕ => ((p : ℂ_[p]) ^ k)⁻¹ • (a ^ p ^ k - 1)
section
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {Z : Ac Y} (𝓦 : Set (Subgroup Z.E)) (Θ : Fam p Z.E) {n : ℕ} (ρ : Z.E →* Matrix (Fin n) (Fin n) ℚ_[p])
abbrev ch (e : Z.E) : ℤ_[p]ˣ := padicCyclotomicChar (Z.pr e)
def IsVirtuallyOuterModule : Prop := Continuous ρ ∧ Z.κ.ker ≤ ρ.ker ∧ ∀ᶠ q in 𝓝 1, ρ (Z.j q) = 1
def HoldsNearIdentityInKernel (R : Z.E → Prop) : Prop := ∀ I ∈ 𝓦, ∀ᶠ e in 𝓝 1, e ∈ I → Z.pr e = 1 → R e
def StableWithFiniteActions (M : Submodule ℚ_[p] (Fin n → ℚ_[p])) : Prop := (∀ e, ∀ v ∈ M, ρ e *ᵥ v ∈ M) ∧ HoldsNearIdentityInKernel 𝓦 fun e => ∀ v, ρ e *ᵥ v - v ∈ M ∧ (v ∈ M → ρ e *ᵥ v = v)
def IsInertiaFamily : Prop := 𝓦.Nonempty ∧ IsNaturalTensorDerivation ch 1 Θ ∧ (∀ I ∈ 𝓦, IsClosed (I : Set Z.E) ∧ Z.j.range ≤ I ∧ (∀ e, I.map (MulAut.conj e).toMonoidHom ∈ 𝓦) ∧ (∀ e ∈ I, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ e) ∧ Z.pr e ∈ padicInertiaSubgroup p) ∧
    ∀ᶠ σ : padicInertiaSubgroup p in 𝓝 1, σ.1 ∈ I.map Z.pr) ∧ ∀ n (ρ : Z.E →* Matrix (Fin n) (Fin n) ℚ_[p]), IsVirtuallyOuterModule ρ →
  (HoldsNearIdentityInKernel 𝓦 (ρ · = 1) → ∀ I ∈ 𝓦, ProPGrothendieck.SurfaceGroupOuterActions.C.EventuallyMatrixRelation I Z.pr ρ (ProPGrothendieck.SurfaceGroupOuterActions.C.SenExponentialRelation (Θ _ ρ)) ∧ ∀ I' ∈ 𝓦, ∀ᶠ z : Z.E × Z.E in 𝓝 1, z.1 ∈ I → z.2 ∈ I' → Z.pr z.1 = Z.pr z.2 → ρ z.1 = ρ z.2) ∧
    (∀ M, StableWithFiniteActions 𝓦 ρ M → ∀ g y, Z.pr g = 1 → Θ _ ρ *ᵥ y = 0 → ((Θ _ ρ - 1) * Θ _ ρ * bc (ρ g)) *ᵥ y = 0) ∧ (IsNilpotent (Θ _ ρ) → HoldsNearIdentityInKernel 𝓦 (ρ · = 1))
def GeometricInertiaUnion : Set (MulAut Y.Q) := {k | ∃ I ∈ 𝓦, ∃ e ∈ I, Z.pr e = 1 ∧ Z.κ e = k}
def GeometricInertiaClosure (P : Subgroup Z.E) : Subgroup Z.E := (Subgroup.closure {e | e ∈ P ∧ Z.pr e = 1 ∧ ∃ I ∈ 𝓦, e ∈ I}).topologicalClosure
def ul (D : Subgroup Z.E) : Submodule ℂ_[p] (Matrix (Fin n) (Fin n) ℂ_[p]) := .span _ ((fun e => lm p (bc (ρ e))) '' D)
end
section
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} (S : Set (MulAut Y.Q)) (s : MulAut Y.Q) (e : ℂ_[p])
def HasGeneralizedWeight (β : ℂ_[p]) (l : Y.Q → ℂ_[p]) : Prop := ∃ m : ℕ, (fun f => lg s f - β • f)^[m] l = 0
def LongLogWordsVanish : Prop := ∀ O, IsOpenCharacteristicSubgroup O → ∃ r, ∀ w : List S, w.length = r → ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom O l → w.foldr (lg ·.1) l = 0
def W1 : Prop := ∀ O, IsOpenCharacteristicSubgroup O → ∀ k ∈ S, ∃ c : List S →₀ ℂ_[p], (∀ w ∈ c.support, 2 ≤ w.length) ∧ ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom O l → br (lg k) (lg s) l = e • lg k l + c.sum fun w a => a • w.foldr (lg ·.1) l
def OnlyWeightsMoveOn (A : Set ℤ) (O : Subgroup Y.Q) : Prop := ∀ k ∈ S, ∀ β l, IsZeroExtendedHom O l → HasGeneralizedWeight s β l → lg k l ≠ 0 → ∃ a ∈ A, β = a * e
def OnlyWeightsMoveOnAllLayers (A : Set ℤ) : Prop := ∀ O, IsOpenCharacteristicSubgroup O → OnlyWeightsMoveOn S s e A O
def Pos (φ : ℂ_[p] →+ ℂ_[p]) (U : Subgroup Y.Q) (D : Subgroup (MulAut Y.Q)) : Prop := ∀ c, ∃ L : List ℂ_[p], (∀ κ ∈ L, ∃ m : ℕ, φ κ = m) ∧ ∀ k ∈ D, ∃ b : U →₀ ℂ_[p], ∀ f : Y.Q → ℂ_[p], Continuous f →
  (∀ y ∉ U, f y = 0) → (∀ l : List Y.Q, l.length = c → (∀ y ∈ l, y ∈ U) → SurfaceGroupOuterActions.IteratedDifference₂ l f = 0) → L.foldr (fun κ A => br A (lg s) - κ • A) (lg k) f = b.sum fun q a => a • lg (MulAut.conj q.1) f
def IsNormalizedPowerSubgroup (U : Subgroup Y.Q) (D : Subgroup (MulAut Y.Q)) : Prop := IsCompactOverInner (D ⊔ In Y) ∧ s ∈ Subgroup.normalizer (D : Set _) ∧ (∀ k ∈ S, ∃ n ≠ 0, k ^ (n : ℕ) ∈ D) ∧ (∀ k ∈ D, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p U k ∧ ∃ N, IsUnipotentLogarithm U k N) ∧
  ∀ k ∈ D, ∀ N : OpenSubgroup Y.Q, ∃ k' ∈ Subgroup.closure (S ∩ D), ∀ y, (k y)⁻¹ * k' y ∈ N
end
def ForallActionInertiaFamilies (T : ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (Z : Ac Y), Set (Subgroup Z.E) → Fam p Z.E → Prop) : Prop := ForallSurfaceGroups fun p _ Y => ∀ (Z : Ac Y) 𝓦 Θ, (∀ e, Z.H2 e) → IsInertiaFamily 𝓦 Θ → T p Y Z 𝓦 Θ
def ExistsInertiaFamily : Prop := SurfaceActionLimitTower.M.ForAllHigherBases fun _ _ _ Z W => W.d = 1 → ∃ (𝓦 : Set (Subgroup Z.E)) (Θ : _), IsInertiaFamily 𝓦 Θ
def InertiaGeneralElement : Prop := ForallActionInertiaFamilies fun p _ _ Z 𝓦 Θ => ∀ I ∈ 𝓦, ∀ (n : ℕ → ℕ) (ρ : ∀ i, Z.E →* Matrix (Fin (n i)) (Fin (n i)) ℚ_[p]) (P : OpenSubgroup Z.E),
  (∀ i, IsVirtuallyOuterModule (ρ i) ∧ HoldsNearIdentityInKernel 𝓦 (ρ i · = 1) ∧ ∀ e ∈ ⁅P.toSubgroup, P.toSubgroup⁆, IsNilpotent (ρ i e - 1)) → ∃ s ∈ I, ∃ φ : ℂ_[p] →+ ℂ_[p],
  φ (lm p (zC p (ch s))) = 1 ∧ ∀ i, (lm p (bc (ρ i s))).charpoly.roots.map φ = (Θ _ (ρ i)).charpoly.roots
def OuterModuleInertiaStatement : Prop := ForallActionInertiaFamilies fun p _ _ Z 𝓦 Θ => ∀ n (ρ : Z.E →* Matrix (Fin n) (Fin n) ℚ_[p]), IsVirtuallyOuterModule ρ → HoldsNearIdentityInKernel 𝓦 (ρ · = 1) → Θ _ ρ = 1 → ∀ I ∈ 𝓦, ∀ s ∈ I, lm p (bc (ρ s)) = lm p (zC p (ch s)) • 1
def LogsModBracketsAndInner : Prop := ForallActionInertiaFamilies fun p _ _ Z 𝓦 Θ => ∀ n (ρ : Z.E →* Matrix (Fin n) (Fin n) ℚ_[p]) (P : OpenNormalSubgroup Z.E), Continuous ρ → Z.κ.ker ≤ ρ.ker → (∀ e ∈ GeometricInertiaClosure 𝓦 P, IsNilpotent (ρ e - 1)) →
  ∃ (m : ℕ) (μ : Z.E →* Matrix (Fin m) (Fin m) ℚ_[p]) (π : ul ρ (GeometricInertiaClosure 𝓦 P) →ₗ[ℂ_[p]] Fin m → ℂ_[p]), IsVirtuallyOuterModule μ ∧ GeometricInertiaClosure 𝓦 P ≤ μ.ker ∧ Function.Surjective π ∧ Θ _ μ ^ 2 * (Θ _ μ - 1) = 0 ∧
    (∀ e A B, B.1 * bc (ρ e) = bc (ρ e) * A.1 → π B = bc (μ e) *ᵥ π A) ∧ (∀ A B : ul ρ (GeometricInertiaClosure 𝓦 P), ⁅A.1, B.1⁆ ∈ ul ρ (GeometricInertiaClosure 𝓦 P)) ∧
    ∀ A, π A = 0 ↔ A.1 ∈ ul ρ Z.j.range ⊔ .span _ {C | ∃ A B : ul ρ (GeometricInertiaClosure 𝓦 P), C = ⁅A.1, B.1⁆}
def InertiaLongWordsVanish : Prop := ForallActionInertiaFamilies fun _ _ _ Z 𝓦 _ => IsVirtuallySolubleOnLayers Z.κ.range → LongLogWordsVanish (GeometricInertiaUnion 𝓦) ∧ ∀ U, IsOpenCharacteristicSubgroup U → ∃ P : OpenNormalSubgroup Z.E, (∀ e ∈ ⁅P.toSubgroup, P.toSubgroup⁆, ∃ N, IsUnipotentLogarithm U (Z.κ e) N) ∧ ∀ s, IsNormalizedPowerSubgroup (GeometricInertiaUnion 𝓦) (Z.κ s) U ((GeometricInertiaClosure 𝓦 P).map Z.κ)
def InertiaFlagsKept : Prop := ForallActionInertiaFamilies fun _ _ _ Z 𝓦 _ => LongLogWordsVanish (GeometricInertiaUnion 𝓦) → ∀ I ∈ 𝓦, ∀ s ∈ I, PowerKeptOnFlags (Z.pr.ker.map Z.κ) (Z.κ s)
def ForallSolubleInertiaFamilies (T : ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (Z : Ac Y), Set (Subgroup Z.E) → Prop) : Prop := ForallActionInertiaFamilies fun p _ Y Z 𝓦 _ => IsVirtuallySolubleOnLayers Z.κ.range → IsInfiniteNodeFree (Z.pr.ker.map Z.κ) → T p Y Z 𝓦
def InertiaLogWeight : Prop := ForallSolubleInertiaFamilies fun p _ _ Z 𝓦 => ∀ I ∈ 𝓦, ∀ s ∈ I, W1 (GeometricInertiaUnion 𝓦) (Z.κ s) (lm p (zC p (ch s)))
def InertiaWeightsZeroOneTwo : Prop := ForallSolubleInertiaFamilies fun p _ _ Z 𝓦 => ∀ I ∈ 𝓦, ∀ s ∈ I, ¬ IsOfFinOrder (ch s) → OnlyWeightsMoveOnAllLayers (GeometricInertiaUnion 𝓦) (Z.κ s) (lm p (zC p (ch s))) {0, 1, 2}
def InertiaNormalizedSubgroup : Prop := ForallSolubleInertiaFamilies fun p _ _ Z 𝓦 => ∀ I ∈ 𝓦, ∀ U, IsOpenCharacteristicSubgroup U → ∃ s ∈ I, ∃ φ : ℂ_[p] →+ ℂ_[p], φ (lm p (zC p (ch s))) = 1 ∧ ∃ D, IsNormalizedPowerSubgroup (GeometricInertiaUnion 𝓦) (Z.κ s) U D ∧ Pos (Z.κ s) φ U D
def T4 : Prop := ForallSurfaceGroups fun p _ Y => ∀ (G : Subgroup (MulAut Y.Q)) (S : Set (MulAut Y.Q)), ∀ s ∈ G, ∀ q e (φ : ℂ_[p] →+ ℂ_[p]), IsCompactOverInner G → S ⊆ G → (∀ k ∈ G, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k) → (∀ k ∈ S, HasMultiplier₂ k 1) → HasMultiplier₂ s q → e = lm p (zC p q) → φ e = 1 → LongLogWordsVanish S → W1 S s e → OnlyWeightsMoveOnAllLayers S s e {0, 1, 2} →
  ∀ U, IsOpenCharacteristicSubgroup U → ∀ D ≤ G, IsNormalizedPowerSubgroup S s U D → Pos s φ U D → OnlyWeightsMoveOn S s e {1} U
def InertiaWeightOne : Prop := ForallSolubleInertiaFamilies fun p _ _ Z 𝓦 => ∀ I ∈ 𝓦, ∀ s ∈ I, ¬ IsOfFinOrder (ch s) → OnlyWeightsMoveOnAllLayers (GeometricInertiaUnion 𝓦) (Z.κ s) (lm p (zC p (ch s))) {1}
def InnerOverFieldAtAllDepths : Prop := ForallSurfaceGroups fun p _ Y => ∀ k : MulAut Y.Q, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k → (∀ c, ∃ b : Y.Q →₀ ℂ_[p], ∀ f : Y.Q → ℂ_[p], Continuous f → (∀ l : List Y.Q, l.length = c → SurfaceGroupOuterActions.IteratedDifference₂ l f = 0) → lg k f = b.sum fun q a => a • lg (MulAut.conj q) f) → k ∈ In Y
def C6 : Prop := ForallSolubleInertiaFamilies fun _ _ Y _ 𝓦 => ∃ k ∈ GeometricInertiaUnion 𝓦, ∀ n ≠ 0, k ^ (n : ℕ) ∉ In Y
def GeometricInertiaCommonNode : Prop := ForallSolubleInertiaFamilies fun p _ _ _ 𝓦 => ∃ x, ∀ k ∈ GeometricInertiaUnion 𝓦, HoldsForPowersOnAllLayers p (.zpowers k) x
def NearIdentityNodeStatement : Prop := ForallSurfaceGroups fun p _ Y => ∀ x : Y.Q, ∃ N : OpenSubgroup Y.Q, ∀ k : MulAut Y.Q, Continuous k → (∀ q, (k q)⁻¹ * q ∈ N) → HoldsForPowersOnAllLayers p (.zpowers k) x → ∃ q, k x ∈ (Subgroup.zpowers (q * x * q⁻¹)).topologicalClosure
def LogarithmImplications : Prop := VirtuallySolubleAction.LogarithmsOnPolynomialFunctions → InnerOverFieldAtAllDepths ∧ InertiaLongWordsVanish ∧ InertiaFlagsKept ∧ (InertiaGeneralElement → LogsModBracketsAndInner → InertiaLongWordsVanish → InertiaNormalizedSubgroup ∧ (OuterModuleInertiaStatement → InertiaFlagsKept → UnipotentSubgroupWeights → InertiaLogWeight)) ∧ (InertiaLongWordsVanish → InertiaFlagsKept → UnipotentSubgroupWeights → InertiaLogWeight → InertiaWeightsZeroOneTwo) ∧ (InertiaLongWordsVanish → InertiaLogWeight → InertiaWeightsZeroOneTwo → InertiaNormalizedSubgroup → T4 → InertiaWeightOne) ∧ (InnerOverFieldAtAllDepths → OuterCentraliserStatement → C6) ∧ (ExistsInertiaFamily → NormalSubgroupNodeGivesNode → NearIdentityNodeStatement → C6 → GeometricInertiaCommonNode → LC)
end ProPGrothendieck.SO.F
