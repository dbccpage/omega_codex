import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.SolubleCaseStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.DeepGroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.FilledCusp

noncomputable section
namespace ProPGrothendieck.SO.U
open ProPGrothendieck.VirtuallySolubleAction (HoldsForPowersOnAllLayers FiniteOrderCharacters₂)
open ProPGrothendieck.IR (IsActionOnCohomology IsUniversalSurfaceCharacter IsIntersectionNumberWith SurfacePowerSeriesRing)
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
section
variable (p : ℕ) [Fact p.Prime] {V : Type} [Group V] [TopologicalSpace V] (K : Subgroup V)
def IsFreeProPQuotient : Prop := ∃ (n : ℕ) (x : Fin n → V), ∀ (P : Type) [Group P] [Finite P], IsPGroup p P → ∀ α, ∃! t : V →* P, IsLocallyConstant t ∧ K ≤ t.ker ∧ t ∘ x = α
def IsFreeProductWithFree {m : ℕ} (N : Fin m → Subgroup V) : Prop := ∃ (n : ℕ) (x : Fin n → V), ∀ (P : Type) [Group P] [Finite P], IsPGroup p P → ∀ (τ : ∀ j, N j →* P) α, (∀ j, IsLocallyConstant (τ j)) →
  ∃! t : V →* P, IsLocallyConstant t ∧ (∀ j, t.comp (N j).subtype = τ j) ∧ t ∘ x = α
variable {p}
def IsUniversalNormHom {A : Type} [CommGroup A] [TopologicalSpace A] (f : V →* A) : Prop := ∀ (N : Subgroup V) [N.FiniteIndex], IsOpen (N : Set V) → K ≤ N → ∃ m : N →* A, Continuous m ∧ K.subgroupOf N ≤ m.ker ∧ f = m.transfer
def IsMeasureValuedCocycle (D : Module.End (ZMod p) (LocallyConstant V (ZMod p))) : Prop := ∀ f f' g h, (∀ y, f' y = f (g * y)) → D f (g * h) = D f g + D f' h
variable (p V) in
def IteratedIntegralKernel : Subgroup V := .closure {g | ∀ D (l : List _), IsMeasureValuedCocycle (p := p) D → (∀ E ∈ l, IsMeasureValuedCocycle E) → D (l.prod 1) g = 0}
end
def AV (T : ∀ (p : ℕ) [Fact p.Prime] (V : Type) [Group V] [TopologicalSpace V], Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (V : Type) [Group V] [TopologicalSpace V] [MeasureValuedCocycles.Pf V] (s : Finset V),
  AbsoluteGrothendieck.SecondMomentDistributions.ProP p V → Dense (Subgroup.closure (s : Set V) : Set V) → T p V
def Q1 : Prop := AV fun p _ V _ _ => IsClosed (IteratedIntegralKernel p V : Set V) ∧ (IteratedIntegralKernel p V).Normal ∧ IsFreeProPQuotient p (IteratedIntegralKernel p V) ∧ (∀ f : V →* Multiplicative (ZMod p), Continuous f → (IteratedIntegralKernel p V ≤ f.ker ↔ IsUniversalNormHom ⊥ f)) ∧
  (∀ W : Subgroup V, IsOpen (W : Set V) → IteratedIntegralKernel p W ≤ (IteratedIntegralKernel p V).subgroupOf W) ∧ ∀ (V' : Type) [Group V'] [TopologicalSpace V'] (e : V ≃ₜ* V'), ∀ y ∈ IteratedIntegralKernel p V, e y ∈ IteratedIntegralKernel p V'
def Q2 : Prop := AV fun p _ V _ _ => ∃ W₀ : OpenSubgroup V, ∀ W ≤ W₀.toSubgroup, IsOpen (W : Set V) → W.Normal → ∀ t : V →* Multiplicative ℤ_[p], IsUniversalNormHom ⊥ t → ∀ y ∈ IteratedIntegralKernel p W, t y = 1
def Q3 : Prop := AV fun p _ V _ _ => ∀ t : V →* Multiplicative ℤ_[p], Continuous t → IteratedIntegralKernel p V ≤ t.ker → IsUniversalNormHom ⊥ t
def FreeQuotientSplitting : Prop := AV fun p _ B _ _ => ∀ (F : Subgroup B) (S : Type) [TopologicalSpace S] [CompactSpace S] [T2Space S] [TotallyDisconnectedSpace S] [MulAction B S] [ContinuousSMul B S], IsOpen (F : Set B) → F.Normal → IsFreeProPQuotient p (⊥ : Subgroup F) →
  (∀ A : Subgroup B, Finite A → A ≠ ⊥ → ∃! s : S, A ≤ MulAction.stabilizer B s) → (∀ s : S, ∃ c ∈ Subgroup.center (MulAction.stabilizer B s), orderOf c = p) →
  ∃ (m : ℕ) (s : Fin m → S), (∀ z, ∃! j, z ∈ MulAction.orbit B (s j)) ∧ IsFreeProductWithFree p fun j => MulAction.stabilizer B (s j)
def S1 : Prop := AV fun p _ B _ _ => ∀ (F : Subgroup B) b, IsOpen (F : Set B) → F.index = p → b ∉ F → IsFreeProPQuotient p (⊥ : Subgroup F) → ∃ (m : ℕ) (c : Fin m → B) (N : Fin m → Subgroup B), (∀ j, b⁻¹ * c j ∈ F ∧ c j ^ p = 1 ∧ N j = .centralizer {c j} ∧
  IsFreeProPQuotient p (⊥ : Subgroup ↥(N j ⊓ F))) ∧ (∀ y, b⁻¹ * y ∈ F → y ^ p = 1 → ∃! j, IsConj (c j) y) ∧ IsFreeProductWithFree p N ∧ (∀ K : Subgroup B, K = closure (Subgroup.normalClosure (Set.range c) : Set B) → IsFreeProPQuotient p K) ∧
  Module.finrank ℚ_[p] (IR.ContinuousTwistedCocycles (1 : F →* ℚ_[p])) + (p - 1) * (1 + ∑ j, Module.finrank ℚ_[p] (IR.ContinuousTwistedCocycles (1 : N j →* ℚ_[p]))) = p * Module.finrank ℚ_[p] (IR.ContinuousTwistedCocycles (1 : B →* ℚ_[p])) + (p - 1) * m
section
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} (X : Subgroup Y.Q → Subgroup Y.Q) (U : Subgroup Y.Q) (k : MulAut Y.Q)
def IsSaturatedLatticePreimage (B : Subgroup Y.Q) : Prop := ∀ y, y ∈ B ↔ y ∈ U ∧ ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l → (∀ b ∈ B, l b = 0) → l y = 0
def Kb (B : Subgroup Y.Q) : Prop := Continuous k ∧ ∀ y, (k y ∈ U ↔ y ∈ U) ∧ (y ∈ U → k y * y⁻¹ ∈ B)
def HasRootsOnCharacters (B : Subgroup Y.Q) {r : ℕ} (t : Fin r → U) : Prop := ∀ (k' : U → U) (ψ : U →* ℂ_[p]) A (a : ℂ_[p]), (∀ y, (k' y : Y.Q) = k y) → Continuous ψ → ψ ≠ 1 → B.subgroupOf U ≤ ψ.ker → IsActionOnCohomology ψ k' A →
  LinearMap.det (a • 1 - A) = ∏ i, (a - ψ (t i))
def PrimePowerUnipotentOnLayers : Prop := ∀ O, IsOpenCharacteristicSubgroup O → ∃ (j : ℕ) (N : _), IsUnipotentLogarithm O (k ^ p ^ j) N
def PreservesSubgroupFamily : Prop := ∀ U : Subgroup Y.Q, IsOpen (U : Set Y.Q) → ∀ y ∈ X U, k y ∈ X (U.map k.toMonoidHom)
def IsSubgroupTower : Prop := (∀ U : Subgroup Y.Q, IsOpen (U : Set Y.Q) → IsSaturatedLatticePreimage U (X U) ∧ ∀ U' ≤ U, IsOpen (U' : Set Y.Q) → X U' ≤ X U) ∧ ∀ k ∈ In Y, PreservesSubgroupFamily X k
def PowerHasSingleRoot : Prop := ∀ U : Subgroup Y.Q, IsOpen (U : Set Y.Q) → ∃ n ≠ 0, ∃ (r : ℕ) (t : U), Kb U (k ^ (n : ℕ)) (X U) ∧ HasRootsOnCharacters U (k ^ n) (X U) fun _ : Fin r => t
def FrattiniTowerStep : ℕ → Subgroup Y.Q := fun i => (fun V => .closure {y ∈ V | ∀ f : Y.Q → ZMod p, IsZeroExtendedHom V f → (∀ b ∈ X V, f b = 0) → f y = 0})^[i] U
abbrev FrattiniTowerIntersection : Subgroup Y.Q := ⨅ i, FrattiniTowerStep X U i
def IsPairingDual (y : Y.Q) (l : U →* Multiplicative ℤ_[p]) : Prop := ∃ (h : ℕ) (x : _ → U) (χ : _ →* SurfacePowerSeriesRing p h) (l' : Y.Q → ℂ_[p]) (c : ℤ_[p]ˣ), IsUniversalSurfaceCharacter x χ ∧ IsIntersectionNumberWith p x y l' ∧ ∀ z : U, l' z = zC p (c * (l z).toAdd)
def IsIsotropicSubgroup (B : Subgroup Y.Q) : Prop := ∀ y ∈ B, ∀ l, IsPairingDual U y l → B.subgroupOf U ≤ l.ker
def LogarithmCommonKernel (D : Set (MulAut Y.Q)) (U : Subgroup Y.Q) : Subgroup Y.Q := .closure {y ∈ U | ∀ k ∈ D, ∃ n ≠ 0, U.map (k ^ (n : ℕ)).toMonoidHom = U ∧ ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l → l ((k ^ n) y) = l y}
def IsUnipotentTowerData (D : Set (MulAut Y.Q)) : Prop := IsSubgroupTower X ∧ (∀ k ∈ D, IsVirtuallyUnipotentOnLayers (.zpowers k) ∧ HasMultiplier₂ k 1 ∧ PreservesSubgroupFamily X k ∧ PowerHasSingleRoot X k) ∧ ∃ k ∈ D, ∀ n ≠ 0, k ^ (n : ℕ) ∉ In Y
def MovedDualToUniversalNorms (D : Set (MulAut Y.Q)) : Prop := ∀ k ∈ D, ∃ n ≠ 0, ∀ y ∈ U, ∀ l, IsPairingDual U ((k ^ (n : ℕ)) y * y⁻¹) l → IsUniversalNormHom ((FrattiniTowerIntersection X U).subgroupOf U) l
end
def UnipotentRoots : Prop := ForallSurfaceGroups fun _ _ Y => ∀ (U B : Subgroup Y.Q) k N, IsOpen (U : Set Y.Q) → IsSaturatedLatticePreimage U B → Kb U k B → IsUnipotentLogarithm U k N → PrimePowerUnipotentOnLayers k → ∃ (r : ℕ) (t : Fin r → U), HasRootsOnCharacters U k B t
def VirtuallyUnipotentPower : Prop := ForallSurfaceGroups fun _ _ Y => ∀ k : MulAut Y.Q, Continuous k → IsVirtuallyUnipotentOnLayers (.zpowers k) → ∃ n ≠ 0, ∀ u ∈ .zpowers (k ^ (n : ℕ)) ⊔ In Y, PrimePowerUnipotentOnLayers u
def T0 : Prop := ForallSurfaceGroups fun _ _ Y => ∀ X (O : Subgroup Y.Q), IsSubgroupTower X → IsOpen (O : Set Y.Q) → (∀ i, IsOpen (FrattiniTowerStep X O i : Set Y.Q) ∧ X (FrattiniTowerStep X O i) ≤ FrattiniTowerStep X O (i + 1) ∧ FrattiniTowerStep X O (i + 1) ≤ FrattiniTowerStep X O i ∧
  ∀ k : MulAut Y.Q, Continuous k → PreservesSubgroupFamily X k → O.map k.toMonoidHom = O → (FrattiniTowerStep X O i).map k.toMonoidHom = FrattiniTowerStep X O i) ∧ (∀ U : Subgroup Y.Q, IsOpen (U : Set Y.Q) → FrattiniTowerIntersection X O ≤ U → FrattiniTowerIntersection X O ≤ X U) ∧ ∀ y ∈ O, ∀ n ≠ 0, y ^ (n : ℕ) ∈ FrattiniTowerIntersection X O → y ∈ FrattiniTowerIntersection X O
def T1 : Prop := ForallSurfaceGroups fun _ _ Y => ∀ X (O : Subgroup Y.Q) (k : MulAut Y.Q), IsSubgroupTower X → IsOpen (O : Set Y.Q) → Continuous k → IsVirtuallyUnipotentOnLayers (.zpowers k) → PreservesSubgroupFamily X k → PowerHasSingleRoot X k → ∃ n ≠ 0, ∃ q ∈ O, ∀ u, u = k ^ (n : ℕ) * MulAut.conj q → Kb O u (FrattiniTowerIntersection X O) ∧ ∀ i, ∃ N, IsUnipotentLogarithm (FrattiniTowerStep X O i) u N
def ClassDiesInFreeQuotient : Prop := ForallSurfaceGroups fun p _ Y => ∀ (W V K : Subgroup Y.Q) (l : Fin 2 → Y.Q → ℂ_[p]), W.Normal → V.Normal → K.Normal → IsOpen (V : Set Y.Q) → IsClosed (K : Set Y.Q) → K ≤ V → V ≤ W → IsFreeProPQuotient p (K.subgroupOf V) →
  (∀ (P : Type) [Group P] [Finite P] (t : Y.Q →* P), (∀ a : P, a ^ p = 1) → commutator P ≤ .center P → IsLocallyConstant t → W ≤ t.ker) → LinearIndependent ℂ_[p] l → (∀ i, IsZeroExtendedHom W (l i) ∧ ∀ b ∈ K, l i b = 0) →
  ∃ x ∉ W, ∃ V' ≤ V, ∃ e ≠ 0, IsOpen (V' : Set Y.Q) ∧ K ≤ V' ∧ x ^ (e : ℕ) ∈ V' ∧ ∀ m : Y.Q → ℂ_[p], IsZeroExtendedHom V' m → (∀ b ∈ K, m b = 0) → m (x ^ e) = 0
def R1 : Prop := ForallSurfaceGroups fun p _ Y => ∀ k : MulAut Y.Q, HasMultiplier₂ k 1 → IsVirtuallyUnipotentOnLayers (.zpowers k) → (∀ O, IsOpenCharacteristicSubgroup O → ∀ (n : ℕ) N, IsUnipotentLogarithm O (k ^ n) N → ∀ l : Fin 2 → Y.Q → ℂ_[p], (∀ i, IsZeroExtendedHom O (l i)) → ¬ LinearIndependent ℂ_[p] (N ∘ l)) →
  ∀ O, IsOpenCharacteristicSubgroup O → ∃ n ≠ 0, EqOnHomology O (pb (k ^ (n : ℕ))) 1
def DualsAreNorms : Prop := ForallSurfaceGroups fun _ _ Y => ∀ (U U' : Subgroup Y.Q) [(U'.subgroupOf U).FiniteIndex] (h : U' ≤ U), IsOpen (U' : Set Y.Q) → ∀ y ∈ U', (∃ l, IsPairingDual U y l) ∧ ∀ l, IsPairingDual U y l → Continuous l ∧
  ∃ l', IsPairingDual U' y l' ∧ l = (l'.comp (Subgroup.subgroupOfEquivOfLe h).toMonoidHom).transfer
def ForallUnipotentTowerData (T : ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p), (Subgroup Y.Q → Subgroup Y.Q) → Set (MulAut Y.Q) → Prop) : Prop := ForallSurfaceGroups fun p _ Y => ∀ X D, IsUnipotentTowerData X D → T p Y X D
def W2 {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} (D : Set (MulAut Y.Q)) (W : Subgroup Y.Q) : Prop := IsOpenCharacteristicSubgroup W ∧ ∃ k ∈ D, ∃ k' ∈ D, ∃ (n : ℕ) (N N' : _), IsUnipotentLogarithm W (k ^ n) N ∧ IsUnipotentLogarithm W (k' ^ n) N' ∧ ∀ a b : ℂ_[p], EqOnHomology W (a • N + b • N') 0 → a = 0 ∧ b = 0
def U2 : Prop := ForallUnipotentTowerData fun _ _ _ X D => X = LogarithmCommonKernel D → ∀ W, W2 D W → ∀ O ≤ W, IsOpenCharacteristicSubgroup O → MovedDualToUniversalNorms X O D
def UnipotentTowerCommonNode : Prop := ForallUnipotentTowerData fun p _ Y X D => ∀ W, IsOpenCharacteristicSubgroup W → (∀ O ≤ W, IsOpenCharacteristicSubgroup O → MovedDualToUniversalNorms X O D) → ∃ x, ∀ k ∈ D, HoldsForPowersOnAllLayers p (.zpowers k ⊔ In Y) x
def IsotropicTowerHasNode : Prop := ForallUnipotentTowerData fun p _ Y X D => (∀ U : Subgroup Y.Q, IsOpen (U : Set Y.Q) → IsIsotropicSubgroup U (X U)) → ∃ x, ∀ k ∈ D, HoldsForPowersOnAllLayers p (.zpowers k ⊔ In Y) x
def UF' : Prop := ForallUnipotentTowerData fun p _ Y X D => X = LogarithmCommonKernel D → (∃ W, W2 D W) → ∃ x, ∀ k ∈ D, HoldsForPowersOnAllLayers p (.zpowers k ⊔ In Y) x
def OfU : Prop := (Q1 → Q2) ∧ (FreeQuotientSplitting → S1 ∧ (S1 → ClassDiesInFreeQuotient ∧ (Q1 → Q3))) ∧ (VirtuallySolubleAction.SectionsFoxVectorsFibres → VirtuallySolubleAction.BoundedFunctionRingProperties → UnipotentRoots) ∧ (UnipotentRoots → VirtuallyUnipotentPower → T0 → T1) ∧ (DualsAreNorms → R1 ∧ (T0 → (T1 → U2 ∧ (UnipotentTowerCommonNode → IsotropicTowerHasNode)) ∧ (LF → R1 → Q1 → Q2 → ClassDiesInFreeQuotient → UnipotentTowerCommonNode))) ∧ (U2 → UnipotentTowerCommonNode → UF')
end ProPGrothendieck.SO.U
