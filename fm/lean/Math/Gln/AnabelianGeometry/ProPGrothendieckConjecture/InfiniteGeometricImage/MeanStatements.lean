import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeQuotientStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FrattiniTrivialStatements

noncomputable section
namespace ProPGrothendieck.SO.V
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.SO.U (IsFreeProPQuotient IsUniversalNormHom)
section
variable (p : ℕ) [Fact p.Prime] {V : Type} [Group V] [TopologicalSpace V] (K : Subgroup V)
variable {M : Type} [AddCommGroup M] (ρ : Representation ℤ V M)
def IsSmoothPrimaryTorsion : Prop := ∀ m, IsOpen {g | ρ g m = m} ∧ ∃ n, p ^ n • m = 0
def Z1 (d : V → M) : Prop := IsLocallyConstant (fun g : K => d g) ∧ ∀ g ∈ K, ∀ h ∈ K, d (g * h) = d g + ρ g (d h)
def Z2 (c : V → V → M) : Prop := IsLocallyConstant c.uncurry ∧ ∀ g h k, ρ g (c h k) + c g (h * k) = c (g * h) k + c g h
def IsCoboundaryOn (c : V → V → M) (u : V → M) : Prop := IsLocallyConstant (fun g : K => u g) ∧ ∀ g ∈ K, ∀ h ∈ K, c g h = u g + ρ g (u h) - u (g * h)
def DetectsDegreeTwoClasses : Prop := IsOpen (K : Set V) ∧ ∀ (M : Type) [AddCommGroup M] [Finite M] (ρ : Representation ℤ V M) c u, IsSmoothPrimaryTorsion p ρ → (∀ m : M, p • m = 0) → Z2 ρ c → IsCoboundaryOn K ρ c u → ∃ u, IsCoboundaryOn ⊤ ρ c u
variable (V) in
def DetectingSubgroupsIntersection : Subgroup V := sInf {U | U.Normal ∧ DetectsDegreeTwoClasses p U}
end
abbrev AV := U.AV
def Q1 : Prop := AV fun p _ V _ _ => IsClosed (DetectingSubgroupsIntersection p V : Set V) ∧ (DetectingSubgroupsIntersection p V).Normal ∧ IsFreeProPQuotient p (DetectingSubgroupsIntersection p V) ∧ (∀ f : V →* Multiplicative (ZMod p), Continuous f → (DetectingSubgroupsIntersection p V ≤ f.ker ↔ IsUniversalNormHom ⊥ f)) ∧
  (∀ W : Subgroup V, IsOpen (W : Set V) → DetectingSubgroupsIntersection p W ≤ (DetectingSubgroupsIntersection p V).subgroupOf W) ∧ ∀ (V' : Type) [Group V'] [TopologicalSpace V'] (e : V ≃ₜ* V'), ∀ y ∈ DetectingSubgroupsIntersection p V, e y ∈ DetectingSubgroupsIntersection p V'
def Q2 : Prop := AV fun p _ V _ _ => ∃ W₀ : OpenSubgroup V, ∀ W ≤ W₀.toSubgroup, IsOpen (W : Set V) → W.Normal → ∀ t : V →* Multiplicative ℤ_[p], IsUniversalNormHom ⊥ t → ∀ y ∈ DetectingSubgroupsIntersection p W, t y = 1
def Q3 : Prop := AV fun p _ V _ _ => ∀ t : V →* Multiplicative ℤ_[p], Continuous t → DetectingSubgroupsIntersection p V ≤ t.ker → IsUniversalNormHom ⊥ t
open MulAction Subgroup
section
variable (p : ℕ) [Fact p.Prime] {B : Type} [Group B] [TopologicalSpace B] {M : Type} [AddCommGroup M] (ρ : Representation ℤ B M) {S : Type} [MulAction B S] (W U : Subgroup B)
def NoFiniteSubgroupCohomology (N : Set M) : Prop := ∀ (A : Subgroup B) d, Finite A → Z1 A ρ d → (∀ a ∈ A, d a ∈ N) → ∃ m ∈ N, ∀ a ∈ A, d a = ρ a m - m
def d0 (w : S → M) (g : B) (s : S) : M := ρ g (w (g⁻¹ • s)) - w s
def d1 (z : B → S → M) (g h : B) (s : S) : M := z g s + ρ g (z h (g⁻¹ • s)) - z (g * h) s
def IsRightInvariant₂ {A : Type} (u : B → A) : Prop := ∀ g, ∀ w ∈ W, u (g * w) = u g
def HomomorphismSpan : Submodule ℂ_[p] (B → ℂ_[p]) := .span _ {l | IsZeroExtendedHom U l}
def tk (g : B) : ℂ_[p] := LinearMap.trace _ _ (Classical.epsilon fun A : Module.End ℂ_[p] (HomomorphismSpan p U) => ∀ l, (A l).1 = fun y => l.1 (g⁻¹ * y * g))
def NoLefschetzNumberOff : Prop := ∀ O ≤ U, IsOpen (O : Set B) → O.Normal → ∀ g ∉ W, tk p O g = 1
def ClassDyingOnMaximalSubgroups : Prop := ∃ c : B → B → ZMod p, Z2 1 c ∧ IsRightInvariant₂ W c ∧ (∀ g, IsRightInvariant₂ W (c g)) ∧ (∀ u, ¬ IsCoboundaryOn ⊤ 1 c u) ∧ ∀ U : Subgroup B, IsOpen (U : Set B) → U.index = p → W ≤ U ∧ ∃ u, IsRightInvariant₂ W u ∧ IsCoboundaryOn U 1 c u
def IsProcyclic : Prop := ∃ z : B, (U : Set B) = _root_.closure (zpowers z : Set B)
end
def A1 : Prop := AV fun p _ G _ _ => ∀ χ : G →* Multiplicative (ZMod p), IsUniversalNormHom ⊥ χ → Continuous χ → DetectsDegreeTwoClasses p χ.ker
def A2 : Prop := AV fun p _ G _ _ => ∀ U O : Subgroup G, U.Normal → DetectsDegreeTwoClasses p U → IsOpen (O : Set G) → DetectsDegreeTwoClasses p (U.subgroupOf O)
def A3 : Prop := AV fun p _ G _ _ => ∀ U : Subgroup G, U.Normal → DetectsDegreeTwoClasses p U → (∀ χ : G →* Multiplicative (ZMod p), χ.ker = U → IsUniversalNormHom ⊥ χ) ∧ ∀ c : G → G → ZMod p, Z2 1 c → IsRightInvariant₂ U c → (∀ g, IsRightInvariant₂ U (c g)) →
  ∃ (u : G → ZMod p) (χ : U →* Multiplicative (ZMod p)), IsCoboundaryOn ⊤ 1 c u ∧ IsUniversalNormHom ⊥ χ ∧ ∀ y : U, u y = u 1 + (χ y).toAdd
def FreeOfNoDegreeTwoClass : Prop := AV fun p _ G _ _ => ∀ K : Subgroup G, K.Normal → (∀ c : G → G → ZMod p, Z2 1 c → IsRightInvariant₂ K c → (∀ g, IsRightInvariant₂ K (c g)) → ∃ u, IsRightInvariant₂ K u ∧ IsCoboundaryOn ⊤ 1 c u) → IsFreeProPQuotient p K
def FZ : Prop := AV fun p _ G _ _ => IsFreeProPQuotient p (⊥ : Subgroup G) → ∃ (n : ℕ) (x : Fin n → G), Dense (Subgroup.closure (Set.range x) : Set G) ∧ Module.finrank ℂ_[p] (HomomorphismSpan p (⊤ : Subgroup G)) = n ∧ (∀ O : Subgroup G, IsOpen (O : Set G) → IsFreeProPQuotient p (⊥ : Subgroup O)) ∧
  (∀ a : Fin n → Multiplicative ℤ_[p], ∃ t : G →* Multiplicative ℤ_[p], Continuous t ∧ t ∘ x = a) ∧ ∀ (M : Type) [AddCommGroup M] (ρ : Representation ℤ G M), IsSmoothPrimaryTorsion p ρ → (∀ a, ∃ d, Z1 ⊤ ρ d ∧ d ∘ x = a) ∧ ∀ c, Z2 ρ c → ∃ u, IsCoboundaryOn ⊤ ρ c u
def FreeProPCentralizers : Prop := AV fun p _ G _ _ => IsFreeProPQuotient p (⊥ : Subgroup G) → ∀ z ≠ (1 : G), z ^ p ≠ 1 ∧ IsProcyclic (centralizer {z}) ∧ centralizer {z ^ p} = centralizer {z} ∧ ((centralizer {z}).Normal → Module.finrank ℂ_[p] (HomomorphismSpan p (⊤ : Subgroup G)) ≤ 1)
def K0 : Prop := AV fun p _ G _ _ => ∀ U ≥ DetectingSubgroupsIntersection p G, IsOpen (U : Set G) → DetectingSubgroupsIntersection p U = (DetectingSubgroupsIntersection p G).subgroupOf U
def ForallCompactActionModules (T : ∀ (p : ℕ) [Fact p.Prime] (B : Type) [Group B] [TopologicalSpace B] (S : Type) [TopologicalSpace S] [MulAction B S] (M : Type) [AddCommGroup M], Representation ℤ B M → Prop) : Prop := AV fun p _ B _ _ =>
  ∀ (S : Type) [TopologicalSpace S] [CompactSpace S] [T2Space S] [TotallyDisconnectedSpace S] [MulAction B S] [ContinuousSMul B S] (M : Type) [AddCommGroup M] (ρ : Representation ℤ B M), IsSmoothPrimaryTorsion p ρ → T p B S M ρ
def CocycleLocalToGlobal : Prop := ForallCompactActionModules fun _ _ B _ _ S _ _ M _ ρ => ∀ z : B → S → M, IsLocallyConstant z.uncurry → d1 ρ z = 0 → (∀ s, ∃ m, ∀ a ∈ stabilizer B s, z a s = ρ a m - m) → ∃ w, IsLocallyConstant w ∧ z = d0 ρ w
def ForallOpenNormalSubgroups (T : ∀ (p : ℕ) [Fact p.Prime] (B : Type) [Group B] [TopologicalSpace B], Subgroup B → Prop) : Prop := AV fun p _ B _ _ => ∀ F : Subgroup B, IsOpen (F : Set B) → F.Normal → IsFreeProPQuotient p (⊥ : Subgroup F) → T p B F
def ProductOfTrees : Prop := ForallOpenNormalSubgroups fun p _ B _ _ _ => ∃ (S : Type) (_ : TopologicalSpace S) (_ : CompactSpace S) (_ : T2Space S) (_ : TotallyDisconnectedSpace S) (_ : MulAction B S) (_ : ContinuousSMul B S), Nonempty S ∧ (∀ s : S, Finite (stabilizer B s)) ∧
  ∀ (M : Type) [AddCommGroup M] (ρ : Representation ℤ B M), IsSmoothPrimaryTorsion p ρ → NoFiniteSubgroupCohomology ρ .univ → ∀ z : B → S → M, IsLocallyConstant z.uncurry → (∀ g h s s', d1 ρ z g h s = d1 ρ z g h s') → ∃ w, IsLocallyConstant w ∧ ∀ g s s', z g s - d0 ρ w g s = z g s' - d0 ρ w g s'
def CocyclesLift : Prop := ForallOpenNormalSubgroups fun p _ B _ _ _ => ∀ (M N : Type) [AddCommGroup M] [AddCommGroup N] (ρ : Representation ℤ B M) (τ : Representation ℤ B N) (π : M →+ N) d, IsSmoothPrimaryTorsion p ρ → Function.Surjective π → (∀ g m, π (ρ g m) = τ g (π m)) → NoFiniteSubgroupCohomology ρ π.ker → NoFiniteSubgroupCohomology τ .univ →
  Z1 ⊤ τ d → ∃ e, Z1 ⊤ ρ e ∧ π ∘ e = d
def ForallModulesWithSubgroup (T : ∀ (B : Type) [Group B] [TopologicalSpace B] (S : Type) [TopologicalSpace S] [MulAction B S] (M : Type) [AddCommGroup M], Representation ℤ B M → Subgroup B → Prop) : Prop := ForallCompactActionModules fun p _ B _ _ S _ _ M _ ρ =>
  ∀ F : Subgroup B, IsOpen (F : Set B) → F.Normal → IsFreeProPQuotient p (⊥ : Subgroup F) → Nonempty S → (∀ A : Subgroup B, Finite A → A ≠ ⊥ → ∃! s : S, A ≤ stabilizer B s) → T B S M ρ F
def SU : Prop := ForallModulesWithSubgroup fun B _ _ S _ _ M _ ρ F => ∀ z : B → S → M, IsLocallyConstant z.uncurry → (∀ g h s s', d1 ρ z g h s = d1 ρ z g h s') →
  ∃ (y : B → (B ⧸ F) × S → M) (u : B → M), IsLocallyConstant y.uncurry ∧ d1 ρ y = 0 ∧ ∀ g s, z g s = u g + ∑ᶠ q, y g (q, s)
def StabilizerDetection : Prop := ForallModulesWithSubgroup fun B _ _ S _ _ _ _ ρ _ => ∀ c, Z2 ρ c → (∀ s : S, ∃ u, IsCoboundaryOn (stabilizer B s) ρ c u) → ∃ u, IsCoboundaryOn ⊤ ρ c u
def ForallPrimeIndexSubgroups (T : ∀ (p : ℕ) [Fact p.Prime] (B : Type) [Group B] [TopologicalSpace B], Subgroup B → Set B → Prop) : Prop := ForallOpenNormalSubgroups fun p _ B _ _ F => F.index = p → ∀ b ∉ F, T p B F {c | c ^ p = 1 ∧ b⁻¹ * c ∈ F}
def D1 : Prop := ForallPrimeIndexSubgroups fun p _ B _ _ _ C => (∀ (M : Type) [AddCommGroup M] (ρ : Representation ℤ B M) c, IsSmoothPrimaryTorsion p ρ → Z2 ρ c → (∀ s ∈ C, ∃ u, IsCoboundaryOn (centralizer {s}) ρ c u) → ∃ u, IsCoboundaryOn ⊤ ρ c u) ∧
  ∃ (m : ℕ) (s : Fin m → B), (∀ j, s j ∈ C) ∧ (∀ c ∈ C, ∃! j, IsConj (s j) c) ∧ ∀ ψ : ∀ j, centralizer {s j} →* Multiplicative (ZMod p), (∀ j, Continuous (ψ j)) → ∃ χ : B →* Multiplicative (ZMod p), Continuous χ ∧ ∀ j y, χ y.1 = ψ j y
def C1 : Prop := ForallPrimeIndexSubgroups fun p _ _ _ _ _ C => IsFreeProPQuotient p (Subgroup.closure C)
def C2 : Prop := ForallPrimeIndexSubgroups fun p _ B _ _ F C => C.Nonempty → Module.finrank ℂ_[p] (HomomorphismSpan p F) + p = p * Module.finrank ℂ_[p] (HomomorphismSpan p (⊤ : Subgroup B)) + 1 → (∃ c ∈ C, centralizer {c} ⊓ F ≠ ⊥) ∧ ∃ c ∈ C, IsProcyclic (centralizer {c} ⊓ F)
def C3 : Prop := AV fun p _ G _ _ => ∀ (O : Subgroup G) [O.FiniteIndex] (t : G →* Multiplicative ℤ_[p]), IsOpen (O : Set G) → O.index = p → Continuous t → DetectingSubgroupsIntersection p G ≤ t.ker → ∃ m : O →* Multiplicative ℤ_[p], Continuous m ∧ DetectingSubgroupsIntersection p O ≤ m.ker ∧ t = m.transfer
def TA : Prop := AV fun p _ B _ _ => ∀ (U : Subgroup B), ∀ O ≤ U, IsOpen (O : Set B) → U ≤ normalizer (O : Set B) → FiniteDimensional ℂ_[p] (HomomorphismSpan p O) ∧ tk p O 1 = Module.finrank ℂ_[p] (HomomorphismSpan p O) ∧ ∀ g ∈ normalizer (U : Set B) ⊓ normalizer (O : Set B),
  O.relIndex U * tk p U g = ∑ᶠ q : U ⧸ O.subgroupOf U, tk p O (g * q.out.1) ∧ (∀ o ∈ O, tk p O (g * o) = tk p O g) ∧ (∀ n, ¬ p ∣ n → tk p O (g ^ n) = tk p O g) ∧
    ∀ (B' : Type) [Group B'] [TopologicalSpace B'] [MeasureValuedCocycles.Pf B'] (π : B' →* B) g', Continuous π → O ≤ π.range → π g' = g → (∀ l : B' → ℂ_[p], IsZeroExtendedHom (O.comap π) l → ∀ y ∈ π.ker, l y = 0) → tk p (O.comap π) g' = tk p O g
def TT : Prop := ForallOpenNormalSubgroups fun p _ B _ _ F => ∀ g (t : B →* Multiplicative ℤ_[p]), F ⊔ zpowers g = ⊤ → Continuous t → IsUnit (t g).toAdd → (∀ y ∈ F, ¬ IsUnit (t y).toAdd) → tk p F g = 1
def V0 : Prop := ForallOpenNormalSubgroups fun p _ B _ _ F => ∀ W ≥ F, NoLefschetzNumberOff p W F ∨ ∃ x ∉ W, ∃ O ≤ F, ∃ e ≠ 0, IsOpen (O : Set B) ∧ x ^ (e : ℕ) ∈ O ∧ ∀ m : B → ℂ_[p], IsZeroExtendedHom O m → m (x ^ e) = 0
def V1 : Prop := ForallOpenNormalSubgroups fun p _ _ _ _ F => p ≠ 2 → NoLefschetzNumberOff p F F → ClassDyingOnMaximalSubgroups p F → Module.finrank ℂ_[p] (HomomorphismSpan p F) ≤ 1
def V2 : Prop := ForallOpenNormalSubgroups fun p _ _ _ _ F => p ≠ 2 → ∀ W ≥ F, W.Normal → NoLefschetzNumberOff p W F → ClassDyingOnMaximalSubgroups p W → Module.finrank ℂ_[p] (HomomorphismSpan p W) ≤ 1
def ExponentPQuotientStatement : Prop := ForallSurfaceGroups fun p _ Y => ∀ W : Subgroup Y.Q, (∀ (P : Type) [Group P] [Finite P] (t : Y.Q →* P), (∀ a : P, a ^ p = 1) → commutator P ≤ center P → IsLocallyConstant t → W ≤ t.ker) → ClassDyingOnMaximalSubgroups p W
def OfV : Prop := (FreeOfNoDegreeTwoClass → FZ) ∧ (FZ → FreeProPCentralizers) ∧ (A1 → A2 → A3 → FreeOfNoDegreeTwoClass → Q1 ∧ K0) ∧ (FZ → Q1 → Q2) ∧ (FZ → CocycleLocalToGlobal → ProductOfTrees ∧ (ProductOfTrees → CocyclesLift) ∧ (CocyclesLift → SU) ∧ (SU → StabilizerDetection ∧ (FreeProPCentralizers → StabilizerDetection → D1))) ∧ (FreeOfNoDegreeTwoClass → FZ → FreeProPCentralizers → D1 → C1 ∧ (C1 → TA → C2) ∧ (Q1 → K0 → C3)) ∧ (C3 → Q3) ∧
  (FZ → TA → TT ∧ (TT → V0) ∧ (FreeProPCentralizers → (StabilizerDetection → D1 → C2 → V1) ∧ (C1 → V1 → V2))) ∧ (TA → V0 → V2 → ExponentPQuotientStatement → U.ClassDiesInFreeQuotient) ∧ (Q1 → Q2 → Q3 → C.CanonicalFreeQuotient)
end ProPGrothendieck.SO.V
