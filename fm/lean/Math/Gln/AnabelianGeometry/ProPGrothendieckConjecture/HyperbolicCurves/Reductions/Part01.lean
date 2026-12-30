import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.Characters
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Statements.NonconstantUnit

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter NormedSpace ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise
structure Cu {p : ℕ} [Fact p.Prime] (X : ClosedCurveField p) (Q : Type) [Group Q] [TopologicalSpace Q] where
  t : X.Ω
  B : Set (Qb p)
  J : Subgroup X.Au
  π : X.Au → Q
  mp : IsUnramifiedContinuousMap X t B J π
def HoldsNearIdentity₃ {p : ℕ} [Fact p.Prime] (X : ClosedCurveField p) (R : X.Au → Prop) : Prop := ∃ S : Set X.Ω, S.Finite ∧ ∀ s ∈ X.PointwiseFixingSubgroup S, R s
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] (O : Subgroup Q) {r : ℕ} (x : Fin (r + 1) → Q)
def SubgroupLayerCondition : Prop := ∀ κ : MulAut Q, Continuous κ → ∀ u, κ u ∈ O ↔ u ∈ O
variable (p) in
def IsTrivialOnHoms (n : MulAut Q) : Prop := Continuous n ∧ ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair (p := p) O 1 l → ∀ u ∈ O, l (n u) = l u
def CharacterCochainCondition (ψ c : Q → ℂ_[p]) : Prop := ∃ b, ∀ u ∈ O, c u = b * (ψ u - 1)
variable (p) in
def ActsByScalars (n : MulAut Q) : Prop := ∀ ψ : CharacterSpace₂ p O, ∃ a : ℂ_[p], ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ.1 c → CharacterCochainCondition O ψ.1 (c ∘ n - a • c)
def mx (κ : MulAut Q) (ψ : Q → ℂ_[p]) : Matrix (Fin r) (Fin r) ℂ_[p] := .of fun j k =>
  (fun c : Q → ℂ_[p] => (ψ (x 0) - 1) * c (x j.succ) - (ψ (x j.succ) - 1) * c (x 0)) (ec O x (ψ ∘ κ) (Pi.single k.succ 1) ∘ κ.symm)
def AutomorphismSetConditionAt (N : Set (MulAut Q)) (ζ : CharacterSpace₂ p O) : Prop := ζ.1 (x 0) ≠ 1 ∧ Submodule.span ℂ_[p] ((mx O x · ζ.1) '' N) = ⊤
def HeisenbergCochainCondition (ψ c c' e : Q → ℂ_[p]) : Prop := NodalCurveWithGroup.IsCharacterCocyclePair O ψ c ∧ NodalCurveWithGroup.IsCharacterCocyclePair O ψ⁻¹ c' ∧ ContinuousOn e O ∧ ∀ u ∈ O, ∀ v ∈ O, e (u * v) = e u + e v + c' u * ψ u * c v
def pr {n : ℕ} (y : Fin n → Q) (ψ c c' e : Q → ℂ_[p]) : ℂ_[p] := ∑ k, (e (y k) - c' (y k) * ψ (y k) * c (y k) / (ψ (y k) - 1))
variable (p) in
def IsSurfaceMarking {g n : ℕ} (a b : Fin g → Q) (y : Fin (n + 1) → Q) : Prop := Fr p O (Fin.append (Fin.append a b) (y ∘ .succ)) ∧ rel a b * (List.ofFn y).prod = 1
end
namespace Cu
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Q : Type} [Group Q] [TopologicalSpace Q] (A : Cu X Q) (O : Subgroup Q) {r : ℕ} (x : Fin (r + 1) → Q)
abbrev P : Type := X.PP A.t A.Bᶜ
abbrev bz : (Q → ℂ_[p]) → (Q → ℂ_[p]) → A.P → ℂ_[p] := CocycleForm X A.t A.B A.π
def 𝓩 : Filter A.P := comap (fun V => X.ev V A.t) cofinite
def LayerAutomorphismSet : Set X.Au := {s | s ∈ A.J ∧ A.π s ∈ O}
def LayerFunctionSet : Set X.Ω := {f | ∀ s ∈ A.LayerAutomorphismSet O, s f = f}
def IsProPGroupOfCurve₂ : Prop := ∃ (M : IntermediateField (Qb p) X.Ω) (C : _) (k : ProPGrothendieck.Ge M →* Q), IsProPCurveGroup p C k ∧ A.J = X.PointwiseFixingSubgroup M ∧ InducesGroupMap A.J A.π .refl k
def IsCompatibleAutomorphismPair (s : X.Au) (κ : MulAut Q) : Prop := Continuous κ ∧ ∀ g ∈ A.J, s * g * s⁻¹ ∈ A.J ∧ s⁻¹ * g * s ∈ A.J ∧ A.π (s * g * s⁻¹) = κ (A.π g)
def HasWeight₂ (k : ℕ) (l : Q → ℂ_[p]) : Prop := NodalCurveWithGroup.IsCharacterCocyclePair O 1 l ∧ HoldsNearIdentity₃ X fun s => ∀ κ, A.IsCompatibleAutomorphismPair s κ → ∀ u ∈ O, l (κ u) = zC p (X.χ s) ^ k * X.res s • l u
def IsCuspPlace (V : X.ValuationRings) : Prop := IsPlaceTrivialOnConstants ℚ_[p] V ∧ ∃ s ∈ A.J, s • V = V ∧ A.π s ≠ 1
def IsUnitFunction (u : X.Ω) : Prop := Transcendental (Qb p) u ∧ u ∈ A.LayerFunctionSet O ∧ ∀ V, IsPlaceTrivialOnConstants ℚ_[p] V → A.IsCuspPlace V ∨ V.valuation u = 1
def Lw (G : X.Ω) : Prop := G ∈ A.LayerFunctionSet O ∧ (∀ V : A.P, G ∈ V.1) ∧ ∀ V w w', IsParameterWithDlog A.t A.B V w w' → w' * G ∈ V ∧ (A.IsCuspPlace V ∨ V.valuation (w' * G) < 1)
def IsRegularAtPlace (G : X.Ω) (V : X.ValuationRings) : Prop := ∀ w w', IsParameterWithDlog A.t A.B V w w' → X.ev V (w' * G) ≠ 0 ∨ (¬ A.IsCuspPlace V ∧ PadicSimpsonCocycles.IsUniformiserIn X (A.LayerFunctionSet O) V (w' * G))
def Gd (G : X.Ω) : Prop := A.Lw O G ∧ (∀ V, A.IsRegularAtPlace O G V) ∧ ∀ V : A.P, X.ev V G = 0 → V.1.valuation G = V.1.valuation (A.t - X.c (X.ev V A.t))
def AreConjugatePlaces₂ (V W : A.P) : Prop := ∃ s ∈ A.LayerAutomorphismSet O, s • V.1 = W.1
def HasZeroOfOrderAtLeast (l : Q → ℂ_[p]) (V : A.P) (e : ℕ) : Prop := ∃ ρ b, IsSheetOverDisc X A.t A.B (A.LayerAutomorphismSet O) V ρ b ∧ ∀ W : A.P, W.1 ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X A.t V ρ b → ‖A.bz 1 l W‖ * ‖ρ‖ ^ (e + 1) ≤ ‖X.ev W A.t - X.ev V A.t‖ ^ e
def yv (ψ : Q → ℂ_[p]) (V : A.P) (j : Fin (r + 1)) : ℂ_[p] := A.bz ψ (ec O x ψ (Pi.single j 1)) V
def Fi (ψ : Q → ℂ_[p]) : Submodule ℂ_[p] (Fin (r + 1) → ℂ_[p]) := Submodule.span _ {w | A.bz ψ (ec O x ψ w) = 0}
def HasRank₂ (n : ℕ) : Prop := ∃ l : Fin n → Q → ℂ_[p], (∀ i, NodalCurveWithGroup.IsCharacterCocyclePair O 1 (l i)) ∧ LinearIndependent ℂ_[p] fun i => A.bz 1 (l i)
def IsBoundaryOfFourPointClass (l : Q → ℂ_[p]) (V : Fin 4 → A.P) (c : ℂ_[p]) : Prop := HoldsNearIdentity₃ X fun s => ∀ g : Fin 4 → X.Au, (∀ i, g i ∈ A.LayerAutomorphismSet O ∧ s • (V i).1 = g i • (V i).1) →
  l (A.π (g 0)) - l (A.π (g 1)) - l (A.π (g 2)) + l (A.π (g 3)) = zC p (X.χ s) * X.res s • c - c
structure StableLineWithZeros (l : Q → ℂ_[p]) {m : ℕ} (V : Fin m → A.P) : Prop where
  hb : IsBoundedHom O l ∧ A.HasWeight₂ O 1 l ∧ ∀ i, A.HasZeroOfOrderAtLeast O l (V i) 1
  bb : ∀ n z (ψ : CharacterSpace₂ p O) c, IsExponentialOnLine l n z ψ → z ≠ 0 → NodalCurveWithGroup.IsCharacterCocyclePair O ψ.1 c → (∀ i, A.bz ψ.1 c (V i) = 0) → CharacterCochainCondition O ψ.1 c
  key : ∀ (i : Fin 4 → Fin m), ∀ c ∈ l '' O, A.IsBoundaryOfFourPointClass O l (V ∘ i) c → i 0 = i 1 ∧ i 2 = i 3 ∨ i 0 = i 2 ∧ i 1 = i 3
abbrev E : Type := {e : X.Au × MulAut Q // A.IsCompatibleAutomorphismPair e.1 e.2}
abbrev F : Type := FractionRing (AnalyticFunctionAlgebra₂ p O)
variable [IsDomain (AnalyticFunctionAlgebra₂ p O)] (σ : A.E → F (p := p) O ≃+* F (p := p) O) (m : A.E → GL (Fin r) (F (p := p) O))
def KummerCondition₃ : Prop := ∀ e, (∀ φ : AnalyticFunctionAlgebra₂ p O, ∃ φ' : AnalyticFunctionAlgebra₂ p O, σ e (algebraMap _ _ φ) = algebraMap _ _ φ' ∧ ∀ ψ ψ' : CharacterSpace₂ p O, (∀ u, ψ'.1 (e.1.2 u) = X.res e.1.1 • ψ.1 u) → φ'.1 ψ' = X.res e.1.1 • φ.1 ψ) ∧
  ∃ a : Matrix (Fin r) (Fin r) (AnalyticFunctionAlgebra₂ p O), (m e).1 = a.map (algebraMap _ _) ∧ ∀ ψ i j, (a i j).1 ψ = mx O x e.1.2 ψ.1 i j
def kk : DichotomyData ℂ_[p] r := { Λ := AnalyticFunctionAlgebra₂ p O, F := F O, T := {ζ : CharacterSpace₂ p O // Tr ζ}, Z := A.P, E := A.E, ev := fun ζ => (Pi.evalAlgHom _ _ ζ.1).comp (AnalyticFunctionAlgebra₂ p O).val, y := fun ζ V j => A.yv O x ζ.1.1 V j.succ, 𝓩 := A.𝓩, 𝓔 := ⨅ S : Finset X.Ω, 𝓟 {e | e.1.1 ∈ X.PointwiseFixingSubgroup S}, σ := σ, m := m }
omit [IsDomain (AnalyticFunctionAlgebra₂ p O)]
def IsCuspMarking {g n : ℕ} (a b : Fin g → Q) (y : Fin (n + 1) → Q) : Prop := IsSurfaceMarking p O a b y ∧ (∃ L : IntermediateField (Qb p) X.Ω, L = A.LayerFunctionSet O ∧ IsFunctionFieldOfGenus (Qb p) L g) ∧
  ∃ (V : _ → X.ValuationRings) (s : _ → X.Au), (∀ k, A.IsCuspPlace (V k) ∧ IsCanonicalInertiaGenerator X (A.LayerFunctionSet O) (V k) (s k) ∧ A.π (s k) = y k) ∧ ∀ W, A.IsCuspPlace W → ∃! k, ∃ g ∈ A.LayerAutomorphismSet O, g • V k = W
def Im (A' : Cu X Q) (θ : X.Ω ≃ₐ[Qb p] X.Ω) : Prop := ∀ s ∈ A.J, ∃ s' ∈ A'.J, (∀ z, s (θ z) = θ (s' z)) ∧ A'.π s' = A.π s
def IsComposedWith {P : Type} [Group P] [TopologicalSpace P] (A₀ : Cu X P) (φ : P → Q) : Prop := A.t = A₀.t ∧ A.B = A₀.B ∧ A.J = A₀.J ∧ A.π = φ ∘ A₀.π
def CurveMapAuxCondition : Prop := ∃ s ∈ A.J, ∃ s' ∈ A.J, A.π s * A.π s' ≠ A.π s' * A.π s
def IsIntertwinedPairGroup {P : Type} [Group P] [TopologicalSpace P] (A₀ : Cu X P) (φ : P →* Q) (N : Subgroup (MulAut P × MulAut Q)) : Prop := Continuous φ ∧ (∀ n ∈ N, Continuous n.1 ∧ Continuous n.2 ∧ ∀ u, φ (n.1 u) = n.2 (φ u)) ∧
  ∀ U : OpenSubgroup Q, HoldsNearIdentity₃ X fun s => ∀ κ κ', A₀.IsCompatibleAutomorphismPair s κ → A.IsCompatibleAutomorphismPair s κ' → ∀ n ∈ N, ∃ q ∈ U, (κ * n.1 * κ⁻¹, MulAut.conj q * (κ' * n.2 * κ'⁻¹)) ∈ N
def AutomorphismSubgroupCondition₂ (N : Subgroup (MulAut Q)) : Prop := HoldsNearIdentity₃ X fun s => ∀ κ, A.IsCompatibleAutomorphismPair s κ → ∀ n ∈ N, ∃ q ∈ O, MulAut.conj q * (κ * n * κ⁻¹) ∈ N
end Cu
def AC' (T : ∀ (p : ℕ) [Fact p.Prime] (X : ClosedCurveField p) (Q : Type) [Group Q] [TopologicalSpace Q], Cu X Q → Prop) : Prop :=
  ForAllClosedCurveFields fun p _ X => ∀ (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] A, T p X Q A
def AL' (T : ∀ (p : ℕ) [Fact p.Prime] (X : ClosedCurveField p) (Q : Type) [Group Q] [TopologicalSpace Q] (_ : Cu X Q) (_ : Subgroup Q) (r : ℕ), (Fin (r + 1) → Q) → Prop) : Prop :=
  AC' fun p _ X Q _ _ A => ∀ O r x, 1 ≤ r → Fr p O x → T p X Q A O r x
def ForAllDeepCharacteristicLayers (T : ∀ (p : ℕ) [Fact p.Prime] (X : ClosedCurveField p) (Q : Type) [Group Q] [TopologicalSpace Q] (_ : Cu X Q) (_ : Subgroup Q) (r : ℕ), (Fin (r + 1) → Q) → Prop) : Prop :=
  AC' fun p _ X Q _ _ A => A.IsProPGroupOfCurve₂ → A.CurveMapAuxCondition → (∃ V, A.IsCuspPlace V) → ∃ N : OpenSubgroup Q, ∀ O ≤ N.toSubgroup, ∀ r x, SubgroupLayerCondition O → 1 ≤ r → Fr p O x → T p X Q A O r x
def GaloisActionAndLayers : Prop := AC' fun p _ X Q _ _ A => A.IsProPGroupOfCurve₂ → (∀ q, ∃ s ∈ A.J, A.π s = q) ∧ (∀ s κ κ', A.IsCompatibleAutomorphismPair s κ → A.IsCompatibleAutomorphismPair s κ' → κ = κ') ∧ (∀ N : OpenSubgroup Q, (HoldsNearIdentity₃ X fun s => ∃ κ, A.IsCompatibleAutomorphismPair s κ ∧ ∀ u, u⁻¹ * κ u ∈ N) ∧
    (∃ O : OpenSubgroup Q, O ≤ N ∧ SubgroupLayerCondition O.toSubgroup) ∧ ∀ V : A.P, HoldsNearIdentity₃ X fun s => ∃ g ∈ A.LayerAutomorphismSet N.toSubgroup, s • V.1 = g • V.1) ∧
  (A.CurveMapAuxCondition → (∃ V, A.IsCuspPlace V) → Subgroup.center Q = ⊥ ∧ ∀ O : OpenSubgroup Q, ∃ (r : ℕ) (x : Fin (r + 1) → Q), 1 ≤ r ∧ Fr p O.toSubgroup x)
def MarkingStatement : Prop := ForAllDeepCharacteristicLayers fun _ _ _ Q _ _ A O r _ => ∃ (g n : ℕ) (a b : Fin g → Q) (y : Fin (n + 1) → Q), 3 ≤ g ∧ 2 * g + n = r + 1 ∧ 4 ≤ n ∧ A.IsCuspMarking O a b y
def RowsStatement : Prop := AL' fun p _ _ _ _ _ A O _ x => (∀ j u, u ∈ O → (fun ψ : CharacterSpace₂ p O => ec O x ψ.1 (Pi.single j 1) u) ∈ AnalyticFunctionAlgebra₂ p O) ∧ (∀ ψ c V, NodalCurveWithGroup.IsCharacterCocyclePair O ψ c → A.bz ψ c V = A.yv O x ψ V ⬝ᵥ (c ∘ x)) ∧
  (∀ (ζ : CharacterSpace₂ p O) j, Tr ζ → IsSumOfFunctionValues _ A.t A.B (A.yv O x ζ.1 · j)) ∧ ∀ l, IsBoundedHom O l → (∀ n z (ψ : CharacterSpace₂ p O), IsExponentialOnLine l n z ψ → A.bz ψ.1 (ψ.1 - 1) = z • A.bz 1 l) ∧
    ∀ V (e : ℕ) j, 0 < e → A.HasZeroOfOrderAtLeast O l V e → IsAnalyticAlongLineWithGrowth l (1 / (e + 1)) fun ψ : CharacterSpace₂ p O => A.yv O x ψ.1 V j
def BB : Prop := AC' fun p _ X Q _ _ A => ∀ (O : OpenSubgroup Q) G ψ c (z : ℂ_[p]), A.IsProPGroupOfCurve₂ → A.Gd O.toSubgroup G → z ≠ 0 → NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup ψ c → (∀ V, A.bz ψ (ψ - 1) V = z * X.ev V G) →
  (∀ V : A.P, X.ev V G = 0 → A.bz ψ c V = 0) → CharacterCochainCondition O.toSubgroup ψ c
def WeightsZeroAndOne₂ : Prop := AC' fun p _ X Q _ _ A => A.IsProPGroupOfCurve₂ → ∀ O : OpenNormalSubgroup Q, ∃ (m n : ℕ) (e : Fin m → Q → ℂ_[p]) (l : Fin n → Q → ℂ_[p]) (G : Fin n → X.Ω), LinearIndependent (Qb p) G ∧
  (∀ f, A.Lw O.toSubgroup f ↔ f ∈ Submodule.span (Qb p) (Set.range G)) ∧ (∀ i, A.HasWeight₂ O.toSubgroup 0 (e i) ∧ A.bz 1 (e i) = 0) ∧ (∀ i, A.HasWeight₂ O.toSubgroup 1 (l i) ∧ ∀ V, A.bz 1 (l i) V = X.ev V (G i)) ∧
  ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 c → ∃! a : (Fin m → ℂ_[p]) × (Fin n → ℂ_[p]), ∀ u ∈ O, c u = ∑ i, a.1 i * e i u + ∑ i, a.2 i * l i u
def I4 : Prop := ForAllDeepCharacteristicLayers fun p _ X _ _ _ A O _ _ => (∀ V, ∃ G, A.Lw O G ∧ A.IsRegularAtPlace O G V) ∧ ∀ (V : Fin 4 → A.P) (a : Fin 4 → Qb p), (∀ i j, A.AreConjugatePlaces₂ O (V i) (V j) → a i = a j) → ∃ G, A.Lw O G ∧ ∀ i, X.ev (V i) G = a i
def GenericForm : Prop := ForAllDeepCharacteristicLayers fun p _ X _ _ _ A O _ _ => ∀ u n (G : Fin n → X.Ω) (T : Finset ℂ_[p]), ∀ S ∈ A.𝓩, A.IsUnitFunction O u → (∀ f, A.Lw O f ↔ f ∈ Submodule.span (Qb p) (Set.range G)) →
  ∃ (a : Fin n → Qb p) (m : ℕ) (V : Fin m → A.P), LinearIndependent (IntermediateField.adjoin ℚ_[p] (T : Set ℂ_[p])) (fun i => (a i : ℂ_[p])) ∧ A.Gd O (∑ i, a i • G i) ∧ (∀ i, V i ∈ S) ∧
    (∀ W : A.P, X.ev W (∑ i, a i • G i) = 0 ↔ ∃ i, A.AreConjugatePlaces₂ O (V i) W) ∧ ∀ (i : Fin 4 → Fin m) (k : ℕ), k ≠ 0 →
      (X.ev (V (i 0)) u * X.ev (V (i 3)) u) ^ k = (X.ev (V (i 1)) u * X.ev (V (i 2)) u) ^ k → i 0 = i 1 ∧ i 2 = i 3 ∨ i 0 = i 2 ∧ i 1 = i 3
def KU' : Prop := AC' fun _ _ X Q _ _ A => ∀ (O : OpenNormalSubgroup Q) u, A.IsProPGroupOfCurve₂ → A.IsUnitFunction O.toSubgroup u → ∃ l, A.HasWeight₂ O.toSubgroup 1 l ∧ ∀ V, ∀ c ∈ l '' O, A.IsBoundaryOfFourPointClass O.toSubgroup l V c →
  ∃ k : ℕ, k ≠ 0 ∧ (X.ev (V 0) u * X.ev (V 3) u) ^ k = (X.ev (V 1) u * X.ev (V 2) u) ^ k
def CurveLayerCondition {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Q : Type} [Group Q] [TopologicalSpace Q] (A : Cu X Q) (O : Subgroup Q) : Prop := ∀ S ∈ A.𝓩, ∃ (l : _) (m : ℕ) (V : Fin m → A.P), A.StableLineWithZeros O l V ∧ ∀ i, V i ∈ S
def FormZerosStatement : Prop := ForAllDeepCharacteristicLayers fun _ _ _ _ _ _ A O _ _ => (∃ u, A.IsUnitFunction ⊥ u) → CurveLayerCondition A O
def KernelDimension : Prop := AL' fun p _ X Q _ _ A O _ x => ∀ g n (a b : Fin g → Q) (y : Fin (n + 1) → Q) (ζ : CharacterSpace₂ p O) m (e : Fin (n + 1) → ℕ), A.IsProPGroupOfCurve₂ → O.Normal → A.IsCuspMarking O a b y → Tr ζ → (∃ u ∈ O, ζ.1 u ≠ 1) →
  (∀ k, e k < p ^ m ∧ ζ.1 (y k) * (X.ζ m : ℂ_[p]) ^ e k = 1) → p ^ m * Module.finrank ℂ_[p] (A.Fi O x ζ.1) = p ^ m * g + ∑ k, e k
def K1 : Prop := AL' fun p _ _ _ _ _ A O _ x => SubgroupLayerCondition O → ∀ [IsDomain (AnalyticFunctionAlgebra₂ p O)], ∃ σ m, A.KummerCondition₃ O x σ m
def K2 : Prop := ForAllDeepCharacteristicLayers fun p _ _ _ _ _ A O _ x => ∀ [IsDomain (AnalyticFunctionAlgebra₂ p O)] σ m (ζ : (A.kk O x σ m).T) l n (V : Fin n → A.P), A.KummerCondition₃ O x σ m → ζ.1.1 (x 0) ≠ 1 → A.StableLineWithZeros O l V → ∃ (γ : _) (P : _) (i : _ → Fin n), (A.kk O x σ m).IsLineWithRows ζ γ P (V ∘ i)
def K3 : Prop := ForAllDeepCharacteristicLayers fun p _ _ _ _ _ A O _ x => ∀ [IsDomain (AnalyticFunctionAlgebra₂ p O)] σ m, A.KummerCondition₃ O x σ m → CurveLayerCondition A O → (A.kk O x σ m).Ok
def PointwiseDichotomy : Prop := ForAllDeepCharacteristicLayers fun p _ _ Q _ _ A O _ x => CurveLayerCondition A O → ∀ N : Subgroup (MulAut Q), (∀ n ∈ N, IsTrivialOnHoms p O n) → A.AutomorphismSubgroupCondition₂ O N → (∀ n ∈ N, ActsByScalars p O n) ∨ HoldsOffThinTorsionSet (AutomorphismSetConditionAt (p := p) O x N)
def IsotropyStatement₂ : Prop := AC' fun p _ _ Q _ _ A => ∀ O g n (a b : Fin g → Q) (y : Fin (n + 1) → Q), A.IsProPGroupOfCurve₂ → O.Normal → A.IsCuspMarking O a b y → (∀ (ζ : CharacterSpace₂ p O) c c' e, Tr ζ → (∀ k, ζ.1 (y k) ≠ 1) → HeisenbergCochainCondition O ζ.1 c c' e →
    A.bz ζ.1 c = 0 → A.bz ζ.1⁻¹ c' = 0 → pr y ζ.1 c c' e = 0) ∧ ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair O 1 l → (A.bz 1 l = 0 ↔ l ∘ y = 0 ∧ ∀ l', NodalCurveWithGroup.IsCharacterCocyclePair O 1 l' → A.bz 1 l' = 0 → ∑ i, (l (a i) * l' (b i) - l (b i) * l' (a i)) = 0)
def PairingInverse : Prop := AF' fun p _ Q _ _ O r x => ∀ g n (a b : Fin g → Q) (y : Fin (n + 1) → Q), IsSurfaceMarking p O a b y → ∃ (M : Matrix (Fin (r + 1)) (Fin (r + 1)) (AnalyticFunctionAlgebra₂ p O)) (δ : AnalyticFunctionAlgebra₂ p O), ∀ ψ : CharacterSpace₂ p O, ((∀ u ∈ O, ψ.1 u = 1) → δ.1 ψ = 1) ∧ ∀ v c,
  c = ec O x ψ.1 (M.map (·.1 ψ) *ᵥ v) → v ⬝ᵥ (ψ.1⁻¹ ∘ x - 1) = 0 → ∀ c', NodalCurveWithGroup.IsCharacterCocyclePair O ψ.1⁻¹ c' → (∃ e, HeisenbergCochainCondition O ψ.1 c c' e) ∧ ((∀ k, ψ.1 (y k) ≠ 1) → ∀ e, HeisenbergCochainCondition O ψ.1 c c' e → pr y ψ.1 c c' e = δ.1 ψ * v ⬝ᵥ (c' ∘ x)) ∧
    ((∀ u ∈ O, ψ.1 u = 1) → c ∘ y = 0 ∧ (c' ∘ y = 0 → ∑ i, (c (a i) * c' (b i) - c (b i) * c' (a i)) = v ⬝ᵥ (c' ∘ x)))
def CurveDuality : Prop := ForAllDeepCharacteristicLayers fun p _ _ _ _ _ A O r x => ∃ M : Matrix (Fin (r + 1)) (Fin (r + 1)) (AnalyticFunctionAlgebra₂ p O), (HoldsOffThinTorsionSet fun ζ => ∀ V, M.map (·.1 ζ) *ᵥ A.yv O x ζ.1⁻¹ V ∈ A.Fi O x ζ.1) ∧
  ∀ ψ : CharacterSpace₂ p O, (∀ u ∈ O, ψ.1 u = 1) → A.Fi O x 1 ≤ Submodule.span ℂ_[p] (Set.range fun V => M.map (·.1 ψ) *ᵥ A.yv O x 1 V)
def PlacesOfLargeDegree : Prop := ForAllClosedCurveFields fun p _ X => ∀ t (B : Set (Qb p)) n (G : Fin n → X.Ω) (T : Finset ℂ_[p]), Transcendental (Qb p) t → B.Finite → LinearIndependent (Qb p) G →
  InfinitelyManyParameterValues X t B fun V => (∀ i, G i ∈ V.1) ∧ LinearIndependent (IntermediateField.adjoin ℚ_[p] (T : Set ℂ_[p])) fun i => (X.ev V (G i) : ℂ_[p])
def FreeLinesZeroAndDoubleZero : Prop := AL' fun _ _ X Q _ _ A O _ _ => ∀ A₀ : Cu X Q, A₀.HasRank₂ O 2 → A.HasRank₂ O 4 → InfinitelyManyParameterValues X A₀.t A₀.B fun V => InfinitelyManyParameterValues X A.t A.B fun W => ∃ l, IsBoundedHom O l ∧ HasMinimalKernel O l ∧ A₀.HasZeroOfOrderAtLeast O l V 1 ∧ A.HasZeroOfOrderAtLeast O (-l) W 2
def PP : Prop := ForAllDeepCharacteristicLayers fun p _ X Q _ _ A O _ x => ∀ A₀ : Cu X Q, A₀.HasRank₂ O 2 → (HoldsOffThinTorsionSet fun ζ : CharacterSpace₂ p O => A.Fi O x ζ.1 ≤ A₀.Fi O x ζ.1) → A.Fi O x 1 ≤ A₀.Fi O x 1
def E1 : Prop := AL' fun p _ X Q _ _ A O _ x => A.IsProPGroupOfCurve₂ → O.Normal → ∀ (O' : Subgroup Q) d (x' : Fin d → Q), O' ≤ O → SubgroupLayerCondition O' → Fr p O' x' → (HoldsNearIdentity₃ X fun s => ∀ κ, A.IsCompatibleAutomorphismPair s κ → IsTrivialOnHoms p O' κ → ActsByScalars p O' κ) →
  ∀ k [NeZero (p ^ k)] (ζ ξ : CharacterSpace₂ p O), (∀ u ∈ O, ζ.1 u ^ p ^ k = 1 ∧ ξ.1 u ^ p ^ k = 1) → Set.EqOn ζ.1 ξ.1 O' → (∃ u ∈ O', ζ.1 u ≠ 1) →
    (Matrix.of fun i j : (ZMod (p ^ k))ˣ => (Module.finrank ℂ_[p] (A.Fi O x (ζ.1 ^ (i.1 * j.1).val)) : ℚ) - Module.finrank ℂ_[p] (A.Fi O x (ξ.1 ^ (i.1 * j.1).val))).rank ≤ d ^ 2
def DeepLayersGood : Prop := ForAllDeepCharacteristicLayers fun p _ X _ _ _ A O _ _ => ¬ HoldsNearIdentity₃ X fun s => ∀ κ, A.IsCompatibleAutomorphismPair s κ → IsTrivialOnHoms p O κ → ActsByScalars p O κ
def AP' (T : ∀ (p : ℕ) [Fact p.Prime] (X : ClosedCurveField p) (Q : Type) [Group Q] [TopologicalSpace Q] (_ : Cu X Q) (P : Type) [Group P] [TopologicalSpace P], Cu X P → Cu X Q → (P →* Q) → Prop) : Prop :=
  AC' fun p _ X Q _ _ A => ∀ (P : Type) [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P] (A₀ : Cu X P) A₁ (φ : P →* Q), A.IsProPGroupOfCurve₂ → A₀.IsProPGroupOfCurve₂ → A₁.IsComposedWith A₀ φ → Continuous φ → A₁.CurveMapAuxCondition → T p X Q A P A₀ A₁ φ
def NZ' : Prop := AP' fun p _ _ Q _ _ _ _ _ _ _ _ φ => ∃ N : OpenSubgroup Q, ∀ O ≤ N.toSubgroup, ∀ r (x : Fin (r + 1) → Q), Fr p O x → HoldsOffThinTorsionSet fun ζ : CharacterSpace₂ p O => ∃ c u, NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 c ∧ φ u ∈ O ∧ ζ.1 (φ u) = 1 ∧ c (φ u) ≠ 0
def N5 : Prop := AP' fun p _ _ Q _ _ A _ _ _ A₀ A₁ φ => ∀ N O r (x : Fin (r + 1) → Q) (ζ : CharacterSpace₂ p O), A.IsIntertwinedPairGroup A₀ φ N → SubgroupLayerCondition O → Fr p O x → Tr ζ → AutomorphismSetConditionAt O x {n | IsTrivialOnHoms p O n ∧ ∃ m, (m, n) ∈ N} ζ →
  (∃ c u, NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 c ∧ φ u ∈ O ∧ ζ.1 (φ u) = 1 ∧ c (φ u) ≠ 0) → 2 ≤ Module.finrank ℂ_[p] (A.Fi O x ζ.1) → A.Fi O x ζ.1 ≠ ⊤ → A.Fi O x ζ.1 = A₁.Fi O x ζ.1
def BadLayerStatement : Prop := ForAllDeepCharacteristicLayers fun p _ X Q _ _ A O _ x => CurveLayerCondition A O → ∀ N : Subgroup (MulAut Q), (∀ n ∈ N, Continuous n) → A.AutomorphismSubgroupCondition₂ O N → (∀ n ∈ N, IsTrivialOnHoms p O n → ActsByScalars p O n) → ∀ n ∈ N, ∀ A₁ : Cu X Q, A₁.IsComposedWith A n →
  HoldsOffThinTorsionSet fun ζ : CharacterSpace₂ p O => A.Fi O x ζ.1 = A₁.Fi O x ζ.1
def MapOfEqualKernels : Prop := AP' fun p _ _ Q _ _ A _ _ _ _ A₁ _ => (∃ V, A.IsCuspPlace V) → (∀ N : OpenSubgroup Q, ∃ O ≤ N.toSubgroup, ∃ (r : ℕ) (x : Fin (r + 1) → Q), SubgroupLayerCondition O ∧ 1 ≤ r ∧ Fr p O x ∧
  HoldsOffThinTorsionSet fun ζ : CharacterSpace₂ p O => A.Fi O x ζ.1 = A₁.Fi O x ζ.1) → ∃ θ, A₁.Im A θ
def AU' : Prop := AC' fun _ _ X Q _ _ A => A.IsProPGroupOfCurve₂ → A.CurveMapAuxCondition → (∃ V, A.IsCuspPlace V) → ∀ N : Subgroup (MulAut Q), (∀ n ∈ N, Continuous n ∧ ∀ A₁ : Cu X Q, A₁.IsComposedWith A n → ∃ θ, A₁.Im A θ) → MulAut.conj.range.relIndex N ≠ 0
def N0 : Prop := AP' fun _ _ _ _ _ _ A _ _ _ A₀ A₁ φ => (∃ u, A.IsUnitFunction ⊥ u) → ∀ N, A.IsIntertwinedPairGroup A₀ φ N → MulAut.conj.range.relIndex (N.map (MonoidHom.snd _ _)) = 0 → ∃ θ, A₁.Im A θ
section
variable (p : ℕ) {K Ω P Q : Type} [Field K] [Field Ω] [Algebra K Ω] [Group P] [Group Q] [TopologicalSpace Q] {M M' : IntermediateField K Ω}
def GaloisHomCondition (C : Set (ValuationSubring M)) (h : ProPGrothendieck.Ge M →* Q) : Prop := Cv M C ∧ Continuous h ∧ Function.Surjective h ∧ h.ker = MaxProPUnramifiedKernel M C p
def CarriesHomTo (s : Ω → Ω) (h : ProPGrothendieck.Ge M → Q) (h' : ProPGrothendieck.Ge M' → Q) : Prop := ∀ u : ProPGrothendieck.Ge M, ∃ v : ProPGrothendieck.Ge M', (∀ z, u.1 (s z) = s (v.1 z)) ∧ h' v = h u
end
def AB' (T : ∀ (p : ℕ) [Fact p.Prime] (K Ω Q : Type) [Field K] [Field Ω] [Algebra K Ω] [Group Q] [TopologicalSpace Q] (M : IntermediateField K Ω), Set (ValuationSubring M) → (ProPGrothendieck.Ge M →* Q) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω Q : Type) [Field K] [IsAlgClosed K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q] M C h,
    p ≠ 2 → Nonempty (K →+* Qb p) → GaloisHomCondition p C h → T p K Ω Q M C h
def GroupInvariantUnderConstantChange : Prop := AB' fun p _ K Ω Q _ _ _ _ _ M C h => ∀ (K' Ω' : Type) [Field K'] [IsAlgClosed K'] [Field Ω'] [Algebra K' Ω'] [IsAlgClosed Ω'] (ι : K →+* K') (J : Ω →+* Ω') (M' : IntermediateField K' Ω') C', Nonempty (K' →+* Qb p) →
  (∀ a, J (algebraMap _ _ a) = algebraMap _ _ (ι a)) → M' = .adjoin K' (J '' M) → Cv M' C' → (∀ V, IsPlaceTrivialOnConstants K' V → (V.comap (algebraMap M' _) ∈ C' ↔ V.comap J ≠ ⊤ ∧ (V.comap J).comap (algebraMap M _) ∈ C)) →
  ∃ h' : ProPGrothendieck.Ge M' →* Q, GaloisHomCondition p C' h' ∧ ∀ u : ProPGrothendieck.Ge M', ∃ v : ProPGrothendieck.Ge M, (∀ z, u.1 (J z) = J (v.1 z)) ∧ h v = h' u
def UB' : Prop := AB' fun _ _ K Ω Q _ _ _ _ _ _ _ h => (∃ a b : Q, a * b ≠ b * a) → ∀ (L : IntermediateField K Ω) (f : ProPGrothendieck.Ge L → Q) (θ θ' : Ω ≃ₐ[K] Ω), L.FG → CarriesHomTo θ f h → CarriesHomTo θ' f h → ∀ z, (∀ u ∈ h.ker, u.1 z = z) → θ z = θ' z
def CoreOverSubPadicClosure : Prop := AB' fun p _ K Ω Q _ _ _ _ _ M C h => ∀ (k P : Type) [Field k] [Algebra k K] [Algebra.IsAlgebraic k K] [Algebra k Ω] [IsScalarTower k K Ω] [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P]
  (L : IntermediateField K Ω) D (g : ProPGrothendieck.Ge L →* P) (φ : P →* Q) (N : Subgroup (MulAut P × MulAut Q)), ProPGrothendieck.IsSubPadic p k → GaloisHomCondition p D g → HasNonconstantProPUnit p M C → Continuous φ → (∃ a b, φ (a * b) ≠ φ (b * a)) →
  (∀ n ∈ N, Continuous n.1 ∧ Continuous n.2 ∧ ∀ u, φ (n.1 u) = n.2 (φ u)) → MulAut.conj.range.relIndex (N.map (MonoidHom.snd _ _)) = 0 →
  (∀ U : OpenSubgroup Q, ∃ S : Finset Ω, ∀ (s : Ω ≃ₐ[k] Ω) (κ : MulAut P) (κ' : MulAut Q), (∀ z ∈ S, s z = z) → CarriesHomTo s g (κ ∘ g) → CarriesHomTo s h (κ' ∘ h) →
    ∀ n ∈ N, ∃ q ∈ U, (κ * n.1 * κ⁻¹, MulAut.conj q * (κ' * n.2 * κ'⁻¹)) ∈ N) → ∃ θ : Ω ≃ₐ[K] Ω, CarriesHomTo θ (φ ∘ g) h
def MC' : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ¬ AC' fun q _ _ _ _ _ A => q = p → A.IsProPGroupOfCurve₂ → A.CurveMapAuxCondition → ∀ u, ¬ A.IsUnitFunction ⊥ u
def OfN : Prop := (CharactersCocyclesFromValues ∧ RingLawsAndGerms ∧ FX ∧ SmallGrowthVanishing ∧ FreeLineConnected ∧ TT ∧ SL ∧ RestrictionCompositionFormRules ∧ InfiniteZerosVanishing ∧ OrderOfZeroOfForms ∧ F1 ∧ F3 ∧ FZ ∧ ExistsUnramifiedContinuousMap ∧ GaloisActionAndLayers) → RowsStatement ∧ BB ∧ MarkingStatement ∧ KU' ∧ PlacesOfLargeDegree ∧ (T2 → WeightsZeroAndOne₂) ∧ (MarkingStatement → I4) ∧ (LF → AU') ∧ (I4 → GenericForm) ∧ (RowsStatement → BB → WeightsZeroAndOne₂ → GenericForm → KU' → FormZerosStatement) ∧ (WeightsZeroAndOne₂ → KernelDimension ∧ IsotropyStatement₂) ∧ (RowsStatement → K1 ∧ PairingInverse) ∧
  (RowsStatement → L1 → StableSubspacesSplitAlongLines → K2) ∧ (RowsStatement → MarkingStatement → KernelDimension → K2 → K3) ∧ (RowsStatement → K1 → K3 → StableSubalgebraDichotomy → PointwiseDichotomy) ∧ (RowsStatement → MarkingStatement → KernelDimension → IsotropyStatement₂ → PairingInverse → CurveDuality) ∧ (CountableConstantsSpecialise → PlacesOfLargeDegree → FreeLinesZeroAndDoubleZero) ∧ (RowsStatement → WeightsZeroAndOne₂ → I4 → CurveDuality → FreeLinesZeroAndDoubleZero → PP) ∧ (WeightsZeroAndOne₂ → CompactMatrixGroupHoms → E1) ∧ (MarkingStatement → KernelDimension → TopDigitManyTranslates → E1 → DeepLayersGood) ∧
  (RowsStatement → RetractOfSurfaceGroup → ElementsSeenByOpenHoms → NZ') ∧ (WeightsZeroAndOne₂ → N5) ∧ (RowsStatement → WeightsZeroAndOne₂ → MarkingStatement → KernelDimension → PointwiseDichotomy → DeepLayersGood → BadLayerStatement) ∧ (MarkingStatement → KernelDimension → PP → NonabelianMapGeometricIff → MapOfEqualKernels) ∧ (MarkingStatement → KernelDimension → FormZerosStatement → PointwiseDichotomy → NZ' → N5 → BadLayerStatement → MapOfEqualKernels → AU' → N0) ∧ (N0 → CentralizerGeometricOfUnit) ∧ (LF → InducingIsomorphismUnique → GroupInvariantUnderConstantChange → UB') ∧ (N0 → GroupInvariantUnderConstantChange → UB' → CoreOverSubPadicClosure) ∧ (UB' → CoreOverSubPadicClosure → UnitInfiniteImageGeometric)
end ProPGrothendieck.HyperbolicCurves
