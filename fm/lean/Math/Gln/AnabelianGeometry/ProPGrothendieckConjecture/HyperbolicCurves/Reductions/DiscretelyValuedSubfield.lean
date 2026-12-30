import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.ConditionalStatements

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Polynomial
open scoped Pointwise
def IsDiscretelyValuedFullResidue {p : ℕ} [Fact p.Prime] (K : Subfield (Qb p)) (ϖ : Qb p) : Prop := ϖ ∈ K ∧ (p : ℝ)⁻¹ < ‖ϖ‖ ∧ ‖ϖ‖ < 1 ∧ (∀ a ∈ K, ‖a‖ < 1 → ‖a‖ ≤ ‖ϖ‖) ∧ (∀ a : Qb p, ‖a‖ ≤ 1 → ∃ b ∈ K, ‖a - b‖ < 1) ∧ ∀ a : Qb p, a ^ p = 1 → a ∈ K
def ST : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Subfield (Qb p)) ϖ (g : (Qb p)[X]) (T : Finset (Qb p)), p ≠ 2 → IsDiscretelyValuedFullResidue K ϖ → (∀ i, g.coeff i ∈ K ∧ ‖(g - 1).coeff i‖ < 1) → g.coeff 0 = 1 →
  (∀ z ∈ K, ‖z‖ ≤ 1 → ∃ c ∈ T, ∃ a ∈ K, ‖g.eval z - c * a ^ p‖ * p ^ 2 ≤ 1) → ∃ h : (Qb p)[X], h.coeff 0 = 1 ∧ ∀ z, ‖z‖ ≤ ‖ϖ‖ → ‖g.eval z * h.eval z ^ p - 1‖ ^ (p - 1) * p ^ p < 1
namespace Cu
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Q : Type} [Group Q] [TopologicalSpace Q] (A : Cu X Q) (O : Subgroup Q) (Γ : Subgroup X.Au)
def Kf : Subfield (Qb p) := Subfield.closure {a | ∀ s ∈ Γ, X.res s a = a}
def IsLayerInertiaGroup : Prop := (∃ S : Set X.Ω, S.Finite ∧ Γ = X.PointwiseFixingSubgroup S ⊓ (padicInertiaSubgroup p).comap X.res) ∧ (Γ ⊓ X.PointwiseFixingSubgroup X.ConstantField₃ : Subgroup _) = A.LayerAutomorphismSet O ∧ (∃ ϖ, IsDiscretelyValuedFullResidue (Kf Γ) ϖ) ∧ A.B ⊆ Kf Γ ∧ ∀ s ∈ Γ, s A.t = A.t ∧
  ∃ κ, A.IsCompatibleAutomorphismPair s κ ∧ ∀ u ∈ O, κ u ∈ O ∧ ∃ v ∈ O, ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair (p := p) O 1 l → l (κ u) = l u + p * l v
def IsOrbitStablePlace (V : A.P) : Prop := ∀ s ∈ Γ, ∃ g ∈ A.LayerAutomorphismSet O, s • V.1 = g • V.1
def DivisorClassKillsWeightOne {n : ℕ} (c : Fin n → ℤ) (V : Fin n → A.P) : Prop := ∃ h ∈ O, ∀ s ∈ Γ, ∀ κ (g : Fin n → X.Au) l, A.IsCompatibleAutomorphismPair s κ → (∀ i, g i ∈ A.LayerAutomorphismSet O ∧ s • (V i).1 = g i • (V i).1) → A.HasWeight₂ O 1 l →
  ∑ i, c i * l (A.π (g i)) = l (κ h) - l h
def LayerPlaceCondition (V : A.P) (ρ : Qb p) (b : X.Ω) : Prop := IsSheetOverDisc X A.t A.B (A.LayerAutomorphismSet O) V ρ b
def IsNearbyPlace (V : A.P) (ρ : Qb p) (b : X.Ω) (W : A.P) : Prop := W.1 ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X A.t V ρ b
def I6 {m : ℕ} (V : Fin m → A.P) : Prop := ∀ (j : Fin m) (i : Fin 3 → Fin m), j ∉ Set.range i → ∃ G, A.Lw O G ∧ X.ev (V j) G ≠ 0 ∧ ∀ k, X.ev (V (i k)) G = 0
def IsZeroSetRepresentatives (G : X.Ω) {m : ℕ} (V : Fin m → A.P) : Prop := A.Gd O G ∧ (∀ i j, A.AreConjugatePlaces₂ O (V i) (V j) → i = j) ∧ ∀ W : A.P, X.ev W G = 0 ↔ ∃ i, A.AreConjugatePlaces₂ O (V i) W
def S9 (R : ∀ m, (Fin m → A.P) → Prop) : Prop := ∀ n (G : Fin n → X.Ω) (T : Finset ℂ_[p]), ∀ S ∈ A.𝓩, (∀ f, A.Lw O f ↔ f ∈ Submodule.span (Qb p) (Set.range G)) → ∃ (a : Fin n → Qb p) (m : ℕ) (V : Fin m → A.P),
  LinearIndependent (IntermediateField.adjoin ℚ_[p] (T : Set ℂ_[p])) (fun i => (a i : ℂ_[p])) ∧ A.IsZeroSetRepresentatives O (∑ i, a i • G i) V ∧ (∀ i, V i ∈ S) ∧ R m V
end Cu
def AO' (T : ∀ (p : ℕ) [Fact p.Prime] (X : ClosedCurveField p) (Q : Type) [Group Q] [TopologicalSpace Q], Cu X Q → Subgroup Q → Prop) : Prop := AC' fun p _ X Q _ _ A => ∀ O : OpenNormalSubgroup Q, A.IsProPGroupOfCurve₂ → T p X Q A O.toSubgroup
def ExistsFixingSubPadicGaloisSubgroup : Prop := AO' fun _ _ X _ _ _ A O => ∀ S ⊆ A.LayerFunctionSet O, ∀ m (V : Fin m → A.P), S.Finite → ∃ Γ ≤ X.PointwiseFixingSubgroup S, A.IsLayerInertiaGroup O Γ ∧ ∀ i, A.IsOrbitStablePlace O Γ (V i)
def AS' (T : ∀ (p : ℕ) [Fact p.Prime] (X : ClosedCurveField p) (Q : Type) [Group Q] [TopologicalSpace Q] (A : Cu X Q), Subgroup Q → Subgroup X.Au → A.P → Qb p → X.Ω → Prop) : Prop :=
  AC' fun p _ X Q _ _ A => ∀ (N : OpenSubgroup Q) (Δ : Subgroup X.Au) (V : A.P) ρ b, A.LayerPlaceCondition N.toSubgroup V ρ b →
    (∀ s ∈ Δ, s A.t = A.t ∧ s • V.1 = V.1 ∧ X.res s ρ = ρ ∧ ∀ g ∈ A.LayerAutomorphismSet N.toSubgroup, s * g * s⁻¹ ∈ A.LayerAutomorphismSet N.toSubgroup) → T p X Q A N.toSubgroup Δ V ρ b
def S0 : Prop := AS' fun _ _ X Q _ _ A N Δ V ρ b => (∃ b', A.LayerPlaceCondition N V ρ b' ∧ ∀ s ∈ Δ, s b' = b') ∧ (∀ b', A.LayerPlaceCondition N V ρ b' → PadicSimpsonCocycles.SheetPlacesOverDisc X A.t V ρ b' = PadicSimpsonCocycles.SheetPlacesOverDisc X A.t V ρ b) ∧
  (∀ (N' : OpenSubgroup Q) b', A.LayerPlaceCondition N'.toSubgroup V ρ b' → A.LayerPlaceCondition (N ⊓ N'.toSubgroup) V ρ (b * b')) ∧
  ∀ f ∈ A.LayerFunctionSet N, ∀ (r : Qb _) (M : ℝ), r ≠ 0 → ‖r‖ ≤ ‖ρ‖ → (∀ W, A.IsNearbyPlace V r b W → f ∈ W.1 ∧ (‖X.ev W A.t - X.ev V A.t‖ = ‖r‖ → ‖X.ev W f‖ ≤ M)) → ∀ W, A.IsNearbyPlace V r b W → ‖X.ev W f‖ ≤ M
def S1' : Prop := AS' fun p _ X Q _ _ A N Δ V ρ b => ∀ χ : Q → Qb p, IsLocallyConstant χ → (∀ u ∈ N, χ u ^ p = 1 ∧ ∀ v ∈ N, χ (u * v) = χ u * χ v) →
  (∀ s ∈ Δ, ∀ g ∈ A.LayerAutomorphismSet N, χ (A.π (s * g * s⁻¹)) = X.res s (χ (A.π g))) → ∃ y, (∀ g ∈ A.LayerAutomorphismSet N, g y = X.c (χ (A.π g)) * y) ∧ (∀ s ∈ Δ, s y = y) ∧ X.ev V y = 1 ∧
    (∀ W ∈ X.PP A.t (Metric.closedBall (X.ev V A.t) ‖ρ‖), y ∈ W) ∧ ∀ W, A.IsNearbyPlace V ρ b W → ‖X.ev W y‖ = 1
def S2' : Prop := AS' fun p _ X _ _ _ A N Δ V ρ b => ∀ f ∈ A.LayerFunctionSet N, ∀ ε > 0, (∀ s ∈ Δ, s f = f) → (∀ W ∈ X.PP A.t (Metric.closedBall (X.ev V A.t) ‖ρ‖), f ∈ W) →
  ∃ g : (Qb p)[X], (∀ i, g.coeff i ∈ Cu.Kf Δ) ∧ g.coeff 0 = X.ev V f ∧ ∀ W, A.IsNearbyPlace V ρ b W → ‖X.ev W f - g.eval ((X.ev W A.t - X.ev V A.t) / ρ)‖ ≤ ε
def S3 : Prop := AS' fun p _ X Q _ _ A N _ V ρ b => ∀ (N' : Subgroup Q) y, (∀ g, g ∈ A.LayerAutomorphismSet N' ↔ g ∈ A.LayerAutomorphismSet N ∧ g y = y) → y ^ p ∈ A.LayerFunctionSet N → X.ev V y = 1 → (∀ W ∈ X.PP A.t (Metric.closedBall (X.ev V A.t) ‖ρ‖), y ∈ W) →
  (∀ W, A.IsNearbyPlace V ρ b W → ‖X.ev W y ^ p - 1‖ ^ (p - 1) * p ^ p < 1) → ∃ b', A.LayerPlaceCondition N' V ρ b'
def VanishingOfVanishingNearOne : Prop := AO' fun _ _ X _ _ _ A O => ∀ Γ, A.IsLayerInertiaGroup O Γ → ∀ n (c : Fin n → ℤ) V (S : Set X.Ω), S.Finite → ∑ i, c i = 0 → (∀ i, A.IsOrbitStablePlace O Γ (V i)) → A.DivisorClassKillsWeightOne O (Γ ⊓ X.PointwiseFixingSubgroup S) c V → A.DivisorClassKillsWeightOne O Γ c V
def K0 : Prop := AO' fun _ _ _ _ _ _ A O => ∀ Γ V ρ b, A.IsLayerInertiaGroup O Γ → A.HasRank₂ O 1 → A.IsOrbitStablePlace O Γ V → A.LayerPlaceCondition O V ρ b → ∃ W, A.IsNearbyPlace V ρ b W ∧ A.IsOrbitStablePlace O Γ W ∧ ¬ A.DivisorClassKillsWeightOne O Γ ![1, -1] ![V, W]
def NonvanishingIsOpen : Prop := AO' fun _ _ _ _ _ _ A O => ∀ Γ n (c : Fin n → ℤ) (V : Fin n → A.P), A.IsLayerInertiaGroup O Γ → ∑ i, c i = 0 → (∀ i, A.IsOrbitStablePlace O Γ (V i)) → ¬ A.DivisorClassKillsWeightOne O Γ c V →
  ∃ ε > 0, ∀ ρ (b : Fin n → _) (W : Fin n → A.P), ‖ρ‖ ≤ ε → (∀ i, A.LayerPlaceCondition O (V i) ρ (b i) ∧ A.IsNearbyPlace (V i) ρ (b i) (W i) ∧ A.IsOrbitStablePlace O Γ (W i)) → ¬ A.DivisorClassKillsWeightOne O Γ c W
def SimpleZerosMoveContinuously : Prop := AO' fun p _ X _ _ _ A O => ∀ G H m (V : Fin m → A.P) ρ (b : Fin m → X.Ω), A.IsZeroSetRepresentatives O G V → A.Lw O H → (∀ i, A.LayerPlaceCondition O (V i) ρ (b i)) →
  ∃ δ > 0, ∀ a : Qb p, ‖a‖ ≤ δ → ∃ W : Fin m → A.P, A.IsZeroSetRepresentatives O (G + a • H) W ∧ ∀ i, A.IsNearbyPlace (V i) ρ (b i) (W i)
def G0 : Prop := AO' fun _ _ X _ _ _ A O => (∀ V, ∃ G, A.Lw O G ∧ A.IsRegularAtPlace O G V) → (∀ V : A.P, ∃ G, A.Lw O G ∧ X.ev V G ≠ 0) → A.S9 O fun _ _ => True
def AdditionalZeroCondition : Prop := AO' fun p _ X _ _ _ A O => ∀ Γ G m (V : Fin m → A.P) (i : Fin 4 → Fin m), A.I6 O V → A.IsLayerInertiaGroup O Γ → (∀ s ∈ Γ, s G = G) → A.IsZeroSetRepresentatives O G V → (∀ j, A.IsOrbitStablePlace O Γ (V j)) → ¬ (i 0 = i 1 ∧ i 2 = i 3 ∨ i 0 = i 2 ∧ i 1 = i 3) →
  ∃ H, A.Lw O H ∧ ∀ ε > 0, ∃ (a ρ : Qb p) (b : Fin m → X.Ω) (W : Fin m → A.P), ‖a‖ ≤ ε ∧ ‖ρ‖ ≤ ε ∧ (∀ s ∈ Γ, s (G + a • H) = G + a • H) ∧ A.IsZeroSetRepresentatives O (G + a • H) W ∧
    (∀ j, A.LayerPlaceCondition O (V j) ρ (b j) ∧ A.IsNearbyPlace (V j) ρ (b j) (W j) ∧ A.IsOrbitStablePlace O Γ (W j)) ∧ ¬ A.DivisorClassKillsWeightOne O Γ ![1, -1, -1, 1] (W ∘ i)
def IndependenceIsOpen : Prop := AO' fun _ _ X _ _ _ A O => ∀ m (V : Fin m → A.P), A.I6 O V → ∃ ε > 0, ∀ ρ (b : Fin m → X.Ω) (W : Fin m → A.P), ‖ρ‖ ≤ ε → (∀ j, A.LayerPlaceCondition O (V j) ρ (b j) ∧ A.IsNearbyPlace (V j) ρ (b j) (W j)) → A.I6 O W
def GeneratorsAndCharacterOnLine : Prop := AO' fun p _ _ Q _ _ A O => (∃ (n : ℕ) (x : Fin n → Q), (∀ i, x i ∈ O) ∧ (∀ a : Fin n → ℤ_[p], ∃ u ∈ O, ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair O 1 l → l u = ∑ i, zC p (a i) * l (x i)) ∧
    ∀ u ∈ O, ∃ a : Fin n → ℤ_[p], ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair O 1 l → l u = ∑ i, zC p (a i) * l (x i)) ∧ ∀ l n z (ψ : CharacterSpace₂ p O), IsBoundedHom O l → IsExponentialOnLine l n z ψ → A.bz ψ.1 (ψ.1 - 1) = z • A.bz 1 l
def LKg : Prop := AO' fun _ _ _ _ _ _ A O => (A.S9 O fun _ V => A.I6 O V) → CurveLayerCondition A O
def OfK : Prop := (RestrictionCompositionFormRules ∧ OrderOfZeroOfForms ∧ GaloisActionAndLayers ∧ WeightsZeroAndOne₂ ∧ GeneratorsAndCharacterOnLine) → ExistsFixingSubPadicGaloisSubgroup ∧ S0 ∧ VanishingOfVanishingNearOne ∧ G0 ∧ (S0 → S1' ∧ S2' ∧ S3 ∧ NonvanishingIsOpen ∧ SimpleZerosMoveContinuously ∧ IndependenceIsOpen) ∧ (ST → S0 → S1' → S2' → S3 → K0) ∧ (S0 → K0 → SimpleZerosMoveContinuously → AdditionalZeroCondition) ∧
  (BB → ExistsFixingSubPadicGaloisSubgroup → VanishingOfVanishingNearOne → NonvanishingIsOpen → IndependenceIsOpen → AdditionalZeroCondition → LKg) ∧ (I4 → G0 → LKg → DeepLayersSatisfyLayerCondition)
end ProPGrothendieck.HyperbolicCurves
