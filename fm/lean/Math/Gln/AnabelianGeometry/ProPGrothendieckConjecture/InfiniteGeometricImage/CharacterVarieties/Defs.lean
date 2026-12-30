import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CharacterVarieties.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.RootMultiplicityStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.SemilinearStatements

noncomputable section
namespace ProPGrothendieck.CharacterVariety
open Module AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.MultivariableSenOperator.Stmt
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open AbsoluteGrothendieck.IwasawaAlgebraModules (th)
open AbsoluteGrothendieck.SurfaceGroupFreeCover (cor IsCofinalOpenNormalTower IndexPCharacterChain)
open AbsoluteGrothendieck.UniformWeights (IsProPSurfaceQuotient)
open AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP (IsIndexPKernel)
open scoped MvPowerSeries.WithPiTopology Classical
section
variable (p : ℕ) [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] (U : Subgroup G)
abbrev IsOpenSubgroup₂ : Prop := IsOpen (U : Set G)
def kernelOfForms : Subgroup G := .closure {y ∈ U | ∀ l : G → ℤ_[p], IsZeroExtendedHom U l → l y = 0}
def fl (i : ℕ) : Subgroup G := (fun V => .closure {y ∈ V | ∀ l : G → ℤ_[p], IsZeroExtendedHom V l → (p : ℤ_[p]) ∣ l y})^[i] U
abbrev FloorIntersection : Subgroup G := ⨅ i, fl p U i
def RationalHomSpan : Submodule ℚ_[p] (G → ℚ_[p]) := .span _ {l | IsZeroExtendedHom U l}
variable {p}
def kz (f : G → ZMod p) : Subgroup G := .closure {y ∈ U | f y = 0}
def IsAbelianQuotientCoordinates {h : ℕ} (ab : G → Fin h → ℤ_[p]) : Prop := IsOpenSubgroup₂ U ∧ IsZeroExtendedHom U ab ∧ ∀ a, ∃ y ∈ U, ab y = a
def IsFullHomologyCoordinates {h : ℕ} (ab : G → Fin h → ℤ_[p]) : Prop := IsAbelianQuotientCoordinates U ab ∧ ∀ y ∈ U, ab y = 0 → y ∈ kernelOfForms p U
def HasNullProduct (l m : G → ℚ_[p]) : Prop := ∃ z : G → ℚ_[p], ContinuousOn z U ∧ (∀ y ∈ U, ∀ y' ∈ U, z (y * y') = z y + z y' + l y * m y') ∧ ∀ y ∈ FloorIntersection p U, z y = 0
def VanishesOnNullPairs (ρ : LinearMap.BilinForm ℚ_[p] (RationalHomSpan p U)) : Prop := ∀ l m : RationalHomSpan p U, HasNullProduct U l.1 m.1 → ρ l m = 0
variable (η : Subgroup G → G → G → ℚ_[p])
def IsIntegralAfterScaling (e : ℕ) : Prop := ∀ y z, ‖p ^ e * η U y z‖ ≤ 1
def IsExactScalingExponent (e : ℕ) : Prop := IsIntegralAfterScaling U η e ∧ ∀ l : G → ℤ_[p], IsZeroExtendedHom U l → ∃ y ∈ U, ∀ z, p ^ e * η U y z = l z
def IsLayerPairingFamily : Prop := ∀ U, IsOpenSubgroup₂ U → (∀ y, IsZeroExtendedHom U (η U y)) ∧ (∀ y z, η U y z = -η U z y) ∧ (∀ g, (∀ y, g * y * g⁻¹ ∈ U ↔ y ∈ U) → ∀ y z, η U (g * y * g⁻¹) (g * z * g⁻¹) = η U y z) ∧
  ∀ O ≤ U, IsOpenSubgroup₂ O → ∀ y ∈ O, ∀ z, (∀ g ∈ U, g⁻¹ * z * g ∈ O) → η U y z = cor U O (η O y) z
def IsPerfectPairingFamily : Prop := IsLayerPairingFamily η ∧ (∀ U, IsOpenSubgroup₂ U → (∀ l : G → ℤ_[p], IsZeroExtendedHom U l → ∃ y ∈ U, η U y = (↑) ∘ l) ∧ (∀ y ∈ U, η U y = 0 → y ∈ kernelOfForms p U) ∧ ∀ ρ, VanishesOnNullPairs U ρ → ∃ c, ∀ y ∈ U, ∀ l m, l.1 = η U y → ρ l m = c * m.1 y) ∧
  ∀ t : MulAut G, Continuous t → ∃ u : ℚ_[p], u ≠ 0 ∧ (t ∈ MulAut.conj.range → u = 1) ∧ ∀ U, IsOpenSubgroup₂ U → ∀ y z, η (U.map t.toMonoidHom) (t y) (t z) = u * η U y z
variable {h : ℕ} (ab : G → Fin h → ℤ_[p])
def IsTorsionPointWithKernel (ev : padicIntMvPowerSeries p h →+* ℂ_[p]) (O : Subgroup G) : Prop := Continuous ev ∧ IsOpenSubgroup₂ O ∧ ∀ y, y ∈ O ↔ y ∈ U ∧ ev (th p (ab y)) = 1
def fv (ev : padicIntMvPowerSeries p h →+* ℂ_[p]) (O : Subgroup G) (y z : G) : ℂ_[p] := ∑ᶠ q : U ⧸ O.subgroupOf U, ev (th p (ab q.out)) * algebraMap _ _ (η O y (q.out * z * q.out⁻¹))
def RepresentsPairingValue (g : padicIntMvPowerSeries p h) (y z : G) (f : padicIntMvPowerSeries p h) : Prop := ∀ ev O, IsTorsionPointWithKernel U ab ev O → ev f = ev g * fv U η ab ev O y z
def IsPairingDenominator (g : padicIntMvPowerSeries p h) : Prop := ∀ y ∈ U, ∀ z ∈ U, ab y = 0 → ab z = 0 → ∃ f, RepresentsPairingValue U η ab g y z f
variable (p G)
def RankLowerBounds : Prop := ∀ U : Subgroup G, IsOpenSubgroup₂ U → 4 ≤ b1 p U ∧ ∀ ψ : U →* ℂ_[p]ˣ, IsOpenSubgroup₂ ψ.ker → ψ ≠ 1 → (kernelOfForms p U).subgroupOf U ≤ ψ.ker → finrank ℂ_[p] (KernelCharacterEigenspace ψ) + 2 = b1 p U
def BilinearFormNondegenerate : Prop := ∀ U : Subgroup G, IsOpenSubgroup₂ U → ∀ ρ : LinearMap.BilinForm ℚ_[p] (RationalHomSpan p U), VanishesOnNullPairs U ρ → ρ ≠ 0 → (∀ l, ρ l = 0 → l = 0) ∧ ∀ ρ', VanishesOnNullPairs U ρ' → ∃ c : ℚ_[p], ρ' = c • ρ
def HasNoPeriodicClass : Prop := ∀ U : Subgroup G, IsOpenSubgroup₂ U → ∃ t : MulAut G, Continuous t ∧ U.map t.toMonoidHom = U ∧ ∀ y ∈ U, ∀ n ≠ 0, (t ^ (n : ℕ)) y * y⁻¹ ∈ kernelOfForms p U → y ∈ kernelOfForms p U
def HasSurfaceQuotientsOnLayers : Prop := ∀ V : Subgroup G, IsOpenSubgroup₂ V → ∃ g, IsProPSurfaceQuotient p V (FloorIntersection p V) g
end
structure SurfaceGroupQuotient (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] where
  Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p
  π : Y.Q →* G
  c : Continuous π
  s : Function.Surjective π
  I : Subgroup Y.Q → Y.Q → Y.Q → ℤ_[p]
  pa : SO.A.B.IsDualityPairingFamily I
  nz : ∃ (l m : G → ℤ_[p]) (z : _), IsZeroExtendedHom ⊤ l ∧ IsZeroExtendedHom ⊤ m ∧ I ⊤ z = l ∘ π ∧ m (π z) ≠ 0
  li : HasLinearBettiGrowth p G
section
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] (A : SurfaceGroupQuotient p G)
def SurfaceGroupQuotient.J (U : Subgroup A.Y.Q) (y z : A.Y.Q) : ℚ_[p] := if y ∈ U then A.I U y z else 0
def SurfaceGroupQuotient.IsInverseOfForm (η : Subgroup G → G → G → ℚ_[p]) : Prop := IsPerfectPairingFamily η ∧ ∀ U, IsOpenSubgroup₂ U → ∀ z ∈ U.comap A.π, ∀ l : G → ℤ_[p], A.I (U.comap A.π) z = l ∘ A.π → η U (A.π z) = (↑) ∘ l
def SurfaceGroupQuotient.IsFullGramMatrixOfRelations (U : Subgroup G) {h : ℕ} (ab : G → Fin h → ℤ_[p]) {J : Type} (y z : J → A.π.ker) (Γ : Matrix J J (padicIntMvPowerSeries p h)) : Prop := Nat.card J + b1 p U = b1 p (U.comap A.π) ∧ ∀ i j, RepresentsPairingValue (U.comap A.π) A.J (ab ∘ A.π) 1 (y i) (z j) (Γ i j)
end
def AA (T : ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G], SurfaceGroupQuotient p G → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] [MeasureValuedCocycles.Pf G] A, T p G A
def ForallProfiniteGroupData (T : ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G], Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] [MeasureValuedCocycles.Pf G] (t : Finset G), ProP p G → Dense (Subgroup.closure (t : Set G) : Set G) → T p G
def ForallSurfaceQuotientsWithInverseForm (T : ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G], SurfaceGroupQuotient p G → (Subgroup G → G → G → ℚ_[p]) → Prop) : Prop := AA fun p _ G _ _ A => ∀ η, A.IsInverseOfForm η → RankLowerBounds p G → T p G A η
def S1 : Prop := ForallGroupsWithAutomorphism fun p _ G _ _ => RankLowerBounds p G ∧ BilinearFormNondegenerate p G
def SurfaceQuotientWithoutPeriodicClass : Prop := ForallGroupsWithAutomorphism fun p _ G _ _ => Nonempty (SurfaceGroupQuotient p G) ∧ HasNoPeriodicClass p G
def FloorBettiBounds : Prop := ForallProfiniteGroupData fun p _ G _ _ => (∃ d, ∀ U : Subgroup G, IsOpenSubgroup₂ U → b1 p U ≤ d * U.index) ∧ ∀ U : Subgroup G, IsOpenSubgroup₂ U → (∃ ab : G → Fin (b1 p U) → ℤ_[p], IsFullHomologyCoordinates U ab) ∧ (∀ h (ab : G → Fin h → ℤ_[p]), IsFullHomologyCoordinates U ab → h = b1 p U) ∧ finrank ℚ_[p] (RationalHomSpan p U) = b1 p U ∧
  FiniteDimensional ℚ_[p] (RationalHomSpan p U) ∧ IsCofinalOpenNormalTower ((FloorIntersection p U).subgroupOf U) (fun i => (fl p U i).subgroupOf U) ∧ (∀ i, IsOpenSubgroup₂ (fl p U i) ∧ fl p U i ≤ U ∧ IndexPCharacterChain p ((fl p U (i + 1)).subgroupOf U) ⊤ ((fl p U i).subgroupOf U) ∧
    ∀ t : MulAut G, Continuous t → (fl p U i).map t.toMonoidHom = fl p (U.map t.toMonoidHom) i) ∧ ∀ O : Subgroup G, IsOpenSubgroup₂ O → (FloorIntersection p U ≤ O → FloorIntersection p U ≤ FloorIntersection p O ⊓ kernelOfForms p O) ∧ (O ≤ U → FloorIntersection p O ≤ FloorIntersection p U ∧ b1 p U ≤ b1 p O)
def RanksOnAbelianCoverings : Prop := ForallProfiniteGroupData fun p _ G _ _ => ∀ U : Subgroup G, IsOpenSubgroup₂ U → (∀ O ≤ U, IsOpenSubgroup₂ O → ⁅U, U⁆ ≤ O → ∃ S : Finset (U →* ℂ_[p]ˣ), S.card = O.relIndex U ∧ (∀ ψ, ψ ∈ S ↔ O.subgroupOf U ≤ ψ.ker) ∧ b1 p O = ∑ ψ ∈ S, finrank ℂ_[p] (KernelCharacterEigenspace ψ)) ∧
  (∀ ψ : U →* ℂ_[p]ˣ, IsOpenSubgroup₂ ψ.ker → FiniteDimensional ℂ_[p] (KernelCharacterEigenspace ψ)) ∧ ∀ α β : G → ZMod p, IsZeroExtendedHom U α → IsZeroExtendedHom U β → LinearIndependent (ZMod p) ![α, β] → b1 p (kz U α ⊓ kz U β) + p * b1 p U = b1 p (kz U α) + ∑ i : ZMod p, b1 p (kz U (β + i • α))
def LayerPairingsAndInverseForm : Prop := AA fun p _ G _ _ A => IsLayerPairingFamily A.J ∧ (BilinearFormNondegenerate p G → ∃ η, A.IsInverseOfForm η)
def IntegralPairingsAreMeasures : Prop := ForallProfiniteGroupData fun p _ G _ _ => ∀ (U : Subgroup G) η h (ab : G → Fin h → ℤ_[p]), IsAbelianQuotientCoordinates U ab → (IsLayerPairingFamily η → (∀ O, IsIntegralAfterScaling O η 0) → IsPairingDenominator U η ab 1) ∧ (∀ f, (∀ ev O, IsTorsionPointWithKernel U ab ev O → ev f = 0) → f = 0) ∧
  ∀ ev : padicIntMvPowerSeries p h →+* ℂ_[p], Continuous ev → ((∃ O, IsTorsionPointWithKernel U ab ev O) ↔ ∃ n : ℕ, ∀ i, (1 + ev (.X i)) ^ p ^ n = 1)
def PairingValueAtPoint : Prop := ForallSurfaceQuotientsWithInverseForm fun p _ G _ _ A η => ∀ (U : Subgroup G) h (ab : G → Fin h → ℤ_[p]) ev O b, IsAbelianQuotientCoordinates U ab → IsTorsionPointWithKernel U ab ev O → b = fv (U.comap A.π) A.J (ab ∘ A.π) ev (O.comap A.π) → b1 p U ≤ b1 p (U.comap A.π) ∧ ∀ (J : Type) [Fintype J],
  Nat.card J + b1 p U = b1 p (U.comap A.π) → (∃ y z : J → A.π.ker, (Matrix.of fun i j => b (y i) (z j)).det ≠ 0) ∧ ∀ (y z : J → A.π.ker) (C : Matrix J J ℂ_[p]), C * (Matrix.of fun i j => b (y i) (z j)) = 1 → ∀ k ∈ O.comap A.π, ∀ k' ∈ O.comap A.π,
    fv U η ab ev O (A.π k) (A.π k') = b k k' - ∑ i, ∑ j, b k (z j) * C j i * b (y i) k'
def PointwiseDenominatorBound : Prop := ForallSurfaceQuotientsWithInverseForm fun p _ G _ _ A η => ∀ (U : Subgroup G) h (ab : G → Fin h → ℤ_[p]), IsAbelianQuotientCoordinates U ab → (∀ ev O, IsTorsionPointWithKernel U ab ev O → ∃ g, IsPairingDenominator U η ab g ∧ ev g ≠ 0) ∧ (∀ g a y z f, a ≠ 0 → y ∈ U → z ∈ U → ab y = 0 → ab z = 0 → RepresentsPairingValue U η ab (a * g) y z (a * f) → RepresentsPairingValue U η ab g y z f) ∧
  ∀ (J : Type) [Fintype J] (y z : J → _) (Γ C : Matrix J J (padicIntMvPowerSeries p h)) g, A.IsFullGramMatrixOfRelations U ab y z Γ → g ≠ 0 → C * Γ = g • (1 : Matrix J J (padicIntMvPowerSeries p h)) → IsPairingDenominator U η ab g
def GramMatrixGoingUp : Prop := ForallSurfaceQuotientsWithInverseForm fun p _ G _ _ A _ => ∀ V : Subgroup G, IsOpenSubgroup₂ V → ∃ (n c : ℕ) (y z : Fin n → A.π.ker), ∀ i h (ab : G → Fin h → ℤ_[p]) (J : Type) [Fintype J] (t : J → A.Y.Q), IsFullHomologyCoordinates (fl p V i) ab → (∀ j, A.π (t j) ∈ V) →
  (∀ v ∈ V, ∃! j, (A.π (t j))⁻¹ * v ∈ fl p V i) → ∃ (Γ : _) (v : ℕ) (u : _), A.IsFullGramMatrixOfRelations (fl p V i) ab (fun j : J × Fin n => MulAut.conjNormal (t j.1) (y j.2)) (fun j => MulAut.conjNormal (t j.1) (z j.2)) Γ ∧
    Γ.det = p ^ v * u ∧ ¬ (p : padicIntMvPowerSeries p h) ∣ u ∧ v ≤ c * Nat.card J
def UniformDenominatorOnFloors : Prop := ForallSurfaceQuotientsWithInverseForm fun p _ G _ _ _ η => ∀ V : Subgroup G, IsOpenSubgroup₂ V → ∃ c : ℕ, ∀ i h (ab : G → Fin h → ℤ_[p]), IsFullHomologyCoordinates (fl p V i) ab → ∃ a, ¬ (p : padicIntMvPowerSeries p h) ∣ a ∧ IsPairingDenominator (fl p V i) η ab (p ^ c * a)
def StableDivisorWithoutTorsionPoints : Prop := ∀ (p : ℕ) [Fact p.Prime] (h : ℕ), UniqueFactorizationMonoid (padicIntMvPowerSeries p h) ∧ Prime (p : padicIntMvPowerSeries p h) ∧ ∀ g : (Fin h → ℤ_[p]) ≃ₗ[ℤ_[p]] (Fin h → ℤ_[p]), ∃ σ : padicIntMvPowerSeries p h ≃+* padicIntMvPowerSeries p h, Continuous σ ∧ (∀ a, σ (th p a) = th p (g a)) ∧
  ((∀ a, ∀ n ≠ 0, g^[n] a = a → a = 0) → ∀ f, Associated (σ f) f → (∀ ev : padicIntMvPowerSeries p h →+* ℂ_[p], Continuous ev → (∃ n : ℕ, ∀ i, (1 + ev (.X i)) ^ p ^ n = 1) → ev f ≠ 0) → ∃ v : ℕ, Associated f (p ^ v))
def DenominatorReduction : Prop := ForallSurfaceQuotientsWithInverseForm fun p _ G _ _ _ η => HasNoPeriodicClass p G → ∀ (U : Subgroup G) h (ab : G → Fin h → ℤ_[p]) (c : ℕ) a, IsFullHomologyCoordinates U ab → ¬ (p : padicIntMvPowerSeries p h) ∣ a → IsPairingDenominator U η ab (p ^ c * a) → IsPairingDenominator U η ab (p ^ c)
def OneVariableIntegrality : Prop := ForallSurfaceQuotientsWithInverseForm fun p _ G _ _ _ η => ∀ (U : Subgroup G) h (ab : G → Fin h → ℤ_[p]) (c : ℕ), IsFullHomologyCoordinates U ab → IsPairingDenominator U η ab (p ^ c) → IsIntegralAfterScaling U η c
def AT' (T : ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] (_ _ : Subgroup G), (ℕ → Subgroup G) → Prop) : Prop := ForallSurfaceQuotientsWithInverseForm fun p _ G _ _ _ η => ∀ (V K : Subgroup G) (W : ℕ → Subgroup G) e, IsOpenSubgroup₂ V →
  IsCofinalOpenNormalTower (K.subgroupOf V) (fun i => (W i).subgroupOf V) → (∀ i, W i ≤ V ∧ K ≤ FloorIntersection p (W i) ∧ IsIntegralAfterScaling (W i) η e ∧ ¬ p ∣ b1 p (W (i + 1))) → T p G V K W
open AbsoluteGrothendieck.SurfaceGroupFreeCover in
def FX : Prop := AT' fun p _ G _ _ V K W => ∀ (Φ : Type) [Group Φ] [TopologicalSpace Φ] [MeasureValuedCocycles.Pf Φ] (φ : Φ →* G), ProP p Φ → IsFreeProP p (⊤ : Subgroup Φ) → Continuous φ → φ.range = V → ∃ β : ℕ → Φ → ℤ_[p],
  Fam (K.comap φ) (fun i => (W i).comap φ) β ∧ Fix (K.comap φ) (fun i => (W i).comap φ) β ∧ ∀ r ∈ K.comap φ, ∀ (l m : G → ℤ_[p]) (z : Φ → ℤ_[p]), (∀ l : Φ → ℤ_[p], IsHom p ⊤ l → l r = 0) → IsZeroExtendedHom V l → IsZeroExtendedHom V m → Continuous z →
    (∀ y y', z (y * y') = z y + z y' + l (φ y) * m (φ y')) → z r ≠ 0 → β 0 r ≠ 0
def F4 : Prop := AT' fun p _ _ _ _ V K W => (∃ i g, 1 ≤ g ∧ IsProPSurfaceQuotient p (W i) K g) ∧ ((∀ i, IndexPCharacterChain p ((W (i + 1)).subgroupOf V) ⊤ ((W i).subgroupOf V)) → ∃ g, IsProPSurfaceQuotient p V K g)
def S4 : Prop := ForallSurfaceQuotientsWithInverseForm fun p _ G _ _ _ _ => HasNoPeriodicClass p G → HasSurfaceQuotientsOnLayers p G
def ForallLayeredSurfaceQuotients (T : ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G], (Subgroup G → ℕ) → Prop) : Prop := ForallSurfaceQuotientsWithInverseForm fun p _ G _ _ _ η => HasSurfaceQuotientsOnLayers p G → ∀ e : Subgroup G → ℕ, (∀ U, IsOpenSubgroup₂ U → IsExactScalingExponent U η (e U)) → T p G e
def E0 : Prop := ForallSurfaceQuotientsWithInverseForm fun p _ G _ _ _ η => ∀ (V K : Subgroup G) g, IsOpenSubgroup₂ V → K ≤ FloorIntersection p V → IsProPSurfaceQuotient p V K g → (∃ e, IsExactScalingExponent V η e) ∧ 2 * g = b1 p V ∧ ∀ O ≤ V, IsOpenSubgroup₂ O → K ≤ FloorIntersection p O → b1 p O - 2 = O.relIndex V * (b1 p V - 2)
def ExponentAtIndexP : Prop := ForallLayeredSurfaceQuotients fun p _ G _ _ e => ∀ V W : Subgroup G, IsOpenSubgroup₂ V → IsIndexPKernel p V W → (e W = e V ∨ e W = e V + 1) ∧ (b1 p W = b1 p V → e W ≠ e V) ∧ (kernelOfForms p V ≤ W → e W = e V) ∧ (e W = e V → ¬ kernelOfForms p V ≤ W → p * b1 p V ≤ b1 p W) ∧
  (e W ≠ e V ↔ ∀ l : G → ℤ_[p], IsZeroExtendedHom W l → ∀ y ∈ W, (p : ℤ_[p]) ∣ cor V W l y) ∧ ∀ g, e (V.map (MulAut.conj g).toMonoidHom) = e V
def IndexPPowerInFloorIntersection : Prop := ForallLayeredSurfaceQuotients fun p _ G _ _ _ => ∀ V W : Subgroup G, IsOpenSubgroup₂ V → IsIndexPKernel p V W → ¬ kernelOfForms p V ≤ W → ∃ x ∈ V, x ∉ W ∧ x ^ p ∈ FloorIntersection p W
def ExponentJumpBettiEq : Prop := ForallLayeredSurfaceQuotients fun p _ G _ _ e => ∀ V W : Subgroup G, IsOpenSubgroup₂ V → IsIndexPKernel p V W → e W ≠ e V → b1 p W = b1 p V
def ExponentMonotone : Prop := ForallLayeredSurfaceQuotients fun p _ G _ _ e => ∀ U W : Subgroup G, IsOpenSubgroup₂ W → W ≤ U → e U ≤ e W ∧ (FloorIntersection p U ≤ W → e W = e U) ∧ ∀ W' ≤ U, IsOpenSubgroup₂ W' → e W = e U → e W' = e U → e (W ⊓ W') = e U
def K1 : Prop := ForallLayeredSurfaceQuotients fun p _ G _ _ e => ∃ V : Subgroup G, IsOpenSubgroup₂ V ∧ V.Normal ∧ ∀ O ≤ V, IsOpenSubgroup₂ O → e O = e V → FloorIntersection p V ≤ O
def K2 : Prop := ForallLayeredSurfaceQuotients fun p _ G _ _ e => ∀ V : Subgroup G, IsOpenSubgroup₂ V → V.Normal → (∀ O ≤ V, IsOpenSubgroup₂ O → e O = e V → FloorIntersection p V ≤ O) → Finite (FloorIntersection p V)
def CharacterVarietyImplications : Prop := FloorBettiBounds → RanksOnAbelianCoverings → LayerPairingsAndInverseForm ∧ (LayerPairingsAndInverseForm → IntegralPairingsAreMeasures → PairingValueAtPoint ∧ (PairingValueAtPoint → PointwiseDenominatorBound ∧ GramMatrixGoingUp ∧ (PointwiseDenominatorBound → OneVariableIntegrality ∧ (StableDivisorWithoutTorsionPoints → (GramMatrixGoingUp → UniformDenominatorOnFloors) ∧ DenominatorReduction)))) ∧ FX ∧ (FX → F4) ∧ (UniformDenominatorOnFloors → DenominatorReduction → OneVariableIntegrality → F4 → S4) ∧ E0 ∧
  (E0 → ExponentAtIndexP ∧ (ExponentAtIndexP → IndexPPowerInFloorIntersection ∧ (IndexPPowerInFloorIntersection → ExponentJumpBettiEq) ∧ (ExponentJumpBettiEq → ExponentMonotone ∧ (ExponentMonotone → (F4 → K1) ∧ K2)))) ∧ (SurfaceQuotientWithoutPeriodicClass → S1 → LayerPairingsAndInverseForm → S4 → E0 → IndexPPowerInFloorIntersection → K1 → K2 → G1)
end ProPGrothendieck.CharacterVariety
