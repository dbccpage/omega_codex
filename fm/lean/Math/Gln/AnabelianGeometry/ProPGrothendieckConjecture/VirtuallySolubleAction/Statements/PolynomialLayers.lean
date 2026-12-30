import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.FiniteOrderCharacters
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.KoszulCocycle

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions MvPowerSeries ProPGrothendieck.IR
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped MvPowerSeries.WithPiTopology Classical
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] (K : Subgroup (MulAut Q)) (e f : MulAut Q →₀ ℂ_[p])
def IsPolynomialAlongLayer (φ : Q → ℂ_[p]) : Prop := Continuous φ ∧ ∃ N c, IsOpenCharacteristicSubgroup N ∧ ∀ l : List Q, l.length = c → (∀ y ∈ l, y ∈ N) → SurfaceGroupOuterActions.IteratedDifference₂ l φ = 0
def br (A B : (Q → ℂ_[p]) → Q → ℂ_[p]) (φ : Q → ℂ_[p]) : Q → ℂ_[p] := A (B φ) - B (A φ)
def S3 : Prop := ∀ S : Finset (Q → ℂ_[p]), (∀ φ ∈ S, IsPolynomialAlongLayer φ) → ∃ a b : MulAut Q →₀ ℂ_[p], (∀ k ∈ a.support ∪ b.support, k ∈ K) ∧ ∀ φ ∈ S,
  br (br (lw e) (lw f)) (lw e) φ = 2 • lw e φ + lw a φ ∧ br (br (lw e) (lw f)) (lw f) φ = -(2 • lw f φ) + lw b φ
variable {U : Subgroup Q} (ψ : U →* ℂ_[p])
def ix : ℂ_[p] := LinearMap.trace _ _ ((Classical.epsilon fun A : Module.End ℂ_[p] (ContinuousTwistedCocycles ψ) => ∀ c y, (A c).1 y = br (lw e) (lw f) (Function.extend (↑) c.1 0) y.1) ^ 2)
def PreservesCharacter : Prop := ∀ k ∈ K, ∀ y : U, ∃ z : U, z = k y ∧ ψ z = ψ y
def IsUnipotentOnCocycles : Prop := ∀ k ∈ K, ∀ k' : U → U, (∀ y, (k' y : Q) = k y) → ∀ c ∈ ContinuousTwistedCocycles ψ, ∃ n, (fun d => d ∘ k' - d)^[n] c = 0
def dr (d : ℕ) : Subgroup (MulAut Q) := (derivedSeries K d).map K.subtype
variable (p U) in
def HomologyTrivialStabilizer : Subgroup (MulAut Q) := K ⊓ Subgroup.closure {k | (∀ y, k y ∈ U ↔ y ∈ U) ∧ ∀ l : Q → ℂ_[p], IsZeroExtendedHom U l → l ∘ k = l}
def IsVirtuallySolubleOn (W : Set (Q → ℂ_[p])) : Prop := ∃ K' ≤ K, ∃ d, K'.relIndex K ≠ 0 ∧ ∀ k ∈ dr K' d, ∀ l ∈ W, l ∘ k = l
end
def ForAllFrattiniTrivialCompactGroups (T : ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q], Subgroup (MulAut Q) → Prop) : Prop := IR.ForallSurfaceGroupAutomorphisms fun p _ Q _ _ _ _ =>
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] (κ : E →* MulAut Q), (Continuous fun z : E × Q => κ z.1 z.2) → (∀ g, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (κ g)) → T p Q κ.range
def ForAllGroupRingPairs (T : ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] (_ : Subgroup (MulAut Q)) (_ _ : MulAut Q →₀ ℂ_[p]), Subgroup Q → Prop) : Prop :=
  ForAllFrattiniTrivialCompactGroups fun p _ Q _ _ _ G => ∀ e f (U : Subgroup Q), (∀ k ∈ e.support ∪ f.support, k ∈ G) → IsOpen (U : Set Q) → T p Q G e f U
def ForAllTriangularTriples (T : ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] (_ _ : MulAut Q →₀ ℂ_[p]) (U : Subgroup Q), Set U → (U →* ℂ_[p]) → (Q → ℂ_[p]) → Prop) : Prop :=
  ForAllGroupRingPairs fun p _ Q _ _ _ G e f U => ∀ K ≤ G, ∀ B : Set U, ∀ ζ ∈ FiniteOrderCharacters₂ p U, ∀ x, (∃ G' ≤ G, G'.relIndex G ≠ 0 ∧ G' ≤ Subgroup.normalizer (K : Set _)) → S3 K e f → IsCutOutByPadicHoms p B → (∀ ψ ∈ FiniteOrderCharacters₂ p U, (∀ b ∈ B, ψ b = ζ b) → PreservesCharacter K ψ ∧ IsUnipotentOnCocycles ⁅K, K⁆ ψ) →
    IsZeroExtendedHom U x → (∀ b ∈ B, x b = 0) → lw e x = 0 → T p Q e f U B ζ x
def LogarithmsOnPolynomialFunctions : Prop := ForAllFrattiniTrivialCompactGroups fun p _ Q _ _ _ G => ∀ S : Finset (Q → ℂ_[p]), (∀ φ ∈ S, IsPolynomialAlongLayer φ) → ∃ (W : Submodule ℂ_[p] (Q → ℂ_[p])) (ρ L : G → Module.End ℂ_[p] W), (∀ φ ∈ S, φ ∈ W) ∧ FiniteDimensional ℂ_[p] W ∧ (∀ φ ∈ W, IsPolynomialAlongLayer φ) ∧
  (∀ k φ, (ρ k φ).1 = φ.1 ∘ k.1 ∧ (L k φ).1 = lg k.1 φ.1 ∧ ∀ y, Filter.Tendsto (fun n : ℕ => ((p : ℂ_[p]) ^ n)⁻¹ * (φ.1 ((k.1 ^ p ^ n) y) - φ.1 y)) Filter.atTop (nhds (lg k.1 φ.1 y))) ∧ (∀ k k', L k * L k' - L k' * L k ∈ Submodule.span ℚ_[p] (Set.range L)) ∧
  ∀ (O : Subgroup Q) (θ : G →₀ ℂ_[p]), IsOpen (O : Set Q) → (∀ l : Q → ℂ_[p], IsZeroExtendedHom O l → (θ.sum fun k a => a • lg k.1 l) = 0) → (θ.sum fun k a => a • L k) ∈ Submodule.span ℂ_[p] (L '' {k | k.1 ∈ HomologyTrivialStabilizer p G O})
def RanksBoundedByWeights : Prop := ∀ (C : Type) [Field C] [CharZero C] (r j k : ℕ) (h : Module.End C (Fin r → PowerSeries C)) (H ν : Matrix (Fin r) (Fin r) (PowerSeries C)) (w : Fin r → ℤ),
  (∀ v i, h v i = H.mulVec v i - (j : PowerSeries C) * PowerSeries.X * PowerSeries.derivative (R := C) (v i)) → (H.map PowerSeries.constantCoeff).charpoly = ∏ i, (Polynomial.X - Polynomial.C (w i : C)) →
  (∀ c, ∃ m, ∀ v i, PowerSeries.X ^ c ∣ (fun a => h * a - a * h - 2 • a)^[m] (ν.mulVecLin.restrictScalars C) v i) → (ν ^ k).rank ≤ Nat.card {i | w i < -k} + Nat.card {i | k ≤ w i}
def S2 : Prop := ∀ (C : Type) [Field C] [CharZero C] (r : ℕ) (e f h : Matrix (Fin r) (Fin r) C), h = e * f - f * e → h * e - e * h = 2 • e → h * f - f * h = -(2 • f) → ∃ w : Fin r → ℤ,
  h.charpoly = ∏ i, (Polynomial.X - Polynomial.C (w i : C)) ∧ (∀ a, Nat.card {i | w i = a} = Nat.card {i | w i = -a}) ∧ (∀ k : ℕ, (e ^ k).rank = Nat.card {i | w i < -k} + Nat.card {i | k ≤ w i}) ∧
  ∀ S : Submodule C (Fin r → C), (∀ v ∈ S, f.mulVec v ∈ S) → (∀ v (j : ℕ), e.mulVec v = 0 → h.mulVec v = (j : C) • v → v ∈ S) → S = ⊤
def SL : Prop := ∀ (C L : Type) [Field C] [CharZero C] [IsAlgClosed C] [LieRing L] [LieAlgebra C L] [FiniteDimensional C L] (a b : LieIdeal C L), (¬ a ≤ (LieAlgebra.radical C (L ⧸ b)).comap ⟨b.toSubmodule.mkQ, rfl⟩ →
  ∃ e ∈ a, ∃ f ∈ a, e ∉ b ∧ IsSl2Triple ⁅e, f⁆ e f) ∧
  ∀ e f : L, LieAlgebra.IsSolvable a → ⁅⁅e, f⁆, e⁆ - 2 • e ∈ a → ⁅⁅e, f⁆, f⁆ + 2 • f ∈ a → ∃ e' f', e' - e ∈ a ∧ f' - f ∈ a ∧ ⁅⁅e', f'⁆, e'⁆ = 2 • e' ∧ ⁅⁅e', f'⁆, f'⁆ = -(2 • f')
def LeafTranslationRingHom : Prop := ForAllPrimesAndIndexTypes₂ fun p _ I _ => ∀ (x : (I → ℤ_[p]) →+ ℂ_[p]) (s : Multiplicative (I → ℤ_[p]) →* ℂ_[p]), Continuous x → s ∈ FiniteOrderCharacters₂ p _ → (∀ t, x t = 0 → s (.ofAdd t) = 1) → ∀ᶠ R : ℝ in Filter.atTop,
  ∀ (a : (I → ℤ_[p]) →₀ PowerSeries ℂ_[p]) (M : ℝ), (∀ t n, ‖PowerSeries.coeff n (a t)‖ * R ^ n ≤ M) → (a.sum fun t g => PowerSeries.rescale (x t) (PowerSeries.exp _) * g) = 0 →
    (a.sum fun t g => s (.ofAdd t) • (PowerSeries.rescale (x t) (PowerSeries.exp _) * g)) = 0
def LA : Prop := ForAllFrattiniTrivialCompactGroups fun p _ Q _ _ _ G => ∀ (U : Subgroup Q) h (z : _ → U) (χ : _ →* SurfacePowerSeriesRing p h) (x : Q → ℂ_[p]) (R : ℝ) (n : ℕ) (c : U → SurfacePowerSeriesRing p h) (y : U), IsUniversalSurfaceCharacter z χ → IsZeroExtendedHom U x → c ∈ ContinuousTwistedCocycles χ → ∀ k ∈ G,
  ∃ (a b : U →₀ MvPowerSeries Unit ℂ_[p]) (M : ℝ), (∀ t d, ‖coeff d (a t)‖ * R ^ d () ≤ M ∧ ‖coeff d (b t)‖ * R ^ d () ≤ M) ∧ ∀ (ev : SurfacePowerSeriesRing p h →+* MvPowerSeries Unit ℂ_[p]) (ψ : U →* ℂ_[p]), Continuous ev → ψ ^ p ^ n = 1 →
    (∀ t d, coeff d (ev (χ t)) = ψ t * x t ^ d () / (d ()).factorial) → ev (c y) = (a.sum fun t g => ev (χ t) * g) ∧ ∀ d, lg k (Function.extend (↑) (fun t => coeff d (ev (c t))) 0) y = coeff d (b.sum fun t g => ev (χ t) * g)
def IndexIsInteger : Prop := ForAllTriangularTriples fun _ _ _ _ _ e f _ _ ζ _ => ∃ a : ℤ, ix e f ζ = a
def LF : Prop := ForAllTriangularTriples fun p _ _ _ _ e f U B ζ x => ∀ j : ℕ, x ≠ 0 → br (lw e) (lw f) x = j • x → HoldsOffFinitelyManyWalls B ζ fun t => ∀ s ∈ FiniteOrderCharacters₂ p U, ∀ a b : ℤ, (∀ y : U, x y = 0 → s y = 1) → ix e f t = a → ix e f (t * s) = b →
  a + (if t * s = 1 then 2 * (j : ℤ) ^ 2 else 0) ≤ b
def IndexInvariantUnderTwist : Prop := ForAllTriangularTriples fun p _ _ _ _ e f U _ ζ x => lw f x = 0 → ∀ s ∈ FiniteOrderCharacters₂ p U, (∀ y : U, x y = 0 → s y = 1) → ix e f (ζ * s) = ix e f ζ
def IndexHasOrderFour : Prop := ForAllGroupRingPairs fun p _ _ _ _ _ _ e f U => ∀ i : (U →* ℂ_[p]) → ℤ, (∀ ψ ∈ FiniteOrderCharacters₂ p U, ix e f ψ = i ψ) → HasCharacterSumOrder i 4
def IndexCyclicCoveringRelation : Prop := ForAllGroupRingPairs fun p _ _ _ _ _ _ e f U => ∀ U' (m : U' ≤ U), ∀ ζ ∈ FiniteOrderCharacters₂ p U, ζ ≠ 1 → ζ ^ p = 1 → U'.subgroupOf U = ζ.ker → ∀ ψ ∈ FiniteOrderCharacters₂ p U, ix e f (ψ.comp (Subgroup.inclusion m)) = ∑ a ∈ Finset.range p, ix e f (ψ * ζ ^ a)
def StableFlatsSuffice : Prop := ForAllSurfaceAutomorphismSubgroups fun p _ Q _ _ _ P => ∀ (U : Subgroup Q) (i : (U →* ℂ_[p]) → ℤ), IsOpen (U : Set Q) → (∀ k ∈ P, (∀ y, k y ∈ U ↔ y ∈ U) → ∀ ψ ∈ FiniteOrderCharacters₂ p U, ∀ ψ' : U →* ℂ_[p], (∀ y z : U, z = k y → ψ' z = ψ y) → i ψ' = i ψ) →
  (∀ B : Set U, ∀ ζ ∈ FiniteOrderCharacters₂ p U, ∀ P' ≤ P, IsCutOutByPadicHoms p B → P'.relIndex P ≠ 0 → (∀ k ∈ P', ∀ b ∈ B, ∃ b' ∈ B, b'.1 = k b) → ∃ c, HoldsOffFinitelyManyWalls B ζ (i · = c)) → IsGenericallyConstantOnFlats i
def GeneralPointsJoinedByTranslations : Prop := IR.ForallSurfaceGroupAutomorphisms fun p _ Q _ _ _ _ => ∀ (U : Subgroup Q) (i : (U →* ℂ_[p]) → ℤ) (B : Set U) (Y : Set (Q → ℂ_[p])), ∀ ζ ∈ FiniteOrderCharacters₂ p U, IsOpen (U : Set Q) → (∀ y : U, y ∈ B ↔ ∀ x ∈ Y, x y = 0) →
  (∀ x ∈ Y, IsZeroExtendedHom U x ∧ HoldsOffFinitelyManyWalls B ζ fun t => ∀ s ∈ FiniteOrderCharacters₂ p U, (∀ y : U, x y = 0 → s y = 1) → i t ≤ i (t * s)) → ∃ c, HoldsOffFinitelyManyWalls B ζ (i · = c)
def IsTriangularOnAllLayers (p : ℕ) [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] (G : Subgroup (MulAut Q)) (U₀ : Subgroup Q) : Prop := ∀ U ≤ U₀, IsOpen (U : Set Q) → ∀ ψ ∈ FiniteOrderCharacters₂ p U, IsUnipotentOnCocycles ⁅HomologyTrivialStabilizer p G U, HomologyTrivialStabilizer p G U⁆ ψ
def ForAllNestedAutomorphismGroups (T : ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] (_ _ : Subgroup (MulAut Q)), Subgroup Q → Prop) : Prop := ForAllFrattiniTrivialCompactGroups fun p _ Q _ _ _ G => ∀ P U₀, G ≤ P → MulAut.conj.range ≤ G → (∀ k ∈ P, Continuous k) →
  P ≤ Subgroup.normalizer (G : Set _) → IsOpenCharacteristicSubgroup U₀ → IsTriangularOnAllLayers p G U₀ → T p Q G P U₀
def IndexInvariance : Prop := ForAllNestedAutomorphismGroups fun p _ Q _ _ G P U₀ => ∃ P' ≤ P, P'.relIndex P ≠ 0 ∧ MulAut.conj.range ≤ P' ∧ ∀ e f : MulAut Q →₀ ℂ_[p], (∀ k ∈ e.support ∪ f.support, k ∈ G) → S3 (HomologyTrivialStabilizer p G U₀) e f → ∀ U ≤ U₀, IsOpen (U : Set Q) →
  (∃ e' f' : MulAut Q →₀ ℂ_[p], (∀ k ∈ e'.support ∪ f'.support, k ∈ G) ∧ S3 (HomologyTrivialStabilizer p G U) e' f' ∧ ∀ ψ ∈ FiniteOrderCharacters₂ p U, ix e' f' ψ = ix e f ψ) ∧
  ∀ k ∈ P', (∀ y, k y ∈ U ↔ y ∈ U) → ∀ ψ ∈ FiniteOrderCharacters₂ p U, ∀ ψ' : U →* ℂ_[p], (∀ y z : U, z = k y → ψ' z = ψ y) → ix e f ψ' = ix e f ψ
def M2 : Prop := ForAllNestedAutomorphismGroups fun p _ Q _ _ G P U₀ => ¬ IsVirtuallySolubleOn G {l : Q → ℂ_[p] | IsZeroExtendedHom U₀ l} → ∃ x, HoldsForPowersOnAllLayers p P x
def HasNoCommonFactor {C Γ : Type} [Field C] [Group Γ] {r s : ℕ} (ρ : Γ →* Matrix (Fin r) (Fin r) C) (ρ' : Γ →* Matrix (Fin s) (Fin s) C) : Prop := ∃ b : Γ →₀ C, (∀ a, (b.sum fun k c => c • (ρ' k * a * ρ' k⁻¹)) = 0) ∧
  ∀ S S' : Submodule C (Matrix (Fin r) (Fin r) C), (∀ k, (∀ a ∈ S, ρ k * a * ρ k⁻¹ ∈ S) ∧ ∀ a ∈ S', ρ k * a * ρ k⁻¹ ∈ S') → S' < S → (∀ a ∈ S, (b.sum fun k c => c • (ρ k * a * ρ k⁻¹)) ∈ S') → ∃ a ∈ S, a ∉ S' ∧ ∀ k, ρ k * a * ρ k⁻¹ - a ∈ S'
def A0 : Prop := ForAllFrattiniTrivialCompactGroups fun p _ Q _ _ _ G => ∀ (O O' : Subgroup Q) (B : Set O) r s (ρ : G →* Matrix (Fin r) (Fin r) ℂ_[p]) (ρ' : G →* Matrix (Fin s) (Fin s) ℂ_[p]) (l : Fin r → Q → ℂ_[p]) (l' : Fin s → Q → ℂ_[p]),
  IsOpen (O : Set Q) → IsOpenCharacteristicSubgroup O' → O' ≤ O → (∀ k ∈ G, ∀ y ∈ O, k y ∈ O) → (∀ ψ ∈ FiniteOrderCharacters₂ p O, (∀ b ∈ B, ψ b = 1) → IsUnipotentOnCocycles ⁅HomologyTrivialStabilizer p G O', HomologyTrivialStabilizer p G O'⁆ ψ) → (∀ i, IsZeroExtendedHom O (l i) ∧ (∀ b ∈ B, l i b = 0) ∧ ∀ k : G, l i ∘ k.1 = ∑ j, ρ k i j • l j) →
  (∀ i, IsZeroExtendedHom O (l' i) ∧ ∀ k : G, l' i ∘ k.1 = ∑ j, ρ' k i j • l' j) → LinearIndependent ℂ_[p] l → LinearIndependent ℂ_[p] l' → (∀ y : O, y ∈ B ↔ ∀ i, l' i y = 0) → HasNoCommonFactor ρ ρ' → IsVirtuallySolubleOn G (Set.range l)
def DerivedLengthBounded : Prop := ∀ r, ∃ d, ForAllFrattiniTrivialCompactGroups fun p _ Q _ _ _ G => ∀ W : Submodule ℂ_[p] (Q → ℂ_[p]), FiniteDimensional ℂ_[p] W → Module.finrank ℂ_[p] W ≤ r → (∀ φ ∈ W, IsPolynomialAlongLayer φ ∧ ∀ k ∈ G, φ ∘ k ∈ W) → IsVirtuallySolubleOn G (W : Set (Q → ℂ_[p])) → ∀ k ∈ dr G d, ∀ φ ∈ W, φ ∘ k = φ
def StableDivisorDichotomy : Prop := ForAllPrimesAndIndexTypes₂ fun p _ I _ => ∀ (f : MvPowerSeries I ℤ_[p]) (g : Multiplicative (I → ℤ_[p]) ≃* Multiplicative (I → ℤ_[p])) (Z : Set (Multiplicative (I → ℤ_[p]) →* ℂ_[p])), Prime f → Continuous g →
  (∀ ψ, ψ ∈ Z ↔ Continuous ψ ∧ ∃ ev : MvPowerSeries I ℤ_[p] →+* ℂ_[p], Continuous ev ∧ (∀ i, 1 + ev (X i) = ψ (.ofAdd (Pi.single i 1))) ∧ ev f = 0) → (∀ ψ ∈ Z, ψ.comp g.toMonoidHom ∈ Z) →
  (∃ t ≠ 1, ∀ ψ ∈ Z, ψ t = 1) ∨ ∀ s : _ →* ℂ_[p], Continuous s → (∀ t, ∀ n ≠ 0, g^[n] t = t → s t = 1) → ∀ ψ ∈ Z, ψ * s ∈ Z
def OfL : Prop := (LogarithmsOnPolynomialFunctions → S2 → IndexIsInteger ∧ IndexCyclicCoveringRelation ∧ (LeafTranslationRingHom → LA → IndexInvariantUnderTwist ∧ (FiniteOrderZerosOnWalls → RanksBoundedByWeights → LF))) ∧ (LogarithmsOnPolynomialFunctions → IndexHasOrderFour) ∧ (LogarithmsOnPolynomialFunctions → SL → IndexInvariance) ∧ (LogarithmsOnPolynomialFunctions → S2 → SL → IndexIsInteger → LF → (IndexHasOrderFour → IndexCyclicCoveringRelation → StableFlatsSuffice → GeneralPointsJoinedByTranslations → IndexInvariance → NonconstantFiniteOrderAdditive → M2) ∧ (IndexInvariantUnderTwist → A0)) ∧ (LogarithmsOnPolynomialFunctions → DerivedLengthBounded) ∧ (FiniteOrderZerosOnWalls → StableDivisorDichotomy)
end ProPGrothendieck.VirtuallySolubleAction
