import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FrattiniTrivialStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeQuotientStatements

noncomputable section
namespace ProPGrothendieck.SO.A.B
open Module Function
open scoped Classical
section
variable {p : ℕ} [Fact p.Prime] {O : Type} [Group O] (V : ℕ → Subgroup O)
def IsChainMeasure₂ (μ : ℕ → O → ℤ_[p]) : Prop := ∀ i x, (∀ v ∈ V i, μ i (x * v) = μ i x) ∧ ∀ j ≥ i, μ i x = ∑ᶠ v : V i ⧸ (V j).subgroupOf (V i), μ j (x * v.out)
def H1 [TopologicalSpace O] : Prop := ∀ z : O → ℕ → O → ℤ_[p], (∀ y, IsChainMeasure₂ V (z y)) → (∀ i x, Continuous (z · i x)) → (∀ y y' i x, z (y * y') i x = z y i x + z y' i (y⁻¹ * x)) → (∀ y ∈ ⨅ i, V i, z y = 0) →
  ∃ μ, IsChainMeasure₂ V μ ∧ ∀ y i x, z y i x = μ i (y⁻¹ * x) - μ i x
variable (p) in
def IsOpenNormalChain [TopologicalSpace O] : Prop := AbsoluteGrothendieck.SecondMomentDistributions.ProP p O ∧ V 0 = ⊤ ∧ StrictAnti V ∧ (∀ i, (V i).Normal ∧ IsOpen (V i : Set O)) ∧ ∀ y (n : ℕ), n ≠ 0 → y ^ n ∈ ⨅ i, V i → y ∈ ⨅ i, V i
def NoFixedPointOfPowerLift (s : MulAut O) : Prop := (∀ i, (∀ x, s x ∈ V i ↔ x ∈ V i) ∧ ∃ j, ∀ x, x⁻¹ * (s ^ p ^ j) x ∈ V i) ∧ ∀ (n : ℕ) x y, n ≠ 0 → (y * x * y⁻¹)⁻¹ * (s ^ n) x ∈ ⨅ i, V i → x ∈ ⨅ i, V i
end
structure FloorPairingModule (p : ℕ) [Fact p.Prime] (O : Type) [Group O] [TopologicalSpace O] (V : ℕ → Subgroup O) (s : MulAut O) (k : ℕ) where
  M : Type
  [m1 : AddCommGroup M] [m2 : Module ℤ_[p] M] [m3 : TopologicalSpace M] [m4 : IsTopologicalAddGroup M] [m5 : ContinuousSMul ℤ_[p] M] [m6 : CompactSpace M] [m7 : T2Space M]
  ρ : O →* End ℤ_[p] M
  I : ℕ → M →ₗ[ℤ_[p]] M →ₗ[ℤ_[p]] ℤ_[p]
  (D S : End ℤ_[p] M)
  c : O → M
  η : M
  (q μ : ℤ_[p]ˣ)
  co : (∀ m, Continuous (ρ · m)) ∧ (∀ y, Continuous (ρ y)) ∧ (∀ i m, Continuous (I i m)) ∧ Continuous c
  iv : (∀ i y m m', I i (ρ y m) (ρ y m') = I i m m' ∧ I i m m' = -I i m' m ∧ I i (m + D m) (m' + D m') = I i m m' ∧ I i (S m) (S m') = μ * I i m m') ∧ (∀ m m', IsChainMeasure₂ V fun i x => I i (ρ x m) m') ∧ ∀ m, (∀ i, I i m = 0) → m = 0
  du : k ≠ 0 ∧ D ^ (k + 1) = 0 ∧ (∀ y, Commute D (ρ y)) ∧ (∀ y z, c (y * z) = c y + ρ y (c z)) ∧ ∀ y ∈ ⨅ i, V i, c y ∈ D.range
  sm : Bijective S ∧ S * D ^ k = q ^ k • (D ^ k * S) ∧ IsOfFinOrder (μ / q ^ (k + 2)) ∧ ∀ y, S * ρ y = ρ (s y) * S ∧ (D ^ k) (S (c y) + η - ρ (s y) η - q • c (s y)) = 0
attribute [instance] FloorPairingModule.m1 FloorPairingModule.m2 FloorPairingModule.m3 FloorPairingModule.m4 FloorPairingModule.m5 FloorPairingModule.m6 FloorPairingModule.m7
namespace FloorPairingModule
variable {p : ℕ} [Fact p.Prime] {O : Type} [Group O] [TopologicalSpace O] {V : ℕ → Subgroup O} {s : MulAut O} {k r : ℕ} (Γ : FloorPairingModule p O V s k) (h : Γ.M) (t : Fin (r + 1) → Γ.M) (g : Γ.M → Γ.M → ℕ → O → ℤ_[p])
def st (y : O) (a : Γ.M) : Γ.M := Γ.ρ y a + Γ.c y
def PowerKillsAffineDifference (a a' : Γ.M) : Prop := (Γ.D ^ k) (Γ.S a + Γ.η - Γ.q • a') = 0
def IsPowerCoboundary : Prop := ∀ y, (Γ.D ^ k) (Γ.c y) = Γ.ρ y h - h
def IsTopWeight (m : Γ.M) : Prop := ∃ n ≠ 0, m ∈ Submodule.span ℤ_[p] {w | ∃ y, (Γ.S ^ (n : ℕ)) w = Γ.q ^ ((k + 1) * n) • Γ.ρ y w}
def AbsorbsOrbitDifferences (W : Submodule ℤ_[p] Γ.M) : Prop := ∃ n : ℤ_[p], n ≠ 0 ∧ ∀ y a b, ∃ w ∈ W, (Γ.D ^ k) (n • (Γ.st y (t a) - t b) - w) = 0
def OrbitDifferencesDetectPairing : Prop := ∀ i m, (∀ y a b, Γ.I i ((Γ.D ^ k) m) (Γ.st y (t a) - t b) = 0) → Γ.I i ((Γ.D ^ k) m) = 0
def C2 : Prop := ∀ m (n : ℤ_[p]), Γ.IsTopWeight m → Γ.D m = 0 → (∀ y a b, Γ.I 0 m (Γ.st y (t a) - t b) = 0) → ∀ a, (∀ y i x, Γ.I i (Γ.ρ x m) (Γ.st y a - a) = n * ((if y⁻¹ * x ∈ V i then 1 else 0) - if x ∈ V i then 1 else 0)) → n = 0
def StableSubmoduleDetectsPairing : Prop := ∀ W : Submodule ℤ_[p] Γ.M, (∀ w ∈ W, Γ.D w ∈ W) → Γ.AbsorbsOrbitDifferences t W → ∀ i m, (∀ w ∈ W, Γ.I i m w = 0) → Γ.I i m = 0
def IsGreenFunction : Prop := Γ.D h = 0 ∧ (∀ i w, (Γ.D ^ k) w = 0 → Γ.I i h w = 0) ∧ ∀ a b, IsChainMeasure₂ V (g a b) ∧ (∀ i x, g a b i x = (-1) ^ (k + 1) * g b a i x⁻¹ ∧ (∀ y, g a (Γ.st y b) i x = g a b i (y⁻¹ * x)) ∧
  ∀ b', g a b i x - g a b' i x = Γ.I i (Γ.ρ x (h + (Γ.D ^ k) a)) (b - b')) ∧ ∀ a', Γ.PowerKillsAffineDifference a a' → Γ.S (h + (Γ.D ^ k) a) = Γ.q ^ (k + 1) • (h + (Γ.D ^ k) a') ∧ ∀ b', Γ.PowerKillsAffineDifference b b' → ∀ i x, Γ.μ • g a b i x = Γ.q ^ (k + 2) • g a' b' i (s x)
def GreenFunctionIsConstant : Prop := ∃ (y : Fin (r + 1) → O) (G : Matrix _ _ ℤ_[p]), ∀ a, Γ.IsTopWeight (h + (Γ.D ^ k) (Γ.st (y a) (t a))) ∧
  ∀ b i x, g (Γ.st (y a) (t a)) (Γ.st (y b) (t b)) i x = if x ∈ V i then G a b else 0
def Fr : Prop := ∃ (n : ℕ) (σ : Fin n → Γ.M) (G : Matrix (Fin n) (Fin n) ℤ_[p]), G.det ≠ 0 ∧ (∀ a b i x, Γ.I i (Γ.ρ x ((Γ.D ^ k) (σ a))) (σ b) = if x ∈ V i then G a b else 0) ∧ Γ.AbsorbsOrbitDifferences t (.span _ {w | ∃ y a, w = Γ.ρ y (σ a)})
def EquivariantMapsArePairings : Prop := ∃ e : ℕ, ∀ (A : Type) [AddCommGroup A] [Module ℤ_[p] A] [TopologicalSpace A] [T2Space A] [IsTopologicalAddGroup A] (α : O →* End ℤ_[p] A) (β : Γ.M →ₗ[ℤ_[p]] A) i, (∀ a : A, Continuous fun r : ℤ_[p] => r • a) → Continuous β →
  (∀ v ∈ V i, α v = 1) → (∀ y m, β (Γ.ρ y m) = α y (β m)) → ∃ L : List (Γ.M × A), ∀ m, p ^ e • β m = (L.map fun w => ∑ᶠ x : O ⧸ V i, Γ.I i (Γ.ρ x.out w.1) m • α x.out w.2).sum
end FloorPairingModule
def ForallFilteredGroupAutomorphism (T : ∀ (p : ℕ) [Fact p.Prime] (O : Type) [Group O] [TopologicalSpace O], (ℕ → Subgroup O) → MulAut O → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (O : Type) [Group O] [TopologicalSpace O] [MeasureValuedCocycles.Pf O] V s, IsOpenNormalChain p V → T p O V s
def FixedMeasuresVanish : Prop := ForallFilteredGroupAutomorphism fun p _ O _ _ V _ => ∀ (μ : ℕ → O → ℤ_[p]) y, IsChainMeasure₂ V μ → y ∉ ⨅ i, V i → (∀ i x, μ i (y * x) = μ i x) ∨ (∀ i x, μ i (x * y) = μ i x) → μ = 0
def TwistedFixedMeasuresPointMass : Prop := ForallFilteredGroupAutomorphism fun p _ O _ _ V s => ∀ (μ : ℕ → O → ℤ_[p]) y z, NoFixedPointOfPowerLift (p := p) V s → IsChainMeasure₂ V μ → (∀ i x, μ i (y * s x * z) = μ i x) → μ = 0 ∨ ∃ w, w⁻¹ * (y * s w * z) ∈ ⨅ i, V i ∧ ∀ i x, μ i x = if w⁻¹ * x ∈ V i then μ 0 1 else 0
def ForallFloorPairingModule (T : ∀ (p : ℕ) [Fact p.Prime] (O : Type) [Group O] [TopologicalSpace O] V s k r (Γ : FloorPairingModule p O V s k), Γ.M → (Fin (r + 1) → Γ.M) → Prop) : Prop := ForallFilteredGroupAutomorphism fun p _ O _ _ V s => ∀ k r Γ h t, Γ.IsPowerCoboundary h → T p O V s k r Γ h t
def G1 : Prop := ForallFloorPairingModule fun p _ _ _ _ V _ _ _ Γ h _ => H1 (p := p) V → ∃ g, Γ.IsGreenFunction h g
def G2 : Prop := ForallFloorPairingModule fun p _ _ _ _ V s _ _ Γ h t => ∀ g, NoFixedPointOfPowerLift (p := p) V s → (∀ a, ∃ b y, Γ.PowerKillsAffineDifference (t a) (Γ.st y (t b))) → Γ.IsGreenFunction h g → Γ.GreenFunctionIsConstant h t g
def G3 : Prop := ForallFloorPairingModule fun _ _ _ _ _ _ _ _ _ Γ h t => ∀ g, Γ.IsGreenFunction h g → Γ.GreenFunctionIsConstant h t g → Γ.OrbitDifferencesDetectPairing t → Γ.C2 t → Γ.Fr t
def FloorPairingModuleConclusion : Prop := ForallFloorPairingModule fun _ _ _ _ _ _ _ _ _ Γ _ t => Γ.Fr t → Γ.StableSubmoduleDetectsPairing t → Γ.EquivariantMapsArePairings
def OfG : Prop := (FixedMeasuresVanish → G1 ∧ G3) ∧ (TwistedFixedMeasuresPointMass → G2)
end ProPGrothendieck.SO.A.B
