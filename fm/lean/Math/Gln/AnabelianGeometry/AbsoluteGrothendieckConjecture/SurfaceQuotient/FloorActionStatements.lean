import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.SemilinearStatements

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.T0 AbsoluteGrothendieck.UniformWeightSurfaceGroups
open scoped MvPowerSeries.WithPiTopology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  {ρ : H0 →* MulAut F} {W : Subgroup F}

abbrev TT (L : SurfaceTowerFloor p ρ W) : Type := L.P ⧸ Submodule.span (padicIntMvPowerSeries p L.h) {L.rel}
abbrev cl (L : SurfaceTowerFloor p ρ W) : L.P →ₗ[padicIntMvPowerSeries p L.h] TT L := (Submodule.span (padicIntMvPowerSeries p L.h) {L.rel}).mkQ

structure Act (L : SurfaceTowerFloor p ρ W) (V : Subgroup F) where
  θ : V →* (padicIntMvPowerSeries p L.h ≃+* padicIntMvPowerSeries p L.h)
  τ : V →* AddMonoid.End (TT L)
  ι : padicIntMvPowerSeries p L.h ≃+* padicIntMvPowerSeries p L.h
  D : W → TT L
  dT : TT L →ₗ[padicIntMvPowerSeries p L.h] padicIntMvPowerSeries p L.h
  bT : TT L → TT L → padicIntMvPowerSeries p L.h
  θ_cont : ∀ v : V, Continuous (θ v)
  θ_th : ∀ (v : V) (y : W), θ v (th p (L.ab y)) = th p (L.ab (v * y * (v : F)⁻¹))
  θ_W : ∀ v : V, (v : F) ∈ W → θ v = 1
  θ_aug : ∀ (v : V) (a : padicIntMvPowerSeries p L.h), MvPowerSeries.constantCoeff (θ v a) = MvPowerSeries.constantCoeff a
  ι_eq : ∀ a : padicIntMvPowerSeries p L.h, ι a = UniformWeightSurfaceGroups.inv p L.h a
  ι_th : ∀ a : Fin L.h → ℤ_[p], ι (th p a) = th p (-a)
  θ_ι : ∀ (v : V) (a : padicIntMvPowerSeries p L.h), θ v (ι a) = ι (θ v a)
  τ_smul : ∀ (v : V) (a : padicIntMvPowerSeries p L.h) (t : TT L), τ v (a • t) = θ v a • τ v t
  τ_D : ∀ (v : V) (y y' : W), (y' : F) = v * y * (v : F)⁻¹ → τ v (D y) = D y'
  τ_W : ∀ (v : V) (w : W), (v : F) = w → ∀ t : TT L, τ v t = th p (L.ab w) • t - dT t • D w
  Related_iff_class_eq : ∀ (y : W) (k : L.P), L.IsCrossedHomChain y k ↔ cl L k = D y
  D_s : ∀ j : ProPSurfaceGroupDuality.Gen L.g 0, D (L.s j) = cl L (Pi.single j 1)
  D_mul : ∀ y y' : W, D (y * y') = D y + th p (L.ab y) • D y'
  D_aug : ∀ (l : F → ℤ_[p]) (y : W) (k : L.P), IsHom p W l → cl L k = D y →
    l y = ∑ j : ProPSurfaceGroupDuality.Gen L.g 0, MvPowerSeries.constantCoeff (k j) * l (L.s j)
  D_onto : ∀ t : TT L, dT t = 0 → ∃ y : W, L.ab y = 0 ∧ D y = t
  degree_class : ∀ z : L.P, dT (cl L z) = L.d z
  degree_distinguished_class : ∀ y : W, dT (D y) = th p (L.ab y) - 1
  degree_action : ∀ (v : V) (t : TT L), dT (τ v t) = θ v (dT t)
  bilinear_class : ∀ z w : L.P, L.d z = 0 → L.d w = 0 → bT (cl L z) (cl L w) = L.b z w
  bilinear_action : ∀ (v : V) (t t' : TT L), dT t = 0 → dT t' = 0 → bT (τ v t) (τ v t') = θ v (bT t t')
  tf : ∀ (a : padicIntMvPowerSeries p L.h) (t : TT L), a • t = 0 → a = 0 ∨ t = 0

def Gram (L : SurfaceTowerFloor p ρ W) (N : Subgroup F) (n v : ℕ) : Prop :=
  ∃ (k : Fin n → L.P) (v' : ℕ) (u : padicIntMvPowerSeries p L.h), (∀ i : Fin n, ∃ y : W, (y : F) ∈ N ∧ L.IsCrossedHomChain y (k i)) ∧ v' ≤ v ∧
    ¬ (p : padicIntMvPowerSeries p L.h) ∣ u ∧ (Matrix.of fun i j : Fin n => L.b (k i) (k j)).det = (p : padicIntMvPowerSeries p L.h) ^ v' * u

def Crs {L : SurfaceTowerFloor p ρ W} {V : Subgroup F} (A : Act L V) (N : Subgroup F) (c : ℕ) : Prop :=
  ∃ (m : V → TT L) (E : TT L →ₗ[padicIntMvPowerSeries p L.h] TT L), (∀ v : V, A.dT (m v) = 0) ∧
    (∀ v v' : V, m (v * v') = m v + A.τ v (m v')) ∧ (∀ (v : V) (w : W), (v : F) = w → m v = E (A.D w)) ∧
    ∀ w : W, (w : F) ∈ N → E (A.D w) = (p : padicIntMvPowerSeries p L.h) ^ c • A.D w
end
variable (p)

def Act_Cut : Prop := OpenSubgroupFormUnitIndex p → ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (V W : Subgroup F) (L : SurfaceTowerFloor p ρ W), ProP p F → IsOpen (V : Set F) → Surf p V → IsOpen (W : Set F) → W ≤ V →
    (∀ v ∈ V, ∀ y ∈ W, v * y * v⁻¹ ∈ W) → (∀ v ∈ V, ∀ y ∈ W, L.ab y = 0 → L.ab (v * y * v⁻¹) = 0) → 2 ≤ L.h →
    Nonempty (Act L V)

def TowerIndexPChains : Prop := UniformWeightSurfaceGroups.TowerProperty p → ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (s : ℤ → ℕ), UniformWeightSurfaceGroups.Hyp p ρ g a b s → ∀ V : Subgroup F, IsOpen (V : Set F) →
    IsCofinalOpenNormalTower ((TowerIntersection p ρ V).subgroupOf V) (fun i : ℕ => (tow p ρ V i).subgroupOf V) ∧
    ∀ i : ℕ, tow p ρ V i ≤ V ∧ IndexPCharacterChain p ((tow p ρ V (i + 1)).subgroupOf V) ⊤ ((tow p ρ V i).subgroupOf V)

def FloorRanksDivisibleByIndex : Prop := SemilinearDivisibilityOverGroupRing p → Div_Cut p → ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (V W W' : Subgroup F) (L : SurfaceTowerFloor p ρ W) (A : Act L V) (κ : W.subgroupOf V →* (padicIntMvPowerSeries p L.h)ˣ), W ≤ V →
    (∀ v ∈ V, ∀ y ∈ W, v * y * v⁻¹ ∈ W) → (∀ y : F, y ∈ W' ↔ y ∈ W ∧ ∀ j : Fin L.h, (p : ℤ_[p]) ∣ L.ab y j) →
    (∀ v ∈ V, ∀ y ∈ W', v * y * v⁻¹ ∈ W') → IndexPCharacterChain p (W'.subgroupOf V) ⊤ (W.subgroupOf V) →
    (∀ w : W.subgroupOf V, (κ w : padicIntMvPowerSeries p L.h) = th p (L.ab ((w : V) : F))) →
    Cro (W.subgroupOf V) A.θ κ ∧ DvR (W.subgroupOf V) A.θ κ ∧ DvP p (W.subgroupOf V) A.θ κ

def Up_Cut : Prop := ShapiroFormSumOfTranslates p → ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (W W' N : Subgroup F) (L : SurfaceTowerFloor p ρ W) (L' : SurfaceTowerFloor p ρ W') (_ : Act L' W) (n v : ℕ), ProP p F → IsOpen (W : Set F) →
    IsOpen (W' : Set F) → 2 ≤ L.h → (∀ y : F, y ∈ W' ↔ y ∈ W ∧ ∀ j : Fin L.h, (p : ℤ_[p]) ∣ L.ab y j) →
    (∀ y ∈ W', L'.ab y = 0 → L.ab y = 0) → N ≤ W' → (∀ w ∈ W, ∀ y ∈ N, w * y * w⁻¹ ∈ N) → (∀ y ∈ N, L'.ab y = 0) →
    Gram L N n v → Gram L' N (n * W'.relIndex W) (v * W'.relIndex W)

def FirstGramMatrixNonorthogonalForms : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (V W N : Subgroup F) (L : SurfaceTowerFloor p ρ W) (_ : Act L V) (r : ℕ), ProP p F → IsOpen (W : Set F) → N ≤ W →
    (∀ y ∈ N, L.ab y = 0) → L.Spl N r →
    (∃ v : ℕ, Gram L N r v) ∧ (∃ l l' : F → ℤ_[p], UniformWeights.IsContinuousHomKilling p W N l ∧ UniformWeights.IsContinuousHomKilling p W N l' ∧
      om p (fun i : Fin L.g => L.s (ProPSurfaceGroupDuality.ga i)) (fun i : Fin L.g => L.s (ProPSurfaceGroupDuality.gb i)) l l' ≠ 0)

def Ext_Cut : Prop := Exp_Cut p → ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (V W N : Subgroup F) (L : SurfaceTowerFloor p ρ W) (A : Act L V) (κ : W.subgroupOf V →* (padicIntMvPowerSeries p L.h)ˣ) (r c : ℕ), W ≤ V →
    N ≤ W → W.relIndex V ≠ 0 → (∀ v ∈ V, ∀ y ∈ N, v * y * v⁻¹ ∈ N) → (∀ y ∈ N, L.ab y = 0) →
    (∀ w : W.subgroupOf V, (κ w : padicIntMvPowerSeries p L.h) = th p (L.ab ((w : V) : F))) → Cro (W.subgroupOf V) A.θ κ →
    DvP p (W.subgroupOf V) A.θ κ → L.Spl N r → Gram L N r (c * W.relIndex V) → Crs A N c

def HighFloorsToFiniteModules : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (V N : Subgroup F) (U : ℕ → Subgroup F) (c : ℕ), ProP p F → IsOpen (V : Set F) → (∀ i : ℕ, U i ≤ V) → N ≤ V →
    IsCofinalOpenNormalTower (N.subgroupOf V) (fun i : ℕ => (U i).subgroupOf V) →
    (∃ i0 : ℕ, ∀ i : ℕ, i0 ≤ i → ∃ (L : SurfaceTowerFloor p ρ (U i)) (A : Act L V), Crs A N c) → BB p (N.subgroupOf V) c

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
