import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.SurfaceGroupTowers.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.MetabelianJets
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.OneCuspStatement

namespace AbsoluteGrothendieck.ClosedSurfaceTowers
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers
open AbsoluteGrothendieck.L0 (Qb NoStableNoncuspidalProcyclic HasHodgeTateHomology)
open AbsoluteGrothendieck.L1 (IsCurve1)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section Gp
variable {G1 : Subgroup (padicAbsGaloisGroup p)} {F : Type} [Group F] [TopologicalSpace F]
abbrev nil (F : Type) : Fin 0 → F := Fin.elim0
def H2G (ρ1 : G1 →* MulAut F) {g : ℕ} (a b : Fin g → (⊤ : Subgroup F)) : Prop :=
  ∀ (σ : G1) (l l' : F → ℤ_[p]), IsHom p ⊤ l → IsHom p ⊤ l' →
    AbsoluteGrothendieck.SecondMomentModules.om p a b (fun z : F => l (ρ1 σ z)) (fun z : F => l' (ρ1 σ z)) =
      ((padicCyclotomicChar (σ : padicAbsGaloisGroup p) : ℤ_[p]ˣ) : ℤ_[p]) * AbsoluteGrothendieck.SecondMomentModules.om p a b l l'
def HasHodgeTateSection₂ (ρ1 : G1 →* MulAut F) : Prop :=
  ∃ (G3 : Subgroup (padicAbsGaloisGroup p)) (H3 : Subgroup (padicInertiaSubgroup p)) (ρ3 : G3 →* MulAut F) (ρ : H3 →* MulAut F),
    G3 ≤ G1 ∧ CurveSurfaceGroup.Act p ρ3 ρ ∧ (∀ (τ : G3) (σ : G1), (τ : padicAbsGaloisGroup p) = σ →
      ∃ u : F, ∀ y : F, ρ3 τ y = u * ρ1 σ y * u⁻¹) ∧ UniformWeights.HasHodgeTateMetabelianJets p ρ
end Gp

section Tw
variable {p} {X : Base p} (A : Arith X)
def gV (X : Base p) (V : Subgroup X.F) : ℕ := V.index * (X.g - 1) + 1
def Spn (V : Subgroup X.F) {m : ℕ} (w : Fin m → X.F → ℂ_[p]) : Prop :=
  (∀ j : Fin m, w j ∈ SurfaceWeightOneHoms A V) ∧ ∀ u ∈ SurfaceWeightOneHoms A V, ∃ c : Fin m → Qb p, ∀ v ∈ V,
    u v = ∑ j : Fin m, algebraMap (Qb p) ℂ_[p] (c j) * w j v
def Ind (V : Subgroup X.F) {m : ℕ} (w : Fin m → X.F → ℂ_[p]) : Prop :=
  ∀ c : Fin m → Qb p, (∀ v ∈ V, ∑ j : Fin m, algebraMap (Qb p) ℂ_[p] (c j) * w j v = 0) → c = 0
def Pts : Prop := ∀ V : Subgroup X.F, IsOpen (V : Set X.F) → V.Normal →
  ∃ (m : ℕ) (w : Fin m → X.F → ℂ_[p]) (Ω : Type) (_ : Field Ω) (_ : CharZero Ω) (_ : IsAlgClosed Ω)
    (_ : Algebra (Qb p) Ω) (θ : Fin m → Ω) (Y : Finset (Fin m → Ω)), Spn A V w ∧ AlgebraicIndependent (Qb p) θ ∧
    Y.card + 2 ≤ 2 * gV X V ∧ ∀ (T : Pre A) (g : Fin m → T.KK) (io : T.KK →ₐ[Qb p] Ω),
      (∀ j : Fin m, T.IsDifferentialFormOf V (w j) (g j)) → g ≠ 0 → ∑ j : Fin m, θ j * io (g j) = 0 →
      ∃ y ∈ Y, ∃ la : Ω, ∀ j : Fin m, io (g j) = la * y j
def ExistsOpenTower : Prop := ∃ T : Pre A, T.Tower ∧ T.HasOpenGroup
end Tw

def TowerProperty : Prop := ∀ (X : Base p) (A : Arith X), UniformWeights.HasHodgeTateMetabelianJets p X.ρ → NoStableMaximalProcyclicClass p X.ρ → ∃ T : Pre A, T.Tower
def TowerGroupOpen : Prop := ∀ (X : Base p) (A : Arith X) (T : Pre A), T.Tower → T.HasOpenGroup
def ClassPointsExist : Prop := ∀ (X : Base p) (A : Arith X), UniformWeights.HasHodgeTateMetabelianJets p X.ρ → NoStableMaximalProcyclicClass p X.ρ → Pts A

def LocalTheoremCompleteCurves : Prop := ∀ (G1 : Subgroup (padicAbsGaloisGroup p)) (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ1 : G1 →* MulAut F) (ρ : H0 →* MulAut F) (g : ℕ)
    (a b : Fin g → (⊤ : Subgroup F)), GalHypS p H0 F ρ → SurfSys p ⊤ g a b → CurveSurfaceGroup.Act p ρ1 ρ → H2G p ρ1 a b →
    OnlyWeightsZeroOne p ρ → UniformWeights.HasHodgeTateMetabelianJets p ρ → NoStableNoncuspidalProcyclic p ρ1 (nil F) → IsCurve1 p ρ1 (nil F) g
def LocalTheoremAnySection : Prop := ∀ (G1 : Subgroup (padicAbsGaloisGroup p)) (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ1 : G1 →* MulAut F) (ρ : H0 →* MulAut F) (g : ℕ)
    (a b : Fin g → (⊤ : Subgroup F)), GalHypS p H0 F ρ → SurfSys p ⊤ g a b → CurveSurfaceGroup.Act p ρ1 ρ → H2G p ρ1 a b →
    OnlyWeightsZeroOne p ρ → HasHodgeTateSection₂ p ρ1 → NoStableNoncuspidalProcyclic p ρ1 (nil F) → IsCurve1 p ρ1 (nil F) g
def CurveOfOpenAndPoints : Prop := ∀ (X : Base p) (A : Arith X), ExistsOpenTower A → Pts A → IsCurve1 p A.ρ1 (nil X.F) X.g
def LocalTheoremConverse : Prop := p ≠ 2 → ∀ (G1 : Subgroup (padicAbsGaloisGroup p)) (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ1 : G1 →* MulAut F) (ρ : H0 →* MulAut F) (g : ℕ),
    2 ≤ g → CurveSurfaceGroup.Act p ρ1 ρ → IsCurve1 p ρ1 (nil F) g → GalHypS p H0 F ρ ∧ OnlyWeightsZeroOne p ρ ∧ HasHodgeTateHomology ρ1 ∧ HasHodgeTateSection₂ p ρ1 ∧
    (∃ a b : Fin g → (⊤ : Subgroup F), SurfSys p ⊤ g a b) ∧
    ∀ a b : Fin g → (⊤ : Subgroup F), SurfSys p ⊤ g a b → H2G p ρ1 a b
def LocalTheoremEquivalence : Prop := p ≠ 2 → ∀ (G1 : Subgroup (padicAbsGaloisGroup p)) (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ1 : G1 →* MulAut F) (ρ : H0 →* MulAut F) (g : ℕ)
    (a b : Fin g → (⊤ : Subgroup F)), ProP p F → SurfSys p ⊤ g a b → CurveSurfaceGroup.Act p ρ1 ρ → NoStableNoncuspidalProcyclic p ρ1 (nil F) →
    ((openSubgroupHomologyHodgeTate p H0 F ρ ∧ OnlyWeightsZeroOne p ρ ∧ H2G p ρ1 a b ∧ HasHodgeTateSection₂ p ρ1) ↔ IsCurve1 p ρ1 (nil F) g)
def ExistsCompleteCurveInstance : Prop := p ≠ 2 → ∀ g : ℕ, 2 ≤ g →
    ∃ (G1 : Subgroup (padicAbsGaloisGroup p)) (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) (_ : Group F) (_ : TopologicalSpace F)
      (_ : IsTopologicalGroup F) (_ : CompactSpace F) (_ : T2Space F) (_ : TotallyDisconnectedSpace F)
      (ρ1 : G1 →* MulAut F) (ρ : H0 →* MulAut F) (a b : Fin g → (⊤ : Subgroup F)), GalHypS p H0 F ρ ∧
      SurfSys p ⊤ g a b ∧ CurveSurfaceGroup.Act p ρ1 ρ ∧ H2G p ρ1 a b ∧ OnlyWeightsZeroOne p ρ ∧ UniformWeights.HasHodgeTateMetabelianJets p ρ ∧ IsCurve1 p ρ1 (nil F) g
def LocalTheoremOfTower : Prop := TowerProperty p → TowerGroupOpen p → ClassPointsExist p → LocalTheoremCompleteCurves p ∧ LocalTheoremAnySection p ∧ LocalTheoremEquivalence p

def CliffordGenusBound : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (M : Type) [Field M] [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M]
    [Algebra k M] [IsScalarTower k (RatFunc k) M] (m : ℕ) (f : Fin m → M),
    2 ≤ m → LinearIndependent k f → (∀ i : Fin m, f i ∈ FunctionFieldAdelesRiemannRoch.WW (0 : FunctionFieldAdelesRiemannRoch.Dv k M)) →
    IntermediateField.adjoin k {z : M | ∃ i j : Fin m, z = f i / f j} = ⊤ → FunctionFieldAdelesRiemannRoch.sysDeg k f + 2 ≤ 2 * m →
    FunctionFieldAdelesRiemannRoch.gen k M = m ∧ FunctionFieldAdelesRiemannRoch.sysDeg k f + 2 = 2 * m
def QuotientBoundByGenus : Prop := p ≠ 2 → ∀ (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
    [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (π : GaM M →* F),
    ProP p F → SurfSys p ⊤ g a b → Continuous π → Function.Surjective π →
    (∀ γ : GaM M, FixesMaxProPUnramifiedOutside p (∅ : Finset (Place (Qb p) M)) γ → π γ = 1) → g ≤ FunctionFieldAdelesRiemannRoch.gen (Qb p) M ∧
    (FunctionFieldAdelesRiemannRoch.gen (Qb p) M ≤ g → ∀ γ : GaM M, π γ = 1 → FixesMaxProPUnramifiedOutside p (∅ : Finset (Place (Qb p) M)) γ)

def DimensionStatement : Prop := ∀ (X : Base p) (A : Arith X) (V : Subgroup X.F), IsOpen (V : Set X.F) →
    ∃ w : Fin (gV X V) → X.F → ℂ_[p], Spn A V w ∧ Ind V w
def PuncturedCurveFullTower : Prop := ∀ (X : Base p) (A : Arith X) (T : Pre A) (V : Subgroup X.F)
    [FiniteDimensional (RatFunc (Qb p)) (T.M V)] (n0 : ℕ), IsOpen (V : Set X.F) →
    ∃ (Y : AbsoluteGrothendieck.L0.Ctx p) (B : AbsoluteGrothendieck.L0.Arith Y) (T' : AbsoluteGrothendieck.CrossedProductTowers.Pre B) (pr : Y.F →* X.F)
      (j : T.KK →ₐ[RatFunc (Qb p)] T'.KK) (c0 : Fin Y.n), T'.Full ∧ AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p Y.ρ (Y.x c0) ∧ n0 ≤ Y.n ∧
      Y.g = FunctionFieldAdelesRiemannRoch.gen (Qb p) (T.M V) ∧ IsCurve1 p B.ρ1 Y.x Y.g ∧ Continuous pr ∧ pr.range = T.D ⊓ V ∧
      (∀ c : Fin Y.n, pr (Y.x c) = 1) ∧ (∀ (d : Y.F) (z : T.KK), j (T.a (pr d) z) = T'.a d (j z)) ∧
      (∀ z : T'.KK, z ∈ T'.M ⊤ ↔ ∃ a ∈ T.M V, j a = z) ∧
      ∀ e' : T'.E, ∃ e : T.E, (e : ArithSemidirectProduct A).left ∈ V ∧
        (((e : ArithSemidirectProduct A).right : A.G1) : padicAbsGaloisGroup p) = ((e' : AbsoluteGrothendieck.CrossedProductTowers.ArithSemidirectProduct₂ B).right : B.G1) ∧
        (∀ z : T.KK, j (T.act e z) = T'.act e' (j z)) ∧ ∀ d : Y.F,
          SemidirectProduct.inl (pr ((e' : AbsoluteGrothendieck.CrossedProductTowers.ArithSemidirectProduct₂ B).left * B.ρ1 (e' : AbsoluteGrothendieck.CrossedProductTowers.ArithSemidirectProduct₂ B).right d *
            (e' : AbsoluteGrothendieck.CrossedProductTowers.ArithSemidirectProduct₂ B).left⁻¹)) = (e : ArithSemidirectProduct A) * SemidirectProduct.inl (pr d) * (e : ArithSemidirectProduct A)⁻¹
def DifferentialInjective : Prop := ∀ (X : Base p) (A : Arith X) (T : Pre A) (V : Subgroup X.F), IsOpen (V : Set X.F) →
    ∀ w ∈ SurfaceWeightOneHoms A V, T.IsDifferentialFormOf V w 0 → ∀ v ∈ T.D ⊓ V, w v = 0
def FixedElementsStatement : Prop := ∀ (X : Base p) (A : Arith X) (T : Pre A), T.Tower → T.HasOpenGroup →
    ∃ N : Subgroup X.F, IsOpen (N : Set X.F) ∧ N ≤ T.D ∧ ∀ V : Subgroup X.F, IsOpen (V : Set X.F) → V.Normal →
      V ≤ N → ∀ z : T.KK, z ∈ T.M V ↔ z ∈ T.KY V
def LevelStatement : Prop := ∀ (X : Base p) (A : Arith X) (T : Pre A) (V : Subgroup X.F)
    [FiniteDimensional (RatFunc (Qb p)) (T.M V)] (m : ℕ) (w : Fin m → X.F → ℂ_[p]) (Ω : Type) [Field Ω] [CharZero Ω]
    [IsAlgClosed Ω] [Algebra (Qb p) Ω] (θ : Fin m → Ω) (Y : Finset (Fin m → Ω)) (g : Fin m → T.KK),
    IsOpen (V : Set X.F) → V ≤ T.D → (∀ z : T.KK, z ∈ T.M V ↔ z ∈ T.KY V) → Spn A V w →
    AlgebraicIndependent (Qb p) θ → Y.card + 2 ≤ 2 * gV X V → (∀ j : Fin m, T.IsDifferentialFormOf V (w j) (g j)) →
    (∀ io : T.KK →ₐ[Qb p] Ω, g ≠ 0 → ∑ j : Fin m, θ j * io (g j) = 0 →
      ∃ y ∈ Y, ∃ la : Ω, ∀ j : Fin m, io (g j) = la * y j) →
    FunctionFieldAdelesRiemannRoch.gen (Qb p) (T.M V) = gV X V ∧ Y.Nonempty ∧
      ∀ y ∈ Y, ∃ (io : T.KK →ₐ[Qb p] Ω) (la : Ω), la ≠ 0 ∧ ∀ j : Fin m, io (g j) = la * y j
def CurveUniqueness : Prop := ∀ (X : Base p) (A : Arith X), Pts A → OpenTowersSameCurves A
def RiemannHurwitzFormula : Prop := ∀ (X : Base p) (A : Arith X) (T : Pre A) (V : Subgroup X.F)
    [FiniteDimensional (RatFunc (Qb p)) (T.M ⊤)] [FiniteDimensional (RatFunc (Qb p)) (T.M V)], IsOpen (V : Set X.F) →
    (FunctionFieldAdelesRiemannRoch.gen (Qb p) (T.M V) : ℤ) - 1 = (T.D ⊓ V).relIndex T.D * ((FunctionFieldAdelesRiemannRoch.gen (Qb p) (T.M ⊤) : ℤ) - 1)
def FullTowerIsCurveTower : Prop := ∀ (X : Base p) (A : Arith X) (T : Pre A) [FiniteDimensional (RatFunc (Qb p)) (T.M ⊤)],
    T.E = ⊤ → FunctionFieldAdelesRiemannRoch.gen (Qb p) (T.M ⊤) ≤ X.g → IsCurve1 p A.ρ1 (nil X.F) X.g
def ChangeOfSection : Prop := ∀ (X X' : Base p) (A : Arith X) (A' : Arith X') (φ : X.F ≃* X'.F), Continuous φ →
    ProPCurveIsomorphisms.IsOpenOuterEquivariant p 1 A.ρ1 A'.ρ1 φ → (ExistsOpenTower A → ExistsOpenTower A') ∧ (Pts A → Pts A')
def NoNodeRestrictsToInertia : Prop := ∀ (X : Base p) (A : Arith X), NoStableNoncuspidalProcyclic p A.ρ1 (nil X.F) → NoStableMaximalProcyclicClass p X.ρ

end
end AbsoluteGrothendieck.ClosedSurfaceTowers
