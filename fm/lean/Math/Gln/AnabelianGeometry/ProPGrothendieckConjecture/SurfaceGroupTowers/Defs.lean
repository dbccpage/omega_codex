import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.SectionStatements

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy)
structure TowerInAlgebraicClosure₂ {k Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q] (T : BranchedGaloisCover k Q) where
  M : Type
  [iF : Field M]
  [iR : Algebra (RatFunc k) M]
  [iD : FiniteDimensional (RatFunc k) M]
  [iA : Algebra k M]
  [iS : IsScalarTower k (RatFunc k) M]
  j : M →ₐ[k] T.KK
  ι : T.KK →+* AlgebraicClosure M
  π : GaM M →* Q
  rng : j.fieldRange = fx k T.af ⊤
  fix : ∀ z, z ∈ Set.range j ↔ ∀ d, T.af d z = z
  ovr : ∀ m, ι (j m) = algebraMap M (AlgebraicClosure M) m
  cont : Continuous π
  surj : Function.Surjective π
  eqv : ∀ γ z, ι (T.af (π γ) z) = γ (ι z)
  img : ∀ w, w ∈ Set.range ι ↔ ∀ γ, π γ = 1 → γ w = w
attribute [instance] TowerInAlgebraicClosure₂.iF TowerInAlgebraicClosure₂.iR TowerInAlgebraicClosure₂.iD TowerInAlgebraicClosure₂.iA TowerInAlgebraicClosure₂.iS
variable (p : ℕ) [Fact p.Prime]
def openSubgroupsFiniteConstants : Prop := (∀ c : Finset (Qb p), ∃ G : Subgroup (padicAbsGaloisGroup p), IsOpen (G : Set (padicAbsGaloisGroup p)) ∧ ∀ σ, σ ∈ G ↔ ∀ x ∈ c, σ x = x) ∧
  ∀ G : Subgroup (padicAbsGaloisGroup p), IsOpen (G : Set (padicAbsGaloisGroup p)) → ∃ c : Finset (Qb p), ∀ σ : padicAbsGaloisGroup p, (∀ x ∈ c, σ x = x) → σ ∈ G
def cuspidalSectionExists : Prop := p ≠ 2 → ∀ (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
  [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M] (S : Finset (Place (Qb p) M)) (B : Finset (AlgebraicClosure M))
  (G2 : Subgroup (padicAbsGaloisGroup p)), IsOpen (G2 : Set (padicAbsGaloisGroup p)) →
  ∃ (S' : Finset (Place (Qb p) M)) (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E)
    (_ : T2Space E) (_ : TotallyDisconnectedSpace E) (π : GaM M →* E) (G : Subgroup (padicAbsGaloisGroup p)) (s : G →* RingAut (AlgebraicClosure M))
    (H : Subgroup (padicInertiaSubgroup p)) (ρ1 : G →* MulAut E) (ρ : H →* MulAut E), S ⊆ S' ∧ CurveSurfaceGroup.Grp p S' π ∧ G ≤ G2 ∧ CurveSurfaceGroup.Act p ρ1 ρ ∧
    CurveSurfaceGroup.Sec p M s ∧ (∀ σ : G, ∀ z ∈ B, s σ z = z) ∧ CurveSurfaceGroup.IsConjugationAction₂ p s π ρ1 ∧ UniformWeights.HasHodgeTateMetabelianJets p ρ ∧ OnlyWeightsZeroOne p ρ ∧
    ∀ U : Subgroup E, IsOpen (U : Set E) → CurveSurfaceGroup.HasHodgeTateWeightsLeOne p ρ U
variable (k Q : Type) [Field k] [CharZero k] [IsAlgClosed k]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q))
def liftsDifferByInner : Prop := ∀ T : BranchedGaloisCover k Q, ∃ B0 : Finset T.KK, IntermediateField.adjoin k (B0 : Set T.KK) = fx k T.af ⊤ ∧
  ∀ σ τ τ' κ κ', T.LiesOverWithActionFixing σ τ κ B0 → T.LiesOverWithActionFixing σ τ' κ' B0 → (∃ u, τ' = T.af u * τ ∧ ∀ y, κ' y = u * κ y * u⁻¹) ∧
    ∀ u, ActsOnSecondHomologyBy p a b κ u ↔ ActsOnSecondHomologyBy p a b κ' u
def towerRepresentationExists : Prop := ∀ T : BranchedGaloisCover k Q, Nonempty (TowerInAlgebraicClosure₂ T) ∧ ∀ R : TowerInAlgebraicClosure₂ T, ProP p Q → (∃ S : Finset (Place k R.M), ∀ γ, FixesMaxProPUnramifiedOutside p S γ → R.π γ = 1) ∧
  ∀ n, T.IsFreeOnPlacesWithGenus n → FunctionFieldAdelesRiemannRoch.gen k R.M = n ∧ ∀ γ, FixesMaxProPUnramifiedOutside p (∅ : Finset (Place k R.M)) γ → R.π γ = 1
def towerMapsRestrictExtend : Prop := ∀ (T T' : BranchedGaloisCover k Q) (R : TowerInAlgebraicClosure₂ T) (R' : TowerInAlgebraicClosure₂ T'),
  (∀ (s : RingAut (AlgebraicClosure R.M)), (∀ w, s w ∈ (algebraMap R.M _).range ↔ w ∈ (algebraMap R.M (AlgebraicClosure R.M)).range) →
    (∀ w, s w ∈ Set.range R.ι ↔ w ∈ Set.range R.ι) → ∃ (τ : RingAut T.KK) (κ : MulAut Q), (∀ z, R.ι (τ z) = s (R.ι z)) ∧
      (∀ d z, τ (T.af d z) = T.af (κ d) (τ z)) ∧ ∀ γ γ' : GaM R.M, (∀ w, γ' (s w) = s (γ w)) → R.π γ' = κ (R.π γ)) ∧
  (∀ (s : RingAut (AlgebraicClosure R.M)) (τ : RingAut T.KK) (κ : MulAut Q), (∀ d z, τ (T.af d z) = T.af (κ d) (τ z)) →
    (∀ m, s (R.ι (R.j m)) = R.ι (τ (R.j m))) → ∀ w, s w ∈ Set.range R.ι ↔ w ∈ Set.range R.ι) ∧
  ∀ e : T.KK ≃+* T'.KK, ∃ Ψ : AlgebraicClosure R.M ≃+* AlgebraicClosure R'.M, ∀ z, Ψ (R.ι z) = R'.ι (e z)
def fullTowerSemilinearStable : Prop := IsOddProPSurfaceGroup p a b → ∀ (T : BranchedGaloisCover (Qb p) Q) (Ω : Type) [Field Ω] (e : T.KK →+* Ω) (s : RingAut Ω) (σ : Qb p ≃+* Qb p), T.IsFreeOnPlacesWithGenus g →
  (∀ c, s (e (algebraMap (Qb p) T.KK c)) = e (algebraMap (Qb p) T.KK (σ c))) →
  (∀ w, s w ∈ e '' fx (Qb p) T.af ⊤ ↔ w ∈ e '' fx (Qb p) T.af ⊤) → ∀ w, s w ∈ Set.range e ↔ w ∈ Set.range e
def fullTowerOfCompleteCurve : Prop := IsOddProPSurfaceGroup p a b → ∀ (T : BranchedGaloisCover (Qb p) Q) (R : TowerInAlgebraicClosure₂ T) (B : Finset T.KK), T.IsFreeOnPlacesWithGenus g →
  ∃ (G1 : Subgroup (padicAbsGaloisGroup p)) (ρ1 : G1 →* MulAut Q) (α : G1 →* RingAut R.M) (ε : ℕ → Qb p), IsOpen (G1 : Set (padicAbsGaloisGroup p)) ∧
    ProPCurveIsomorphisms.IsCurveW p ρ1 (Fin.elim0 : Fin 0 → Q) g R.M Fin.elim0 ∅ R.π α ε ∧ ∀ σ : G1, ∃ τ, T.LiesOverWithActionFixing (σ : padicAbsGaloisGroup p) τ (ρ1 σ) B
def fullTowerH2Character : Prop := IsOddProPSurfaceGroup p a b → ∀ T : BranchedGaloisCover (Qb p) Q, T.IsFreeOnPlacesWithGenus g →
  ∃ B, ∀ (σ : padicAbsGaloisGroup p) τ κ, T.LiesOverWithActionFixing σ τ κ B → ActsOnSecondHomologyBy p a b κ (padicCyclotomicChar σ : ℤ_[p]ˣ)
def hypothesesPassToEquivariantQuotient : Prop := IsOddProPSurfaceGroup p a b → ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
  [TotallyDisconnectedSpace E] (q : E →* Q) (G : Subgroup (padicAbsGaloisGroup p)) (H : Subgroup (padicInertiaSubgroup p)) (ρ1' : G →* MulAut E) (ρ' : H →* MulAut E)
  (ρ1 : G →* MulAut Q), Continuous q → Function.Surjective q → (∀ σ z, q (ρ1' σ z) = ρ1 σ (q z)) → CurveSurfaceGroup.Act p ρ1' ρ' → UniformWeights.HasHodgeTateMetabelianJets p ρ' →
  OnlyWeightsZeroOne p ρ' → (∀ U : Subgroup E, IsOpen (U : Set E) → CurveSurfaceGroup.HasHodgeTateWeightsLeOne p ρ' U) →
  ∃ ρ : H →* MulAut Q, CurveSurfaceGroup.Act p ρ1 ρ ∧ GalHypS p H Q ρ ∧ OnlyWeightsZeroOne p ρ ∧ UniformWeights.HasHodgeTateMetabelianJets p ρ
def formFamilyNatural : Prop := IsOddProPSurfaceGroup p a b → ∀ (G1 : Subgroup (padicAbsGaloisGroup p)) (H0 : Subgroup (padicInertiaSubgroup p)) (ρ1 : G1 →* MulAut Q) (ρ : H0 →* MulAut Q),
  CurveSurfaceGroup.Act p ρ1 ρ → GalHypS p H0 Q ρ → OnlyWeightsZeroOne p ρ → UniformWeights.HasHodgeTateMetabelianJets p ρ → InertiaProjectiveLifting.ActsOnFormByCyclotomicChar p ρ a b →
  ∀ (T : BranchedGaloisCover (Qb p) Q) (r : G1 →* RingAut T.KK), IsContinuousActionFixing p T ρ1 r ∅ → ∃ Y, T.Fam g Y ∧
    ∀ (T1 : BranchedGaloisCover (Qb p) Q) (r1 : G1 →* RingAut T1.KK) (θ : T1.KK →ₐ[Qb p] T.KK), IsContinuousActionFixing p T1 ρ1 r1 ∅ → T1.Mor T θ →
      ∃ Y1, T1.Fam g Y1 ∧ ∀ V, (Y1 V).map θ = Y V
def surfaceGroupTowerExample : Prop := p ≠ 2 → ∀ g, 2 ≤ g → ∃ (Q : Type) (_ : Group Q) (_ : TopologicalSpace Q) (_ : IsTopologicalGroup Q) (_ : CompactSpace Q)
  (_ : T2Space Q) (_ : TotallyDisconnectedSpace Q) (a b : Fin g → (⊤ : Subgroup Q)) (T : BranchedGaloisCover (Qb p) Q),
  IsOddProPSurfaceGroup p a b ∧ T.IsFreeOnPlacesWithGenus g ∧ T.Sol g ⊤ ∧ T.SmallAutomorphismsLiftToTowers p T ℚ_[p] (Tr p) ∧ T.Mvd p a b (RingHom.id _)
end ProPGrothendieck
