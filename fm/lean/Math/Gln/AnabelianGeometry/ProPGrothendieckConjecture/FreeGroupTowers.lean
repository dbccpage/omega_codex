import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupStatement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MetabelianQuotients
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.JetStatements

noncomputable section
namespace ProPGrothendieck.FreeGroupTowers
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ClassGroupPTorsion IntermediateField ProPGrothendieck.MetabelianQuotients
open AbsoluteGrothendieck.L0 (Qb chi form)
variable (p : ℕ) [Fact p.Prime]
section
variable {k G : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group G] [TopologicalSpace G]
variable (G) in
def Fr (r : ℕ) : Prop := p ≠ 2 ∧ ProP p G ∧ 2 ≤ r ∧ ∃ e, FreeSys p (⊤ : Subgroup G) r e
abbrev rk (V : Subgroup G) (r : ℕ) : ℕ := V.index * (r - 1) + 1
def Max (T : BranchedGaloisCover k G) (r : ℕ) : Prop := ∃ (n : ℕ) (S : Finset (Place k T.KK)), IsFunctionFieldOfGenus k (fx k T.af ⊤) n ∧ S.Nonempty ∧ 2 * n + S.card ≤ r + 1 ∧
  ∀ O d, d ≠ 1 → ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af d O O → ∃ O0 ∈ S, ∃ f, ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af f O0 O
def Sol (T : BranchedGaloisCover k G) (r : ℕ) (K1 : IntermediateField k T.KK) : Prop :=
  ∃ (T1 : BranchedGaloisCover k G) (θ : T1.KK →ₐ[k] T.KK), Max T1 r ∧ T1.Mor T θ ∧ θ.fieldRange = K1
def Unr (T : BranchedGaloisCover k G) : Prop := ∀ (O : Place k T.KK) d, ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af d O O → d = 1
def HoldsForCofinalOpenNormal (P : Subgroup G → Prop) : Prop := ∀ N : Subgroup G, IsOpen (N : Set G) → ∃ V ≤ N, IsOpen (V : Set G) ∧ V.Normal ∧ P V
def Fam (T : BranchedGaloisCover k G) (b : Subgroup G → ℕ → Prop) (Y : OpenNormalSubgroup G → IntermediateField k T.KK) : Prop := Antitone Y ∧
  (∀ V d, ∀ z ∈ Y V, T.af d z ∈ Y V ∧ (d ∈ V → T.af d z = z)) ∧ ∃ V0 : OpenNormalSubgroup G, ∀ N : OpenNormalSubgroup G, ∃ V ≤ N,
    (∀ d ∈ V0, (∀ z ∈ Y V, T.af d z = z) → d ∈ V) ∧ ∃ n, b V.toSubgroup n ∧ IsFunctionFieldOfGenus k (Y V) n
def InertiaActsOnTopPowerTower (T : BranchedGaloisCover k G) (ι : k →+* Qb p) (V : Subgroup G) (n w : ℕ) : Prop := ∃ B, ∀ σ ∈ padicInertiaSubgroup p, ∀ σ0 τ κ, (∀ c, ι (σ0 c) = σ (ι c)) →
  T.LiesOverWithActionFixing σ0 τ κ B → ActsOnExteriorPowerBy p V n κ ((padicCyclotomicChar σ : ℤ_[p]ˣ) ^ w)
variable (T : BranchedGaloisCover (Qb p) G)
def Dim (V : Subgroup G) (w : ℕ) : Prop := ∃ u : Fin w → G → ℂ_[p], (∀ i, HasWeightOneOn p T V (u i)) ∧
  ∀ c : Fin w → Qb p, (∀ v ∈ V, ∑ i, algebraMap (Qb p) ℂ_[p] (c i) * u i v = 0) → c = 0
def Del (δ : Subgroup G → (G → ℂ_[p]) → T.KK) : Prop := ∀ V : Subgroup G, IsOpen (V : Set G) →
  (∀ w, HasWeightOneOn p T V w → δ V w ∈ fx (Qb p) T.af V ∧ (δ V w = 0 ↔ ∀ v ∈ V, w v = 0) ∧
    (∀ w' (s : Qb p), HasWeightOneOn p T V w' → δ V (fun v => w v + algebraMap (Qb p) ℂ_[p] s * w' v) = δ V w + s • δ V w') ∧
    ∀ (N : Subgroup G) d, IsOpen (N : Set G) → (∀ v ∈ N, d⁻¹ * v * d ∈ V) →
      HasWeightOneOn p T N (fun v => w (d⁻¹ * v * d)) ∧ δ N (fun v => w (d⁻¹ * v * d)) = T.af d (δ V w)) ∧
  ∃ (T1 : BranchedGaloisCover (Qb p) V) (i : T1.KK →ₐ[Qb p] T.KK) (R : TowerInAlgebraicClosure₂ T1) (u : T.KK), Quo T V (MonoidHom.id V) T1 i ∧ u ≠ 0 ∧
    ∀ h (c : Fin h → ℂ_[p]) (ab : G → Fin h → ℤ_[p]), (∀ i, IsHom p V fun v => ab v i) → HasWeightOneOn p T V (fun v => form c (ab v)) →
      ∃ g, HasAssociatedForm p c (fun γ => ab (R.π γ)) g ∧ δ V (fun v => form c (ab v)) = i (R.j g) * u
def W1 {G1 : Subgroup (padicAbsGaloisGroup p)} (ρ1 : G1 →* MulAut G) (w : G → ℂ_[p]) : Prop := Continuous w ∧ (∀ v v', w (v * v') = w v + w v') ∧
  ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ σ : G1, (σ : padicAbsGaloisGroup p) ∈ U → ∀ v, w (ρ1 σ v) = chi p σ * (σ : padicAbsGaloisGroup p) • w v
end
variable (k k' G : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field k'] [CharZero k'] [IsAlgClosed k'] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (r : ℕ)
def FreeGroupClasses : Prop := Fr p G r → ∀ (G1 : Subgroup (padicAbsGaloisGroup p)) (H0 : Subgroup (padicInertiaSubgroup p)) (ρ1 : G1 →* MulAut G) (ρ : H0 →* MulAut G), CurveSurfaceGroup.Act p ρ1 ρ →
  FreeProPHodgeTateWeights.openSubgroupHomologyHodgeTate p H0 G ρ → CuspedSurfaceGroupWeights.OnlyWeightsZeroOne p ρ → UniformWeights.HasHodgeTateMetabelianJets p ρ → (∃ w, W1 p ρ1 w ∧ w ≠ 0) → ∃ (h m : ℕ) (ab : G → Fin h → ℤ_[p]) (c : Fin m → Fin h → ℂ_[p])
  (Ω : Type) (_ : Field Ω) (_ : CharZero Ω) (_ : IsAlgClosed Ω) (_ : Algebra (Qb p) Ω) (θ : Fin m → Ω) (Y : Finset _),
  (∀ i, IsHom p ⊤ fun v => ab v i) ∧ (∀ j, W1 p ρ1 fun v => form (c j) (ab v)) ∧
  (∀ w, W1 p ρ1 w → ∃ s : Fin m → Qb p, ∀ v, w v = ∑ j, algebraMap (Qb p) ℂ_[p] (s j) * form (c j) (ab v)) ∧ AlgebraicIndependent (Qb p) θ ∧ Y.card < r ∧
  ∀ (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M] [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]
    (Φ : RingAut (AlgebraicClosure M) → G) B (P : GaM M → Fin h → ℤ_[p]) (g : Fin m → M),
    (∀ (σ : G1) σ' τ τ', LiesOverAndFixes₂ p σ τ B → LiesOverAndFixes₂ p σ' τ' B → Φ (τ * τ') = Φ τ * ρ1 σ (Φ τ')) →
    (∀ W : Subgroup G, IsOpen (W : Set G) → ∃ B', ∀ σ τ, LiesOverAndFixes₂ p σ τ B' → Φ τ ∈ W) →
    (∀ γ : GaM M, (∀ z ∈ B, γ z = z) → P γ = ab (Φ γ.toRingEquiv)) → (∀ j, HasAssociatedForm p (c j) P (g j)) → g ≠ 0 → ∀ io ∈ TowerFormsPoints.HyperplanePointSet (Qb p) g θ, tup p g io ∈ Y
def JetWeightRange : Prop := Fr p G r → ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (ρ : H0 →* MulAut G), FreeProPHodgeTateWeights.isJointlyContinuousAction p H0 G ρ → FreeProPHodgeTateWeights.openSubgroupHomologyHodgeTate p H0 G ρ → CuspedSurfaceGroupWeights.OnlyWeightsZeroOne p ρ →
  UniformWeights.HasHodgeTateMetabelianJets p ρ → ClosedSurfaceGroupGalois.L0.JetsHodgeTate p ρ ⊥
def FreeProPSchreierTorsionFree : Prop := Fr p G r → (∀ d : G, IsOfFinOrder d → d = 1) ∧ (∃ s : Finset G, (Subgroup.closure (s : Set G)).topologicalClosure = ⊤) ∧
  ∀ V : Subgroup G, IsOpen (V : Set G) → Fr p V (rk V r)
def FreeTowerSectionProperty : Prop := Fr p G r → ∀ (T : BranchedGaloisCover (Qb p) G) (B : Finset T.KK), T.SmallAutomorphismsLiftToTowers p T ℚ_[p] (Tr p) →
  ∃ (G1 : Subgroup (padicAbsGaloisGroup p)) (H0 : Subgroup (padicInertiaSubgroup p)) (ρ1 : G1 →* MulAut G) (ρ : H0 →* MulAut G) (s : G1 →* RingAut T.KK),
    CurveSurfaceGroup.Act p ρ1 ρ ∧ IsContinuousActionFixing p T ρ1 s B ∧ FreeProPHodgeTateWeights.openSubgroupHomologyHodgeTate p H0 G ρ ∧ CuspedSurfaceGroupWeights.OnlyWeightsZeroOne p ρ ∧ UniformWeights.HasHodgeTateMetabelianJets p ρ ∧ ∀ w, W1 p ρ1 w ↔ HasWeightOneOn p T ⊤ w
def DL : Prop := Fr p G r → ∀ T : BranchedGaloisCover (Qb p) G, T.SmallAutomorphismsLiftToTowers p T ℚ_[p] (Tr p) → ∃ δ, Del p T δ
def FreeTowerWeightOneDimension : Prop := Fr p G r → ∀ (T : BranchedGaloisCover (Qb p) G) δ (V : Subgroup G), T.SmallAutomorphismsLiftToTowers p T ℚ_[p] (Tr p) → Del p T δ → IsOpen (V : Set G) → Dim p T V 1 →
  ∃ (m : ℕ) (w : Fin m → G → ℂ_[p]) (Ω : Type) (_ : Field Ω) (_ : CharZero Ω) (_ : IsAlgClosed Ω) (_ : Algebra (Qb p) Ω) (θ : Fin m → Ω)
    (Y : Finset (Fin m → Ω)), (∀ j, HasWeightOneOn p T V (w j)) ∧ (∀ u, HasWeightOneOn p T V u → δ V u ∈ Submodule.span (Qb p) (Set.range fun j => δ V (w j))) ∧
    AlgebraicIndependent (Qb p) θ ∧ Y.card < rk V r ∧
    ∀ φ : T.KK →ₐ[Qb p] Ω, ∑ j, θ j * φ (δ V (w j)) = 0 → ∃ y ∈ Y, ∃ la : Ω, ∀ j, φ (δ V (w j)) = la * y j
def DeterminantWeightExists : Prop := Fr p G r → ∀ (T : BranchedGaloisCover (Qb p) G) (V : Subgroup G), T.SmallAutomorphismsLiftToTowers p T ℚ_[p] (Tr p) → IsOpen (V : Set G) →
  ∃ w ≤ rk V r, (∀ w', Dim p T V w' ↔ w' ≤ w) ∧ ∀ w', InertiaActsOnTopPowerTower p T (RingHom.id _) V (rk V r) w' ↔ w' = w
def CliffordRefinedBound : Prop := ∀ (M : Type) [Field M] [Algebra k M] (n m : ℕ) (f : Fin m → M), IsFunctionFieldOfGenus k M n → 5 ≤ m → LinearIndependent k f →
  adjoin k {z : M | ∃ i j, z = f i / f j} = ⊤ → (FunctionFieldAdelesRiemannRoch.sysDeg k f + 2 ≤ 2 * m → (n : ℤ) + m ≤ FunctionFieldAdelesRiemannRoch.sysDeg k f + 2) ∧
    (FunctionFieldAdelesRiemannRoch.sysDeg k f + 1 = 2 * m → n + 2 ≤ 2 * m)
def FreeTowerLevelFamilyExists : Prop := Fr p G r → ∀ T : BranchedGaloisCover (Qb p) G, T.SmallAutomorphismsLiftToTowers p T ℚ_[p] (Tr p) →
  ((HoldsForCofinalOpenNormal fun V => ∃ w, rk V r < 2 * w ∧ Dim p T V w) → ∃ Y, Fam T (fun V n => 2 * n ≤ rk V r + 1) Y) ∧
  ((HoldsForCofinalOpenNormal fun V => ∃ w, rk V r ≤ 2 * w ∧ Dim p T V w) → ∃ Y, Fam T (fun V n => n < rk V r) Y)
def FreeGaloisSubtowerOfLevelFamily : Prop := Fr p G r → ∀ (T : BranchedGaloisCover k G) b Y, Fam T b Y → ∃ (T1 : BranchedGaloisCover k G) (θ : T1.KK →ₐ[k] T.KK), T1.Mor T θ ∧ (Unr T → Unr T1) ∧
  HoldsForCofinalOpenNormal fun V => ∃ n, b V n ∧ IsFunctionFieldOfGenus k (fx k T1.af V) n
def FreeTowerCupProductsVanish : Prop := Fr p G r → Nonempty (k →+* Qb p) → ∀ (T : BranchedGaloisCover k G) (V : Subgroup G) n, Unr T → IsOpen (V : Set G) → IsFunctionFieldOfGenus k (fx k T.af V) n → rk V r ≤ n
def LowGenusFreeTowerIsMaximal : Prop := Fr p G r → Nonempty (k →+* Qb p) → ∀ T : BranchedGaloisCover k G, (HoldsForCofinalOpenNormal fun V => ∃ n, 2 * n ≤ rk V r + 1 ∧ IsFunctionFieldOfGenus k (fx k T.af V) n) → Max T r
def FreeTowerIsLargest : Prop := Fr p G r → Nonempty (k →+* Qb p) → ∀ T : BranchedGaloisCover k G, Max T r → Cof p T ∧
  ∀ R : TowerInAlgebraicClosure₂ T, ∃ S : Finset (Place k R.M), ∀ γ, R.π γ = 1 ↔ FixesMaxProPUnramifiedOutside p S γ
def FreeTowerSolutionStable : Prop := Fr p G r → ∀ (T : BranchedGaloisCover (Qb p) G) K1, Sol T r K1 → T.SmallAutomorphismsLiftToTowers p T ℚ_[p] (Tr p) ∧
  (∃ B, ∀ (σ : padicAbsGaloisGroup p) τ κ, T.LiesOverWithActionFixing σ τ κ B → ∀ z, τ z ∈ K1 ↔ z ∈ K1) ∧
  ∃ N : Subgroup G, IsOpen (N : Set G) ∧ ∀ V ≤ N, IsOpen (V : Set G) → ∃ w, rk V r < 2 * w ∧ Dim p T V w
def FreeTowerSolutionUnique : Prop := Fr p G r → Nonempty (k →+* Qb p) → ∀ (T : BranchedGaloisCover k G) K1 K2, Sol T r K1 → Sol T r K2 → K1 = K2
def FreeSolutionsMoveAlongTwist : Prop := ∀ (T : BranchedGaloisCover k G) σ τ κ B K1, T.LiesOverWithActionFixing σ τ κ B → Sol T r K1 → ∃ K2, Sol T r K2 ∧ ∀ z, τ z ∈ K2 ↔ z ∈ K1
def FreeTowerConstantExtension : Prop := ∀ (ι : k →+* k') (T : BranchedGaloisCover k G) (U : BranchedGaloisCover k' G) J, T.Ext ι U J → (Max T r ↔ Max U r) ∧ (Unr T ↔ Unr U) ∧
  (∀ K1, Sol T r K1 → Sol U r (adjoin k' (J '' K1))) ∧ ((∃! K1, Sol U r K1) → ∃ K1, Sol T r K1)
variable (K : Type) [Field K] [Algebra K k] [Algebra.IsAlgebraic K k]
def LocalFreeTowerTheorem : Prop := Fr p G r → ∀ (ι : k →+* Qb p) (T : BranchedGaloisCover k G), FiniteDimensional ℚ_[p] (adjoin ℚ_[p] (Set.range fun c : K => ι (algebraMap K k c))) →
  T.SmallAutomorphismsLiftToTowers p T K (Tr p) → (∀ V : Subgroup G, IsOpen (V : Set G) → ∃! w, InertiaActsOnTopPowerTower p T ι V (rk V r) w) ∧
  ((HoldsForCofinalOpenNormal fun V => ∃ w, rk V r < 2 * w ∧ InertiaActsOnTopPowerTower p T ι V (rk V r) w) → ∃ K1, Sol T r K1) ∧
  (∀ K1, Sol T r K1 → ∃ N : Subgroup G, IsOpen (N : Set G) ∧ ∀ V ≤ N, IsOpen (V : Set G) → ∃ w, rk V r < 2 * w ∧ InertiaActsOnTopPowerTower p T ι V (rk V r) w) ∧
  ((HoldsForCofinalOpenNormal fun V => ∃ w, rk V r ≤ 2 * w ∧ InertiaActsOnTopPowerTower p T ι V (rk V r) w) → ¬ Unr T)
def SubPadicFreeTowerProperty : Prop := Fr p G r → IsSubPadic p K → ∀ (T : BranchedGaloisCover k G) (P : Subgroup G → ℕ → Prop), (HoldsForCofinalOpenNormal fun V => ∃ w, rk V r < 2 * w ∧ P V w) →
  T.SmallAutomorphismsLiftToTowers p T K (fun u κ => ∀ V w, P V w → ∃ y, ActsOnExteriorPowerBy p V (rk V r) κ y ∧ y ^ (p - 1) = (u ^ w) ^ (p - 1)) → ∃ K1, Sol T r K1
def FreeTowerOpenSubgroupExtension : Prop := Fr p G r → IsSubPadic p K → ∀ (D : Subgroup G) (T1 : BranchedGaloisCover k D), IsOpen (D : Set G) → Max T1 (rk D r) →
  (∀ (B : Finset T1.KK) (N : Subgroup G) (d : G), IsOpen (N : Set G) → ∃ c : Finset k, ∀ σ : k ≃ₐ[K] k, (∀ x ∈ c, σ x = x) →
    ∃ (τ : RingAut T1.KK) (κ : MulAut G) (κ' : MulAut D), T1.LiesOverWithActionFixing σ τ κ' B ∧ (∀ v : D, (κ' v : G) = κ v) ∧ d * (κ d)⁻¹ ∈ N) →
  ∃ (T0 : BranchedGaloisCover k G) (e : T1.KK ≃ₐ[k] T0.KK), Max T0 r ∧ ∀ (v : D) z, e (T1.af v z) = T0.af v (e z)
def FreeTowerEquivarianceExtends : Prop := Nonempty (k →+* Qb p) → ∀ (D : Subgroup G) (T T' : BranchedGaloisCover k G) (σ : k → k) (τ : T.KK ≃+* T'.KK) (κ : MulAut G), IsOpen (D : Set G) → Cof p T →
  (∀ c, τ (algebraMap k _ c) = algebraMap k _ (σ c)) → (∀ v ∈ D, ∀ z, τ (T.af v z) = T'.af (κ v) (τ z)) → ∀ d z, τ (T.af d z) = T'.af (κ d) (τ z)
def FreeQuotientOverAlgebraicClosure : Prop := Fr p G r → ∀ (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [CharZero (algebraicClosure K Ω)]
  [IsAlgClosed (algebraicClosure K Ω)] (L : IntermediateField K Ω) C (h : Ge L →* G), Cv L C → IsStableUnramifiedProPQuotient L C p h → Nonempty (algebraicClosure K Ω →+* Qb p) →
  ∀ T e, Rep L h T e → (Max T r ↔ ∃ D : Set (ValuationSubring L), D.Finite ∧ h.ker = MaxProPUnramifiedKernel L D p)
def FreeExtensionSubPadicProperty : Prop := ForallFreeProPExtension fun p _ K Ω _ _ _ _ _ L _ _ _ r j φ => IsSubPadic p K → ∀ [CharZero (algebraicClosure K Ω)] [IsAlgClosed (algebraicClosure K Ω)]
  (h : Ge L →* φ.range.comap j) T e, (∀ s, j (h s) = φ s.1) → Rep L h T e → (Ce p j φ ↔ ∃ K1, Sol T (rk (φ.range.comap j) r) K1)
def CharacterOnTopExteriorPower : Prop := ForallFreeProPExtension fun p _ _ Ω Q _ _ _ _ L _ _ _ r j φ => ∀ O : Subgroup Q, IsOpen (O : Set Q) → (O.map j).Normal →
  ∃ η : (Ω ≃ₐ[L] Ω) →* ℤ_[p]ˣ, Continuous η ∧ Ge L ≤ η.ker ∧ ∀ s (c : Q → Q) u, (∀ x, j (c x) = φ s * j x * (φ s)⁻¹) → (ActsOnExteriorPowerBy p O (rk O r) c u ↔ u = η s)
end ProPGrothendieck.FreeGroupTowers
