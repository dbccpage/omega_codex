import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.NoNode.HyperplaneCocycleStatement

noncomputable section
namespace ProPGrothendieck.MetabelianQuotients
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ClassGroupPTorsion IntermediateField
open AbsoluteGrothendieck.L0 (Qb chi form GaussField₂)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Base Arith Ctx Mod Pt)
def D2 {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (V : Subgroup F) : Subgroup F :=
  ⁅⁅V, V⁆.topologicalClosure, ⁅V, V⁆.topologicalClosure⁆.topologicalClosure
def Z2 (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] : Set F := {z | ∀ y, z * y * z⁻¹ * y⁻¹ ∈ D2 (⊤ : Subgroup F)}
variable (p : ℕ) [Fact p.Prime]
def ProfiniteGroupLemma : Prop := ∀ (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  (g : ℕ) (a b : Fin g → (⊤ : Subgroup Q)), SurfSys p ⊤ g a b → ∀ z ∈ Z2 Q, ∀ l, IsHom p ⊤ l → l z = 0
def CocycleModuloGivesClass : Prop := ∀ (X : Ctx p) (M : Mod X) (z : Pt M) (L : Subfield z.G.CC) (x0 : z.G.CC)
    (F : Polynomial z.G.CC) (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F) (A : GaussFieldAbelConverse.GaussFieldArithmeticForm (z.G.ext hL))
    (res : isometricAutFixing A.H →* A.U) (cc : RingAut z.G.CC → X.F), A.io = z.G.io → GaussFieldAbelConverse.IsRes A res → z.Grp A.U →
    M.V = ⊤ →
    (∀ (σ τ : isometricAutFixing A.H) (u : X.H0), (u : padicInertiaSubgroup p) = res σ → ∃ n ∈ Z2 X.F, cc (σ * τ).1 = cc σ.1 * X.ρ u (cc τ.1) * n) →
    (∀ W : Subgroup X.F, IsOpen (W : Set X.F) → Z2 X.F ⊆ W → factorsThroughFiniteQuotient A.H fun σ => (QuotientGroup.mk (cc σ.1) : X.F ⧸ W)) →
    z.G.hy (fun δ => M.ab (cc δ.1)) ≠ 0 → (∀ k, ∑ j, z.G.θ j * z.G.frm (z.c j) (fun i => z.G.hy (fun δ => M.ab (cc δ.1)) i k) = 0) →
    ∃ x, z.Cl x ∧ z.eta x = - z.G.hy (fun δ => M.ab (cc δ.1))
section
variable (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M] [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]
def xM : M := algebraMap (RatFunc (Qb p)) M RatFunc.X
variable {M}
def LiesOverAndFixes₂ (σ : padicAbsGaloisGroup p) (τ : RingAut (AlgebraicClosure M)) (B : Finset (AlgebraicClosure M)) : Prop :=
  (∀ c, τ (algebraMap (Qb p) _ c) = algebraMap (Qb p) _ (σ c)) ∧ ∀ z ∈ B, τ z = z
def IsWeightOneUnramifiedHom (S : Finset (Place (Qb p) M)) {h : ℕ} (c : Fin h → ℂ_[p]) (P : GaM M → Fin h → ℤ_[p]) : Prop :=
  (∀ i, IsHom p ⊤ fun γ => P γ i) ∧ (∀ γ, FixesMaxProPUnramifiedOutside p S γ → P γ = 0) ∧ ∃ B, ∀ σ τ, LiesOverAndFixes₂ p σ τ B → ∀ γ γ' : GaM M,
    (∀ z, γ' (τ z) = τ (γ z)) → form c (P γ') = chi p σ * σ • form c (P γ)
def HasAssociatedForm {h : ℕ} (c : Fin h → ℂ_[p]) (P : GaM M → Fin h → ℤ_[p]) (g : M) : Prop :=
  CrossedProductTowers.LogFormPullbackAt p (algebraMap M (AlgebraicClosure M) (xM p M)) (fun (γ : GaM M) z => γ z) Set.univ c P ![1] ![algebraMap M _ g]
def tup {Ω : Type} [Field Ω] [Algebra (Qb p) Ω] {m : ℕ} (g : Fin m → M) (io : M →ₐ[Qb p] Ω) : (Fin m → Fin m → Ω) × (Fin m → Fin m → Fin m → Ω) :=
  (fun a b => io (g a / g b), fun j a b => io (dx (Qb p) M (g a / g b) / g j))
def Src {X : Base p} (A : Arith X) (Φ : RingAut (AlgebraicClosure M) → X.F) (B : Finset (AlgebraicClosure M)) : Prop :=
  (∀ (σ : A.G1) σ' τ τ', LiesOverAndFixes₂ p σ τ B → LiesOverAndFixes₂ p σ' τ' B → ∃ n ∈ Z2 X.F, Φ (τ * τ') = Φ τ * A.ρ1 σ (Φ τ') * n) ∧
  ∀ W : Subgroup X.F, IsOpen (W : Set X.F) → Z2 X.F ⊆ W → ∃ B', ∀ σ τ, LiesOverAndFixes₂ p σ τ B' → Φ τ ∈ W
variable (M)
def PointsAndDerivationsExist : Prop := (∃ (n : ℕ) (G : GaussField₂ p n) (io : AlgebraicClosure M →+* G.CC), (∀ s, io (algebraMap (Qb p) _ s) = G.io (algebraMap (Qb p) ℂ_[p] s)) ∧
    io (algebraMap M _ (xM p M)) ∉ G.C' ∧ isAlgebraicOverSubfield G.FF (io (algebraMap M _ (xM p M)))) ∧
  ∀ (n : ℕ) (G : GaussField₂ p n) (io : AlgebraicClosure M →+* G.CC), (∀ s, io (algebraMap (Qb p) _ s) = G.io (algebraMap (Qb p) ℂ_[p] s)) →
    io (algebraMap M _ (xM p M)) ∉ G.C' → isAlgebraicOverSubfield G.FF (io (algebraMap M _ (xM p M))) →
    (∃ q : G.De → GaM M, G.HoldsOnOpenGaussSubgroup fun σ => ∀ z, σ.1 (io z) = io (q σ z)) ∧
    (∀ B : Finset (AlgebraicClosure M), ∃ L x0 F, ∃ (hL : GaussFieldAbelConverse.GenOver G.FF L x0 F) (D : Fin n → G.CC → G.CC), isLogDerivations (G.ext hL) D ∧ ∀ z ∈ B, io z ∈ L) ∧
    ∀ L x0 F (hL : GaussFieldAbelConverse.GenOver G.FF L x0 F) D, isLogDerivations (G.ext hL) D → io (algebraMap M _ (xM p M)) ∈ L →
      (∃ k, D k (io (algebraMap M _ (xM p M))) ≠ 0) ∧
      (∀ z : M, io (algebraMap M _ z) ∈ L → ∀ k, D k (io (algebraMap M _ z)) = io (algebraMap M _ (dx (Qb p) M z)) * D k (io (algebraMap M _ (xM p M)))) ∧
      ∀ L' x1 F' (hL' : GaussFieldAbelConverse.GenOver G.FF L' x1 F') D', isLogDerivations (G.ext hL') D' → ∀ k, ∀ s ∈ L, s ∈ L' → D' k s = D k s
def WeightOneHomHasAssociatedForm : Prop := p ≠ 2 → ∀ (S : Finset (Place (Qb p) M)) h (c : Fin h → ℂ_[p]) P, IsWeightOneUnramifiedHom p S c P →
  (∃ g, HasAssociatedForm p c P g ∧ (S = ∅ → g ∈ FunctionFieldAdelesRiemannRoch.WW (0 : FunctionFieldAdelesRiemannRoch.Dv (Qb p) M))) ∧
  ∀ S' h' (c' : Fin h' → ℂ_[p]) P' g g', IsWeightOneUnramifiedHom p S' c' P' → HasAssociatedForm p c P g → HasAssociatedForm p c' P' g' → (g = g' ↔ ∀ γ, form c (P γ) = form c' (P' γ))
variable (M' : Type) [Field M'] [Algebra (RatFunc (Qb p)) M'] [FiniteDimensional (RatFunc (Qb p)) M'] [Algebra (Qb p) M'] [IsScalarTower (Qb p) (RatFunc (Qb p)) M']
def FunctionFieldMapCompatibility : Prop := ∀ (f : M' →ₐ[Qb p] M) (Θ : AlgebraicClosure M' ≃+* AlgebraicClosure M) (t : GaM M → GaM M'),
  (∀ z, Θ (algebraMap M' _ z) = algebraMap M _ (f z)) → (∀ γ z, Θ (t γ z) = γ (Θ z)) → ∀ h (c : Fin h → ℂ_[p]) P,
  (∀ S', IsWeightOneUnramifiedHom p S' c P → ∃ S, IsWeightOneUnramifiedHom p S c (P ∘ t)) ∧ ∀ g, HasAssociatedForm p c P g → HasAssociatedForm p c (P ∘ t) (f g * dx (Qb p) M (f (xM p M')))
def CanonicalFormsFieldLemma : Prop := 2 ≤ FunctionFieldAdelesRiemannRoch.gen (Qb p) M' → ∀ (m : ℕ) (g' : Fin m → M'),
  (Submodule.span (Qb p) (Set.range g') : Set M') = FunctionFieldAdelesRiemannRoch.WW (0 : FunctionFieldAdelesRiemannRoch.Dv (Qb p) M') →
  (∀ f f' : M' →ₐ[Qb p] M, (∀ j, f (g' j) * dx (Qb p) M (f (xM p M')) = f' (g' j) * dx (Qb p) M (f' (xM p M'))) → f = f') ∧
  ∀ (g : Fin m → M) (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra (Qb p) Ω] (θ : Fin m → Ω) (Y : Finset _), AlgebraicIndependent (Qb p) θ →
    Y.card + 2 ≤ 2 * FunctionFieldAdelesRiemannRoch.gen (Qb p) M' → 2 ≤ Module.finrank (Qb p) (Submodule.span (Qb p) (Set.range g)) →
    (∀ io ∈ TowerFormsPoints.HyperplanePointSet (Qb p) g' θ, tup p g' io ∈ Y) → (∀ io ∈ TowerFormsPoints.HyperplanePointSet (Qb p) g θ, tup p g io ∈ Y) →
    ∃ f : M' →ₐ[Qb p] M, ∀ j, g j = f (g' j) * dx (Qb p) M (f (xM p M'))
end
def HodgeTateMetabelianFormsLemma : Prop := ∀ (X : Base p) (A : Arith X), UniformWeights.HasHodgeTateMetabelianJets p X.ρ → ∃ (h m : ℕ) (ab : X.F → Fin h → ℤ_[p]) (c : Fin m → Fin h → ℂ_[p])
  (Ω : Type) (_ : Field Ω) (_ : CharZero Ω) (_ : IsAlgClosed Ω) (_ : Algebra (Qb p) Ω) (θ : Fin m → Ω) (Y : Finset _),
  (∀ i, IsHom p ⊤ fun v => ab v i) ∧ ClosedSurfaceTowers.Spn A ⊤ (fun j v => form (c j) (ab v)) ∧ AlgebraicIndependent (Qb p) θ ∧ Y.card + 2 ≤ 2 * X.g ∧
  ∀ (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M] [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]
    Φ B (P : GaM M → Fin h → ℤ_[p]) (g : Fin m → M), Src p A Φ B → (∀ γ : GaM M, (∀ z ∈ B, γ z = z) → P γ = ab (Φ γ.toRingEquiv)) →
    (∀ j, HasAssociatedForm p (c j) P (g j)) → g ≠ 0 → ∀ io ∈ TowerFormsPoints.HyperplanePointSet (Qb p) g θ, tup p g io ∈ Y
section
variable {k G : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
def IsMetabelianTower (T : BranchedGaloisCover k G) (N : Subgroup G) : Prop := ∃ (Q : Type) (_ : Group Q) (_ : TopologicalSpace Q) (_ : IsTopologicalGroup Q) (_ : CompactSpace Q)
  (_ : T2Space Q) (_ : TotallyDisconnectedSpace Q) (g : ℕ) (a b : Fin g → (⊤ : Subgroup Q)) (q : Q →* G) (U : BranchedGaloisCover k Q) (i : T.KK →ₐ[k] U.KK),
  IsOddProPSurfaceGroup p a b ∧ U.IsFreeOnPlacesWithGenus g ∧ Continuous q ∧ Function.Surjective q ∧ q.ker ≤ D2 (N.comap q) ∧ (∀ v z, i (T.af (q v) z) = U.af v (i z)) ∧
    ∀ y, y ∈ Set.range i ↔ ∀ v ∈ q.ker, U.af v y = y
def HasWeightOneOn (T : BranchedGaloisCover (Qb p) G) (V : Subgroup G) (w : G → ℂ_[p]) : Prop := ContinuousOn w V ∧ (∀ v ∈ V, ∀ v' ∈ V, w (v * v') = w v + w v') ∧
  ∃ B, ∀ (σ : padicAbsGaloisGroup p) τ κ, T.LiesOverWithActionFixing σ τ κ B → ∀ v ∈ V, w (κ v) = chi p σ * σ • w v
def InducesIdentityOnForms (T T' : BranchedGaloisCover (Qb p) G) (V : Subgroup G) (f : fx (Qb p) T'.af V →ₐ[Qb p] T.KK) : Prop := ∃ U ≤ V, IsOpen (U : Set G) ∧
  ∀ (Ω : Type) [Field Ω] (e : T.KK →+* Ω) (e' : T'.KK →+* Ω) (γ : RingAut Ω), (∀ z : fx (Qb p) T'.af V, e' z = e (f z)) →
    ∀ d ∈ U, ∀ d' ∈ V, (∀ z, γ (e z) = e (T.af d z)) → (∀ z, γ (e' z) = e' (T'.af d' z)) → ∀ w, HasWeightOneOn p T' V w → w d = w d'
end
variable (k k' G : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field k'] [CharZero k'] [IsAlgClosed k'] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
def WeightOneFormsGiveRegularForms : Prop := ∀ (T : BranchedGaloisCover (Qb p) G) (R : TowerInAlgebraicClosure₂ T), IsMetabelianTower p T ⊤ → 2 ≤ FunctionFieldAdelesRiemannRoch.gen (Qb p) R.M ∧ ∃ (h m : ℕ) (ab : G → Fin h → ℤ_[p]) (c : Fin m → Fin h → ℂ_[p])
  (g : Fin m → R.M), (∀ j, HasWeightOneOn p T ⊤ (fun v => form (c j) (ab v)) ∧ IsWeightOneUnramifiedHom p ∅ (c j) (ab ∘ R.π) ∧ HasAssociatedForm p (c j) (ab ∘ R.π) (g j)) ∧
    (Submodule.span (Qb p) (Set.range g) : Set R.M) = FunctionFieldAdelesRiemannRoch.WW (0 : FunctionFieldAdelesRiemannRoch.Dv (Qb p) R.M)
def IdentityMapExists : Prop := ∀ T T' : BranchedGaloisCover (Qb p) G, IsMetabelianTower p T' ⊤ → T.SmallAutomorphismsLiftToTowers p T' ℚ_[p] (Tr p) → ∃ f, InducesIdentityOnForms p T T' ⊤ f
def IdentityMapUnique : Prop := ∀ T T' : BranchedGaloisCover (Qb p) G, IsMetabelianTower p T' ⊤ → ∀ f f', InducesIdentityOnForms p T T' ⊤ f → InducesIdentityOnForms p T T' ⊤ f' → f = f'
def IdentityMapOnLevels : Prop := ∀ (T T' : BranchedGaloisCover (Qb p) G) (N V : Subgroup G), IsMetabelianTower p T' N → T.SmallAutomorphismsLiftToTowers p T' ℚ_[p] (Tr p) → N ≤ V → IsOpen (V : Set G) → ∃! f, InducesIdentityOnForms p T T' V f
def TowerTransportOfStructure : Prop := ∀ (T T' : BranchedGaloisCover (Qb p) G) (V V' : Subgroup G) (σ : padicAbsGaloisGroup p) τ τ' κ f, T.LiesOverWithActionFixing σ τ κ ∅ → T'.LiesOverWithActionFixing σ τ' κ ∅ → IsOpen (V : Set G) →
  (∀ v ∈ V, κ v ∈ V') → InducesIdentityOnForms p T T' V f → ∃ f', InducesIdentityOnForms p T T' V' f' ∧ ∀ (z : fx (Qb p) T'.af V) (z' : fx (Qb p) T'.af V'), (z' : T'.KK) = τ' z → f' z' = τ (f z)
def IsEquivariantOnFixedField (T T' : BranchedGaloisCover k G) (N : Subgroup G) (θ : fx k T'.af N →ₐ[k] T.KK) : Prop :=
  ∀ d (z z' : fx k T'.af N), (z' : T'.KK) = T'.af d z → θ z' = T.af d (θ z)
def MetabelianUniqueness : Prop := Nonempty (k →+* Qb p) → ∀ (T T' : BranchedGaloisCover k G) (N : Subgroup G) θ θ', IsMetabelianTower p T' ⊤ → N.Normal → IsClosed (N : Set G) →
  N ≤ (commutator G).topologicalClosure → IsEquivariantOnFixedField k G T T' N θ → IsEquivariantOnFixedField k G T T' N θ' → ∀ z, z.1 ∈ fx k T'.af ⊤ → θ z = θ' z
def MetabelianTowerConstantExtension : Prop := ∀ (ι : k →+* k') (T : BranchedGaloisCover k G) (U : BranchedGaloisCover k' G) J N, Nonempty (k' →+* Qb p) → T.Ext ι U J → (IsMetabelianTower p T N ↔ IsMetabelianTower p U N)
def SpecialisationLemma : Prop := ∀ (ι : k →+* k') (T T' : BranchedGaloisCover k G) (U U' : BranchedGaloisCover k' G) J J', T.Ext ι U J → T'.Ext ι U' J' →
  (Nonempty (fx k T'.af ⊤ →ₐ[k] fx k T.af ⊤) ↔ Nonempty (fx k' U'.af ⊤ →ₐ[k'] fx k' U.af ⊤))
variable (K : Type) [Field K] [Algebra K k] [Algebra.IsAlgebraic K k]
def SubPAdicReduction : Prop := IsSubPadic p K → (∃ s : Finset G, (Subgroup.closure (s : Set G)).topologicalClosure = ⊤) → ∀ T T' : BranchedGaloisCover k G, T.SmallAutomorphismsLiftToTowers p T' K (Tr p) →
  ∃ (k0 : Type) (_ : Field k0) (_ : CharZero k0) (_ : IsAlgClosed k0) (ι : k0 →+* k) (ι' : k0 →+* Qb p) (T0 T0' : BranchedGaloisCover k0 G) (U U' : BranchedGaloisCover (Qb p) G),
    (∃ J, T0.Ext ι T J) ∧ (∃ J, T0'.Ext ι T' J) ∧ (∃ J, T0.Ext ι' U J) ∧ (∃ J, T0'.Ext ι' U' J) ∧ U.SmallAutomorphismsLiftToTowers p U' ℚ_[p] (Tr p)
def MetabelianExistence : Prop := IsSubPadic p K → ∀ (T T' : BranchedGaloisCover k G) (N : Subgroup G), IsMetabelianTower p T' N → T.SmallAutomorphismsLiftToTowers p T' K (Tr p) → N.Normal → IsClosed (N : Set G) →
  N ≤ (commutator G).topologicalClosure → ∃ θ, IsEquivariantOnFixedField k G T T' N θ
end ProPGrothendieck.MetabelianQuotients
