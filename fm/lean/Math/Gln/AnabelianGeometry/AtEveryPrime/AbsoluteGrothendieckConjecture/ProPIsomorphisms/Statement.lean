import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusBound.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPCurveGroup.Statement

namespace AbsoluteGrothendieck.ProPCurveIsomorphisms
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.ClassGroupPTorsion

noncomputable section
variable (p : ℕ) [Fact p.Prime]

structure InAtEveryPrime : Prop where
  w : W83.InAtEveryPrime p
  gi : DeterminantFactorization.SurfaceSubgroupFirstProperty p
  hyN : L0.EtaEmbeddingNaturality p
  s8 : TowerFormsPoints.TowersAtCuspPropertiesAtEveryPrime p
  conv : CurveSurfaceGroup.CurveGroupLocalTheoremConverseAtEveryPrime p
  grp : CurveSurfaceGroup.CurveGroupExists p
  pow : CurveSurfaceGroup.Pow_Cut p
  sec : CurveSurfaceGroup.Sec_Cut p
  rho : CurveSurfaceGroup.Rho_Cut p
  mk' : CurveSurfaceGroup.Mk_Cut p
  inn : CurveSurfaceGroup.Inn_Cut
  zp : PuncturedLineInertia.ProPPadicPowers p

section Tw
variable {p} {X X' : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {A' : ArithAtEveryPrime X'}

def RelAtEveryPrime (σ : padicAbsGaloisGroup p) (φ : X.F ≃* X'.F) (e : ArithSemidirectProduct₂AtEveryPrime A) (e' : ArithSemidirectProduct₂AtEveryPrime A') : Prop :=
  ((e'.right : A'.G1) : padicAbsGaloisGroup p) = σ * (e.right : A.G1) * σ⁻¹ ∧
  ∀ y : X.F, φ (e.left * A.ρ1 e.right y * e.left⁻¹) = e'.left * A'.ρ1 e'.right (φ y) * e'.left⁻¹

def IsFullTowerAtEveryPrime (T : Pre0AtEveryPrime A) : Prop := T.E = ⊤ ∧
  (∀ (c : Fin X.n) (t : X.F), ∃! O : Place (Qb p) T.KK, ∀ d : X.F, T.MapsPlaceTo₃ d O O ↔ d ∈ Cyc (t * X.x c * t⁻¹)) ∧
  ∀ O : Place (Qb p) T.KK, (∀ d : X.F, T.MapsPlaceTo₃ d O O → d = 1) ∨
    ∃ (c : Fin X.n) (t : X.F), ∀ d : X.F, T.MapsPlaceTo₃ d O O ↔ d ∈ Cyc (t * X.x c * t⁻¹)

end Tw

def TowerTransportAtEveryPrime : Prop := ∀ (X X' : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (A' : ArithAtEveryPrime X') (σ : padicAbsGaloisGroup p) (φ : X.F ≃* X'.F) (T : PreAtEveryPrime A),
    Continuous φ → PreservesCuspClasses X.x X'.x φ → IsOpenOuterEquivariant p σ A.ρ1 A'.ρ1 φ → ∃ (T' : PreAtEveryPrime A') (ψ : T.KK ≃+* T'.KK),
    Semi p σ ψ ∧ ψ T.x = T'.x ∧ (∀ e' : ArithSemidirectProduct₂AtEveryPrime A', e' ∈ T'.E ↔ ∃ e ∈ T.E, RelAtEveryPrime σ φ e e') ∧
    (∀ (e : T.E) (e' : T'.E), RelAtEveryPrime σ φ (e : ArithSemidirectProduct₂AtEveryPrime A) (e' : ArithSemidirectProduct₂AtEveryPrime A') → ∀ z : T.KK, T'.act e' (ψ z) = ψ (T.act e z)) ∧
    (∀ (V : Subgroup X.F) (V' : Subgroup X'.F) (w : X.F → ℂ_[p]) (w' : X'.F → ℂ_[p]), IsOpen (V : Set X.F) →
      (∀ v : X.F, (φ v ∈ V' ↔ v ∈ V) ∧ w' (φ v) = chi p σ * σ • w v) →
      (w' ∈ WeightOneHomomorphismsAtEveryPrime A' V' ↔ w ∈ WeightOneHomomorphismsAtEveryPrime A V) ∧ ∀ g : T.KK, T'.IsFormOfHomomorphism V' w' (ψ g) ↔ T.IsFormOfHomomorphism V w g) ∧
    (T.Tower → T'.Tower) ∧ (T.Br → T'.Br)

def Uniqueness₂AtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (T T' : PreAtEveryPrime A), BranchedTowersHaveSameCurvesAtEveryPrime A → T.Tower → T.Br → T'.Tower → T'.Br →
    ∃ θ : T.KK ≃ₐ[Qb p] T'.KK, ∀ (e : T.E) (e' : T'.E), (e : ArithSemidirectProduct₂AtEveryPrime A) = e' → ∀ z : T.KK, θ (T.act e z) = T'.act e' (θ z)

def TowerRigidityAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (T : PreAtEveryPrime A) (θ : T.KK ≃ₐ[Qb p] T.KK), T.Tower →
    (∀ d ∈ T.D, ∀ z : T.KK, θ (T.a d z) = T.a d (θ z)) → ∀ z : T.KK, θ z = z

def CuspTowerTransportAtEveryPrime : Prop := ∀ (X X' : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (A' : ArithAtEveryPrime X') (σ : padicAbsGaloisGroup p) (φ : X.F ≃* X'.F) (T : PreAtEveryPrime A)
    (T' : PreAtEveryPrime A') (c0 : Fin X'.n), 2 ≤ X'.n → AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X'.ρ (X'.x c0) → T.Full → T'.Full → Continuous φ →
    PreservesCuspClasses X.x X'.x φ → IsOpenOuterEquivariant p σ A.ρ1 A'.ρ1 φ → ∃ g : T.KK ≃+* T'.KK,
    (Semi p σ g ∧ ∀ (d : X.F) (z : T.KK), g (T.a d z) = T'.a (φ d) (g z)) ∧
    (∀ g' : T.KK ≃+* T'.KK, Semi p σ g' → (∀ (d : X.F) (z : T.KK), g' (T.a d z) = T'.a (φ d) (g' z)) → g' = g) ∧
    ∀ (e : T.E) (e' : T'.E), RelAtEveryPrime σ φ (e : ArithSemidirectProduct₂AtEveryPrime A) (e' : ArithSemidirectProduct₂AtEveryPrime A') → ∀ z : T.KK, g (T.act e z) = T'.act e' (g z)

def TowerPropertyAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (T : PreAtEveryPrime A) [FiniteDimensional (RatFunc (Qb p)) (T.M ⊤)],
    IsFullTowerAtEveryPrime T.toPre0AtEveryPrime → FunctionFieldAdelesRiemannRoch.gen (Qb p) (T.M ⊤) ≤ X.g → T.Tower

def CurveStatementAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
    [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]
    (b : Fin X.n → Place (Qb p) M) (S : Finset (Place (Qb p) M)) (π : GaM M →* X.F) (ε : ℕ → Qb p)
    (s : A.G1 →* RingAut (AlgebraicClosure M)) (ac : X.F →* RingAut (KernelFixedField₃ π)), FunctionFieldAdelesRiemannRoch.gen (Qb p) M ≤ X.g →
    CurveSurfaceGroup.Grp p S π → CurveSurfaceGroup.Eps p ε → CurveSurfaceGroup.IsCuspGeneratorFamily p ε S π b X.x → CurveSurfaceGroup.Sec p M s → CurveSurfaceGroup.IsConjugationAction₂ p s π A.ρ1 → Acts π ac →
    ∃ (T : PreAtEveryPrime A) (j : T.KK ≃ₐ[Qb p] KernelFixedField₃ π), T.Full ∧ (∀ (d : X.F) (z : T.KK), j (T.a d z) = ac d (j z)) ∧
      ∀ (e : T.E) (z : T.KK), (e : ArithSemidirectProduct₂AtEveryPrime A).left = 1 →
        ((j (T.act e z) : KernelFixedField₃ π) : AlgebraicClosure M) = s (e : ArithSemidirectProduct₂AtEveryPrime A).right (j z : KernelFixedField₃ π)

def GroupIsoFromFieldIsoAtEveryPrime : Prop := 2 ≤ p → ∀ (G1 : Subgroup (padicAbsGaloisGroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F]
    (ρ1 : G1 →* MulAut F) (g n : ℕ) (x : Fin n → F)
    (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
    [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M] (b : Fin n → Place (Qb p) M)
    (S : Finset (Place (Qb p) M)) (π : GaM M →* F) (a : G1 →* RingAut M) (ε : ℕ → Qb p)
    (G1' : Subgroup (padicAbsGaloisGroup p)) (F' : Type) [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F'] [CompactSpace F'] [T2Space F']
    [TotallyDisconnectedSpace F']
    (ρ1' : G1' →* MulAut F') (g' n' : ℕ) (x' : Fin n' → F')
    (M' : Type) [Field M'] [Algebra (RatFunc (Qb p)) M'] [FiniteDimensional (RatFunc (Qb p)) M']
    [Algebra (Qb p) M'] [IsScalarTower (Qb p) (RatFunc (Qb p)) M'] (b' : Fin n' → Place (Qb p) M')
    (S' : Finset (Place (Qb p) M')) (π' : GaM M' →* F') (a' : G1' →* RingAut M') (ε' : ℕ → Qb p)
    (σ : padicAbsGaloisGroup p) (φ : F ≃* F'), IsCurveW p ρ1 x g M b S π a ε → IsCurveW p ρ1' x' g' M' b' S' π' a' ε' →
    IsOpen (G1 : Set (padicAbsGaloisGroup p)) → IsOpen (G1' : Set (padicAbsGaloisGroup p)) → 2 ≤ n' → 3 ≤ 2 * g + n → 3 ≤ 2 * g' + n' →
    Continuous φ → PreservesCuspClasses x x' φ → IsOpenOuterEquivariant p σ ρ1 ρ1' φ →
    (∃ (ψ : M ≃+* M') (Ψ : AlgebraicClosure M ≃+* AlgebraicClosure M'), Semi p σ ψ ∧ Ind π π' ψ Ψ φ) ∧
    ∀ (ψ ψ1 : M ≃+* M') (Ψ Ψ1 : AlgebraicClosure M ≃+* AlgebraicClosure M'), Semi p σ ψ → Ind π π' ψ Ψ φ →
      Semi p σ ψ1 → Ind π π' ψ1 Ψ1 φ → ∀ z : KernelFixedField₃ π, Ψ z = Ψ1 z

def DescentTheoremAtEveryPrime : Prop := 2 ≤ p → ∀ (G1 : Subgroup (padicAbsGaloisGroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F]
    (ρ1 : G1 →* MulAut F) (g n : ℕ) (x : Fin n → F)
    (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
    [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M] (b : Fin n → Place (Qb p) M)
    (S : Finset (Place (Qb p) M)) (π : GaM M →* F) (a : G1 →* RingAut M) (ε : ℕ → Qb p)
    (Γ : Type) [Group Γ] (pr : Γ →* padicAbsGaloisGroup p) (κ : Γ →* MulAut F), IsCurveW p ρ1 x g M b S π a ε →
    IsOpen (G1 : Set (padicAbsGaloisGroup p)) → 2 ≤ n → 3 ≤ 2 * g + n →
    (∀ e : Γ, Continuous (κ e) ∧ PreservesCuspClasses x x (κ e) ∧ IsOpenOuterEquivariant p (pr e) ρ1 ρ1 (κ e)) →
    ∃ ac : Γ →* RingAut (KernelFixedField₃ π),
      (∀ e : Γ, ∃ (ψ : M ≃+* M) (Ψ : AlgebraicClosure M ≃+* AlgebraicClosure M), Semi p (pr e) ψ ∧ Ind π π ψ Ψ (κ e)) ∧
      (∀ (e : Γ) (ψ : M ≃+* M) (Ψ : AlgebraicClosure M ≃+* AlgebraicClosure M), Semi p (pr e) ψ → Ind π π ψ Ψ (κ e) →
        ∀ z : KernelFixedField₃ π, ((ac e z : KernelFixedField₃ π) : AlgebraicClosure M) = Ψ z) ∧
      (Continuous (fun q : G1 × F => ρ1 q.1 q.2) → ∀ z : KernelFixedField₃ π, ∃ (N : Subgroup F) (U : Subgroup (padicAbsGaloisGroup p)),
        IsOpen (N : Set F) ∧ IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ (e : Γ) (τ : G1) (u : F), u ∈ N → pr e ∈ U →
          pr e = τ → (∀ y : F, κ e y = u * ρ1 τ y * u⁻¹) → ac e z = z)

def LocalTheoremOneCuspAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (c0 : Fin X.n), AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ (X.x c0) → X.n = 1 →
    NoStableNoncuspidalClass p X.ρ X.x → IsCurve1 p A.ρ1 X.x X.g

def LocalTheoremPositiveCuspsAtEveryPrime : Prop := ∀ (G1 : Subgroup (padicAbsGaloisGroup p)) (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F]
    (ρ1 : G1 →* MulAut F) (ρ : H0 →* MulAut F) (g n : ℕ) (α β : Fin g → F) (x : Fin n → F) (c0 : Fin n),
    MarkedGaloisHypothesesAtEveryPrime p H0 F ρ α β x → OnlyWeightsZeroOne p ρ → Ext p ρ1 ρ x → HasHodgeTateHomology ρ1 → AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p ρ (x c0) → NoStableNoncuspidalProcyclic p ρ1 x →
    IsCurve1 p ρ1 x g

end

end AbsoluteGrothendieck.ProPCurveIsomorphisms
