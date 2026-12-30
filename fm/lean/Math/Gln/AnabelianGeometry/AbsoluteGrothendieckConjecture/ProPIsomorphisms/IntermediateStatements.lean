import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.Statement

namespace AbsoluteGrothendieck.ProPCurveIsomorphisms
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.ClassGroupPTorsion
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def Zen_Cut : Prop := ∀ X : Ctx p, (∀ c : Fin X.n, X.x c ≠ 1) ∧
    (∀ (V : Subgroup X.F) (f : X.F), IsOpen (V : Set X.F) → (∀ v ∈ V, f * v = v * f) → f = 1) ∧
    (∀ J : Subgroup X.F, Finite J → J = ⊥) ∧ ∃ N : Subgroup X.F, IsOpen (N : Set X.F) ∧ W83.T3 X N
def RiemannHurwitzWithPoints : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (M : Type) [Field M] [Algebra (RatFunc k) M]
    [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M] (M' : Type) [Field M']
    [Algebra (RatFunc k) M'] [FiniteDimensional (RatFunc k) M'] [Algebra k M'] [IsScalarTower k (RatFunc k) M']
    [Algebra M M'] [FiniteDimensional M M'] [IsScalarTower k M M'] (S : Finset (Place k M))
    (S' : Finset (Place k M')), (∀ W : Place k M', ∀ V ∈ S, W.1.comap (algebraMap M M') = V.1 → W ∈ S') →
    (Module.finrank M M' : ℤ) * (2 * (FunctionFieldAdelesRiemannRoch.gen k M : ℤ) - 2 + S.card) ≤ 2 * (FunctionFieldAdelesRiemannRoch.gen k M' : ℤ) - 2 + S'.card
def RatioFieldUnionStableFaithful : Prop := ∀ (X : Ctx p) (A : Arith X) (T : Pre A), IsFullTower T.toPre0 →
    ∃ R : IntermediateField (Qb p) T.KK, (∀ z : T.KK, z ∈ R ↔ ∃ V : Subgroup X.F, IsOpen (V : Set X.F) ∧ z ∈ T.CoverFunctionField V) ∧
      (∀ (d : X.F), ∀ z ∈ R, T.a d z ∈ R) ∧ ∀ d : X.F, (∀ z ∈ R, T.a d z = z) → d = 1
def FaithfulStableSubfieldEqTop : Prop := ∀ (X : Ctx p) (A : Arith X) (T : Pre A) [FiniteDimensional (RatFunc (Qb p)) (T.M ⊤)]
    (R : IntermediateField (Qb p) T.KK), IsFullTower T.toPre0 → FunctionFieldAdelesRiemannRoch.gen (Qb p) (T.M ⊤) ≤ X.g →
    (∀ (d : X.F), ∀ z ∈ R, T.a d z ∈ R) → (∀ d : X.F, (∀ z ∈ R, T.a d z = z) → d = 1) → R = ⊤
def Plc_Cut : Prop := ∀ (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
    [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F]
    (n : ℕ) (x : Fin n → F) (b : Fin n → Place (Qb p) M) (S : Finset (Place (Qb p) M)) (π : GaM M →* F)
    (ε : ℕ → Qb p), CurveSurfaceGroup.Grp p S π → CurveSurfaceGroup.Eps p ε → CurveSurfaceGroup.IsCuspGeneratorFamily p ε S π b x →
    (∃ ac : F →* RingAut (KernelFixedField₃ π), Acts π ac) ∧ ∀ ac : F →* RingAut (KernelFixedField₃ π), Acts π ac → Function.Injective ac ∧
      (∀ z : KernelFixedField₃ π, ∃ N : Subgroup F, IsOpen (N : Set F) ∧ N.Normal ∧ ∀ d ∈ N, ac d z = z) ∧
      (∀ z : KernelFixedField₃ π, (∀ d : F, ac d z = z) ↔ ∃ m : M, algebraMap M (KernelFixedField₃ π) m = z) ∧
      (∀ V : Place (Qb p) M, ∃ O : Place (Qb p) (KernelFixedField₃ π), O.1.comap (algebraMap M (KernelFixedField₃ π)) = V.1) ∧
      (∀ O O' : Place (Qb p) (KernelFixedField₃ π), O.1.comap (algebraMap M (KernelFixedField₃ π)) = O'.1.comap (algebraMap M (KernelFixedField₃ π)) →
        ∃ d : F, ∀ z : KernelFixedField₃ π, z ∈ O.1 ↔ ac d z ∈ O'.1) ∧
      ∀ O : Place (Qb p) (KernelFixedField₃ π), ∃ V : Place (Qb p) M, O.1.comap (algebraMap M (KernelFixedField₃ π)) = V.1 ∧
        (V ∉ S → ∀ d : F, (∀ z : KernelFixedField₃ π, z ∈ O.1 ↔ ac d z ∈ O.1) → d = 1) ∧
        ∀ c : Fin n, V = b c → ∃ t : F, ∀ d : F, (∀ z : KernelFixedField₃ π, z ∈ O.1 ↔ ac d z ∈ O.1) ↔ d ∈ Cyc (t * x c * t⁻¹)
def CurveSectionGivesTower : Prop := ∀ (X : Ctx p) (A : Arith X) (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
    [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]
    (b : Fin X.n → Place (Qb p) M) (S : Finset (Place (Qb p) M)) (π : GaM M →* X.F) (ε : ℕ → Qb p)
    (s : A.G1 →* RingAut (AlgebraicClosure M)) (ac : X.F →* RingAut (KernelFixedField₃ π)),
    CurveSurfaceGroup.Grp p S π → CurveSurfaceGroup.Eps p ε → CurveSurfaceGroup.IsCuspGeneratorFamily p ε S π b X.x → CurveSurfaceGroup.Sec p M s → CurveSurfaceGroup.IsConjugationAction₂ p s π A.ρ1 → Acts π ac →
    ∃ (T : Pre A) (j : T.KK ≃ₐ[Qb p] KernelFixedField₃ π) (_ : FiniteDimensional (RatFunc (Qb p)) (T.M ⊤)), IsFullTower T.toPre0 ∧
      FunctionFieldAdelesRiemannRoch.gen (Qb p) (T.M ⊤) = FunctionFieldAdelesRiemannRoch.gen (Qb p) M ∧ (∀ (d : X.F) (z : T.KK), j (T.a d z) = ac d (j z)) ∧
      ∀ (e : T.E) (z : T.KK), (e : ArithSemidirectProduct₂ A).left = 1 →
        ((j (T.act e z) : KernelFixedField₃ π) : AlgebraicClosure M) = s (e : ArithSemidirectProduct₂ A).right (j z : KernelFixedField₃ π)
def CuspSectionOpenSubgroup : Prop := p ≠ 2 → ∀ (G1 : Subgroup (padicAbsGaloisGroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F]
    (ρ1 : G1 →* MulAut F) (g n : ℕ) (x : Fin n → F)
    (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
    [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M] (b : Fin n → Place (Qb p) M)
    (S : Finset (Place (Qb p) M)) (π : GaM M →* F) (a : G1 →* RingAut M) (ε : ℕ → Qb p) (c0 : Fin n),
    IsCurveW p ρ1 x g M b S π a ε → IsOpen (G1 : Set (padicAbsGaloisGroup p)) → 3 ≤ 2 * g + n →
    ∃ (G3 : Subgroup (padicAbsGaloisGroup p)) (H0 : Subgroup (padicInertiaSubgroup p)) (ρ3 : G3 →* MulAut F) (ρ : H0 →* MulAut F)
      (α β : Fin g → F) (y : Fin n → F) (s : G3 →* RingAut (AlgebraicClosure M)), G3 ≤ G1 ∧
      (∀ c : Fin n, IsConj (x c) (y c)) ∧ MarkedGaloisHypotheses p H0 F ρ α β y ∧ OnlyWeightsZeroOne p ρ ∧ Ext p ρ3 ρ y ∧ HasHodgeTateHomology ρ3 ∧
      AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p ρ (y c0) ∧ CurveSurfaceGroup.Grp p S π ∧ CurveSurfaceGroup.Eps p ε ∧ CurveSurfaceGroup.IsCuspGeneratorFamily p ε S π b y ∧ CurveSurfaceGroup.Sec p M s ∧
      CurveSurfaceGroup.IsConjugationAction₂ p s π ρ3 ∧ ∀ (τ : G3) (τ1 : G1), (τ : padicAbsGaloisGroup p) = τ1 →
        (∀ z : M, s τ (algebraMap M (AlgebraicClosure M) z) = algebraMap M (AlgebraicClosure M) (a τ1 z)) ∧
        ∃ u : F, ∀ v : F, ρ3 τ v = u * ρ1 τ1 v * u⁻¹
def Fun_Cut : Prop := ∀ (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
    [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F]
    (n : ℕ) (x : Fin n → F) (b : Fin n → Place (Qb p) M) (S : Finset (Place (Qb p) M)) (π : GaM M →* F)
    (ε : ℕ → Qb p) (M' : Type) [Field M'] [Algebra (RatFunc (Qb p)) M'] [FiniteDimensional (RatFunc (Qb p)) M']
    [Algebra (Qb p) M'] [IsScalarTower (Qb p) (RatFunc (Qb p)) M'] (F' : Type) [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F'] [CompactSpace F'] [T2Space F']
    [TotallyDisconnectedSpace F']
    (n' : ℕ) (x' : Fin n' → F') (b' : Fin n' → Place (Qb p) M') (S' : Finset (Place (Qb p) M')) (π' : GaM M' →* F')
    (ε' : ℕ → Qb p) (σ : padicAbsGaloisGroup p) (ψ : M ≃+* M'), CurveSurfaceGroup.Grp p S π → CurveSurfaceGroup.Eps p ε → CurveSurfaceGroup.IsCuspGeneratorFamily p ε S π b x →
    CurveSurfaceGroup.Grp p S' π' → CurveSurfaceGroup.Eps p ε' → CurveSurfaceGroup.IsCuspGeneratorFamily p ε' S' π' b' x' → Semi p σ ψ →
    ((∀ c : Fin n, ∃ c' : Fin n', ∀ z : M, z ∈ (b c).1 ↔ ψ z ∈ (b' c').1) →
      (∀ c' : Fin n', ∃ c : Fin n, ∀ z : M, z ∈ (b c).1 ↔ ψ z ∈ (b' c').1) →
      ∃ (Ψ : AlgebraicClosure M ≃+* AlgebraicClosure M') (φ : F ≃* F'), Continuous φ ∧ PreservesCuspClasses x x' φ ∧
        Ind π π' ψ Ψ φ) ∧
    ∀ (Ψ : AlgebraicClosure M ≃+* AlgebraicClosure M') (φ : F ≃* F'), Ind π π' ψ Ψ φ →
      (∀ c : Fin n, x c ≠ 1) → (∀ c' : Fin n', x' c' ≠ 1) →
      (∀ c : Fin n, ∃ c' : Fin n', ∀ z : M, z ∈ (b c).1 ↔ ψ z ∈ (b' c').1) ∧
      ∀ c' : Fin n', ∃ c : Fin n, ∀ z : M, z ∈ (b c).1 ↔ ψ z ∈ (b' c').1
def Sub_Cut : Prop := ∀ (X : Ctx p) (A : Arith X) (c0 : Fin X.n), AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ (X.x c0) → NoStableNoncuspidalClass p X.ρ X.x →
    ∃ (V : Subgroup X.F) (_ : CompactSpace V) (G3 : Subgroup (padicAbsGaloisGroup p)) (H3 : Subgroup (padicInertiaSubgroup p))
      (ρ1 : G3 →* MulAut V) (ρ : H3 →* MulAut V) (g n : ℕ) (α β : Fin g → V) (y : Fin n → V) (c1 : Fin n),
      IsOpen (V : Set X.F) ∧ V.Normal ∧ (∀ (σ : A.G1), ∀ v ∈ V, A.ρ1 σ v ∈ V) ∧ G3 ≤ A.G1 ∧
      (∀ (τ : G3) (σ : A.G1) (v : V), (τ : padicAbsGaloisGroup p) = σ → ((ρ1 τ v : V) : X.F) = A.ρ1 σ v) ∧ MarkedGaloisHypotheses p H3 V ρ α β y ∧ OnlyWeightsZeroOne p ρ ∧ Ext p ρ1 ρ y ∧
      HasHodgeTateHomology ρ1 ∧ AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p ρ (y c1) ∧ 2 ≤ n ∧ NoStableNoncuspidalClass p ρ y ∧ AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspsOf X.x V y ∧
      2 * (g : ℤ) - 2 + n ≤ V.index * (2 * (X.g : ℤ) - 2 + X.n)
def Quot_Cut : Prop := ∀ (X : Ctx p) (A : Arith X) (V : Subgroup X.F) [CompactSpace V] (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
    [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]
    (n : ℕ) (y : Fin n → V) (b : Fin n → Place (Qb p) M) (S : Finset (Place (Qb p) M)) (π : GaM M →* V)
    (ε : ℕ → Qb p) (ac : ArithSemidirectProduct₂ A →* RingAut (KernelFixedField₃ π)), IsOpen (V : Set X.F) → V.Normal → CurveSurfaceGroup.Grp p S π → CurveSurfaceGroup.Eps p ε →
    CurveSurfaceGroup.IsCuspGeneratorFamily p ε S π b y → AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspsOf X.x V y →
    (∀ c c' : Fin n, ∀ t : V, Cyc (y c) = Cyc (t * y c' * t⁻¹) → c = c') →
    2 * (FunctionFieldAdelesRiemannRoch.gen (Qb p) M : ℤ) - 2 + n ≤ V.index * (2 * (X.g : ℤ) - 2 + X.n) →
    (∀ e : ArithSemidirectProduct₂ A, Semi p ((e.right : A.G1) : padicAbsGaloisGroup p) (ac e : KernelFixedField₃ π ≃+* KernelFixedField₃ π)) →
    (∀ (γ : GaM M) (z : KernelFixedField₃ π), ((ac (SemidirectProduct.inl (π γ : X.F)) z : KernelFixedField₃ π) : AlgebraicClosure M) = γ z) →
    (∀ z : KernelFixedField₃ π, ∃ (N : Subgroup X.F) (U : Subgroup (padicAbsGaloisGroup p)), IsOpen (N : Set X.F) ∧
      IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ e : ArithSemidirectProduct₂ A, e.left ∈ N → ((e.right : A.G1) : padicAbsGaloisGroup p) ∈ U → ac e z = z) →
    ∃ (T : Pre A) (_ : FiniteDimensional (RatFunc (Qb p)) (T.M ⊤)), IsFullTower T.toPre0 ∧ FunctionFieldAdelesRiemannRoch.gen (Qb p) (T.M ⊤) ≤ X.g
def OneCuspConclusion : Prop := ∀ (X : Ctx p) (A : Arith X) (T : Pre A) [FiniteDimensional (RatFunc (Qb p)) (T.M ⊤)],
    X.n = 1 → T.Full → FunctionFieldAdelesRiemannRoch.gen (Qb p) (T.M ⊤) ≤ X.g → IsCurve1 p A.ρ1 X.x X.g

end
end AbsoluteGrothendieck.ProPCurveIsomorphisms
