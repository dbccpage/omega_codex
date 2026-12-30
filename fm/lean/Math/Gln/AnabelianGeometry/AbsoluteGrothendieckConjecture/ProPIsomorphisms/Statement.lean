import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.IntermediateStatements

namespace AbsoluteGrothendieck.ProPCurveIsomorphisms
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.ClassGroupPTorsion
noncomputable section
variable (p : ℕ) [Fact p.Prime]

structure In : Prop where
  w : W83.In p
  gi : DeterminantFactorization.SurfaceSubgroupFirstProperty p
  hyN : L0.EtaEmbeddingNaturality p
  s8 : TowerFormsPoints.TowersAtCuspProperties p
  conv : CurveSurfaceGroup.CurveGroupLocalTheoremConverse p
  grp : CurveSurfaceGroup.CurveGroupExists p
  pow : CurveSurfaceGroup.Pow_Cut p
  sec : CurveSurfaceGroup.Sec_Cut p
  rho : CurveSurfaceGroup.Rho_Cut p
  mk' : CurveSurfaceGroup.Mk_Cut p
  inn : CurveSurfaceGroup.Inn_Cut
  zp : PuncturedLineInertia.ProPPadicPowers p

section Cv
variable {G1 : Subgroup (padicAbsGaloisGroup p)} {F : Type} [Group F] [TopologicalSpace F]
def IsCurveW (ρ1 : G1 →* MulAut F) {n : ℕ} (x : Fin n → F) (g : ℕ) (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
    [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]
    (b : Fin n → Place (Qb p) M) (S : Finset (Place (Qb p) M)) (π : GaM M →* F) (a : G1 →* RingAut M)
    (ε : ℕ → Qb p) : Prop :=
  FunctionFieldAdelesRiemannRoch.gen (Qb p) M = g ∧ Function.Injective b ∧ (∀ V : Place (Qb p) M, V ∈ S ↔ ∃ c : Fin n, b c = V) ∧
  Continuous π ∧ Function.Surjective π ∧ (∀ γ : GaM M, π γ = 1 ↔ FixesMaxProPUnramifiedOutside p S γ) ∧
  (∀ z : M, ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
    ∀ σ : G1, (σ : padicAbsGaloisGroup p) ∈ U → a σ z = z) ∧
  (∀ σ : G1, (∀ s : Qb p, a σ (algebraMap (Qb p) M s) = algebraMap (Qb p) M ((σ : padicAbsGaloisGroup p) s)) ∧
    (∀ (c : Fin n) (z : M), z ∈ (b c).1 ↔ a σ z ∈ (b c).1) ∧
    ∃ T : AlgebraicClosure M ≃+* AlgebraicClosure M,
      (∀ z : M, T (algebraMap M (AlgebraicClosure M) z) = algebraMap M (AlgebraicClosure M) (a σ z)) ∧
      ∀ γ γ' : GaM M, (∀ z : AlgebraicClosure M, γ' (T z) = T (γ z)) → π γ' = ρ1 σ (π γ)) ∧
  (∀ k : ℕ, IsPrimitiveRoot (ε k) (p ^ k) ∧ ε (k + 1) ^ p = ε k) ∧
  ∀ c : Fin n, ∃ (O : ValuationSubring (AlgebraicClosure M)) (γ : GaM M),
    O.comap (algebraMap M (AlgebraicClosure M)) = (b c).1 ∧ (∀ z : AlgebraicClosure M, z ∈ O ↔ γ z ∈ O) ∧
    IsConj (π γ) (x c) ∧ ∀ (t : M) (k : ℕ) (r : AlgebraicClosure M), IsUnif (b c) t →
      r ^ p ^ k = algebraMap M (AlgebraicClosure M) t →
      γ r = algebraMap M (AlgebraicClosure M) (algebraMap (Qb p) M (ε k)) * r

theorem isCurve1_iff (ρ1 : G1 →* MulAut F) {n : ℕ} (x : Fin n → F) (g : ℕ) : IsCurve1 p ρ1 x g ↔
    ∃ (M : Type) (_ : Field M) (_ : Algebra (RatFunc (Qb p)) M) (_ : FiniteDimensional (RatFunc (Qb p)) M)
      (_ : Algebra (Qb p) M) (_ : IsScalarTower (Qb p) (RatFunc (Qb p)) M) (b : Fin n → Place (Qb p) M)
      (S : Finset (Place (Qb p) M)) (π : GaM M →* F) (a : G1 →* RingAut M) (ε : ℕ → Qb p),
      IsCurveW p ρ1 x g M b S π a ε := Iff.rfl
end Cv

section Gp
variable {G1 G1' : Subgroup (padicAbsGaloisGroup p)} {F F' : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F']
def PreservesCuspClasses {n n' : ℕ} (x : Fin n → F) (x' : Fin n' → F') (φ : F ≃* F') : Prop :=
  (∀ c : Fin n, ∃ (c' : Fin n') (t : F'), ∀ y : F, y ∈ Cyc (x c) ↔ φ y ∈ Cyc (t * x' c' * t⁻¹)) ∧
  ∀ c' : Fin n', ∃ (c : Fin n) (t : F'), ∀ y : F, y ∈ Cyc (x c) ↔ φ y ∈ Cyc (t * x' c' * t⁻¹)
def IsOuterEquivariant (σ : padicAbsGaloisGroup p) (ρ1 : G1 →* MulAut F) (ρ1' : G1' →* MulAut F') (φ : F ≃* F') : Prop :=
  ∀ (τ : G1) (τ' : G1'), (τ' : padicAbsGaloisGroup p) = σ * τ * σ⁻¹ → ∃ u : F', ∀ y : F, φ (ρ1 τ y) = u * ρ1' τ' (φ y) * u⁻¹
def IsOpenOuterEquivariant (σ : padicAbsGaloisGroup p) (ρ1 : G1 →* MulAut F) (ρ1' : G1' →* MulAut F') (φ : F ≃* F') : Prop :=
  ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ (τ : G1) (τ' : G1'), (τ : padicAbsGaloisGroup p) ∈ U →
    (τ' : padicAbsGaloisGroup p) = σ * τ * σ⁻¹ → ∃ u : F', ∀ y : F, φ (ρ1 τ y) = u * ρ1' τ' (φ y) * u⁻¹
end Gp

section Fl
variable {G1 G1' : Subgroup (padicAbsGaloisGroup p)} {F F' : Type} [Group F] [Group F']
  {M M' : Type} [Field M] [Algebra (Qb p) M] [Field M'] [Algebra (Qb p) M']
def Semi (σ : padicAbsGaloisGroup p) (ψ : M ≃+* M') : Prop :=
  ∀ s : Qb p, ψ (algebraMap (Qb p) M s) = algebraMap (Qb p) M' (σ s)
def IsPointedCurveIso (σ : padicAbsGaloisGroup p) (a : G1 →* RingAut M) (a' : G1' →* RingAut M') {n n' : ℕ} (b : Fin n → Place (Qb p) M)
    (b' : Fin n' → Place (Qb p) M') (ψ : M ≃+* M') : Prop :=
  Semi p σ ψ ∧ (∀ (τ : G1) (τ' : G1'), (τ' : padicAbsGaloisGroup p) = σ * τ * σ⁻¹ → ∀ z : M, ψ (a τ z) = a' τ' (ψ z)) ∧
  (∀ c : Fin n, ∃ c' : Fin n', ∀ z : M, z ∈ (b c).1 ↔ ψ z ∈ (b' c').1) ∧
  ∀ c' : Fin n', ∃ c : Fin n, ∀ z : M, z ∈ (b c).1 ↔ ψ z ∈ (b' c').1
variable {p}
def Ind (π : GaM M →* F) (π' : GaM M' →* F') (ψ : M ≃+* M') (Ψ : AlgebraicClosure M ≃+* AlgebraicClosure M')
    (φ : F ≃* F') : Prop :=
  (∀ z : M, Ψ (algebraMap M (AlgebraicClosure M) z) = algebraMap M' (AlgebraicClosure M') (ψ z)) ∧
  ∀ (γ : GaM M) (γ' : GaM M'), (∀ z : AlgebraicClosure M, γ' (Ψ z) = Ψ (γ z)) → π' γ' = φ (π γ)
abbrev KernelFixedField₃ (π : GaM M →* F) : IntermediateField M (AlgebraicClosure M) := IntermediateField.fixedField π.ker
def Acts (π : GaM M →* F) (ac : F →* RingAut (KernelFixedField₃ π)) : Prop :=
  ∀ (γ : GaM M) (z : KernelFixedField₃ π), ((ac (π γ) z : KernelFixedField₃ π) : AlgebraicClosure M) = γ z
end Fl

section Tw
variable {p} {X X' : Ctx p} {A : Arith X} {A' : Arith X'}
def Rel (σ : padicAbsGaloisGroup p) (φ : X.F ≃* X'.F) (e : ArithSemidirectProduct₂ A) (e' : ArithSemidirectProduct₂ A') : Prop :=
  ((e'.right : A'.G1) : padicAbsGaloisGroup p) = σ * (e.right : A.G1) * σ⁻¹ ∧
  ∀ y : X.F, φ (e.left * A.ρ1 e.right y * e.left⁻¹) = e'.left * A'.ρ1 e'.right (φ y) * e'.left⁻¹
def IsFullTower (T : Pre0 A) : Prop := T.E = ⊤ ∧
  (∀ (c : Fin X.n) (t : X.F), ∃! O : Place (Qb p) T.KK, ∀ d : X.F, T.MapsPlaceTo₃ d O O ↔ d ∈ Cyc (t * X.x c * t⁻¹)) ∧
  ∀ O : Place (Qb p) T.KK, (∀ d : X.F, T.MapsPlaceTo₃ d O O → d = 1) ∨
    ∃ (c : Fin X.n) (t : X.F), ∀ d : X.F, T.MapsPlaceTo₃ d O O ↔ d ∈ Cyc (t * X.x c * t⁻¹)
end Tw

def TowerTransport : Prop := ∀ (X X' : Ctx p) (A : Arith X) (A' : Arith X') (σ : padicAbsGaloisGroup p) (φ : X.F ≃* X'.F) (T : Pre A),
    Continuous φ → PreservesCuspClasses X.x X'.x φ → IsOpenOuterEquivariant p σ A.ρ1 A'.ρ1 φ → ∃ (T' : Pre A') (ψ : T.KK ≃+* T'.KK),
    Semi p σ ψ ∧ ψ T.x = T'.x ∧ (∀ e' : ArithSemidirectProduct₂ A', e' ∈ T'.E ↔ ∃ e ∈ T.E, Rel σ φ e e') ∧
    (∀ (e : T.E) (e' : T'.E), Rel σ φ (e : ArithSemidirectProduct₂ A) (e' : ArithSemidirectProduct₂ A') → ∀ z : T.KK, T'.act e' (ψ z) = ψ (T.act e z)) ∧
    (∀ (V : Subgroup X.F) (V' : Subgroup X'.F) (w : X.F → ℂ_[p]) (w' : X'.F → ℂ_[p]), IsOpen (V : Set X.F) →
      (∀ v : X.F, (φ v ∈ V' ↔ v ∈ V) ∧ w' (φ v) = chi p σ * σ • w v) →
      (w' ∈ WeightOneHomomorphisms A' V' ↔ w ∈ WeightOneHomomorphisms A V) ∧ ∀ g : T.KK, T'.IsFormOfHomomorphism V' w' (ψ g) ↔ T.IsFormOfHomomorphism V w g) ∧
    (T.Tower → T'.Tower) ∧ (T.Br → T'.Br)
def Uniqueness₂ : Prop := ∀ (X : Ctx p) (A : Arith X) (T T' : Pre A), BranchedTowersHaveSameCurves A → T.Tower → T.Br → T'.Tower → T'.Br →
    ∃ θ : T.KK ≃ₐ[Qb p] T'.KK, ∀ (e : T.E) (e' : T'.E), (e : ArithSemidirectProduct₂ A) = e' → ∀ z : T.KK, θ (T.act e z) = T'.act e' (θ z)
def TowerRigidity : Prop := ∀ (X : Ctx p) (A : Arith X) (T : Pre A) (θ : T.KK ≃ₐ[Qb p] T.KK), T.Tower →
    (∀ d ∈ T.D, ∀ z : T.KK, θ (T.a d z) = T.a d (θ z)) → ∀ z : T.KK, θ z = z
def CuspTowerTransport : Prop := ∀ (X X' : Ctx p) (A : Arith X) (A' : Arith X') (σ : padicAbsGaloisGroup p) (φ : X.F ≃* X'.F) (T : Pre A)
    (T' : Pre A') (c0 : Fin X'.n), 2 ≤ X'.n → AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X'.ρ (X'.x c0) → T.Full → T'.Full → Continuous φ →
    PreservesCuspClasses X.x X'.x φ → IsOpenOuterEquivariant p σ A.ρ1 A'.ρ1 φ → ∃ g : T.KK ≃+* T'.KK,
    (Semi p σ g ∧ ∀ (d : X.F) (z : T.KK), g (T.a d z) = T'.a (φ d) (g z)) ∧
    (∀ g' : T.KK ≃+* T'.KK, Semi p σ g' → (∀ (d : X.F) (z : T.KK), g' (T.a d z) = T'.a (φ d) (g' z)) → g' = g) ∧
    ∀ (e : T.E) (e' : T'.E), Rel σ φ (e : ArithSemidirectProduct₂ A) (e' : ArithSemidirectProduct₂ A') → ∀ z : T.KK, g (T.act e z) = T'.act e' (g z)
def TowerProperty : Prop := ∀ (X : Ctx p) (A : Arith X) (T : Pre A) [FiniteDimensional (RatFunc (Qb p)) (T.M ⊤)],
    IsFullTower T.toPre0 → FunctionFieldAdelesRiemannRoch.gen (Qb p) (T.M ⊤) ≤ X.g → T.Tower
def CurveStatement : Prop := ∀ (X : Ctx p) (A : Arith X) (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
    [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]
    (b : Fin X.n → Place (Qb p) M) (S : Finset (Place (Qb p) M)) (π : GaM M →* X.F) (ε : ℕ → Qb p)
    (s : A.G1 →* RingAut (AlgebraicClosure M)) (ac : X.F →* RingAut (KernelFixedField₃ π)), FunctionFieldAdelesRiemannRoch.gen (Qb p) M ≤ X.g →
    CurveSurfaceGroup.Grp p S π → CurveSurfaceGroup.Eps p ε → CurveSurfaceGroup.IsCuspGeneratorFamily p ε S π b X.x → CurveSurfaceGroup.Sec p M s → CurveSurfaceGroup.IsConjugationAction₂ p s π A.ρ1 → Acts π ac →
    ∃ (T : Pre A) (j : T.KK ≃ₐ[Qb p] KernelFixedField₃ π), T.Full ∧ (∀ (d : X.F) (z : T.KK), j (T.a d z) = ac d (j z)) ∧
      ∀ (e : T.E) (z : T.KK), (e : ArithSemidirectProduct₂ A).left = 1 →
        ((j (T.act e z) : KernelFixedField₃ π) : AlgebraicClosure M) = s (e : ArithSemidirectProduct₂ A).right (j z : KernelFixedField₃ π)

def GroupIsoFromFieldIso : Prop := p ≠ 2 → ∀ (G1 : Subgroup (padicAbsGaloisGroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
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
def CurveIsoIffGroupIso : Prop := p ≠ 2 → ∀ (G1 : Subgroup (padicAbsGaloisGroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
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
    (σ : padicAbsGaloisGroup p), IsCurveW p ρ1 x g M b S π a ε → IsCurveW p ρ1' x' g' M' b' S' π' a' ε' →
    IsOpen (G1 : Set (padicAbsGaloisGroup p)) → (∀ τ : padicAbsGaloisGroup p, τ ∈ G1 ↔ σ * τ * σ⁻¹ ∈ G1') → 2 ≤ n' → 3 ≤ 2 * g + n →
    3 ≤ 2 * g' + n' →
    (∀ φ : F ≃* F', Continuous φ → PreservesCuspClasses x x' φ → IsOuterEquivariant p σ ρ1 ρ1' φ →
      ∃! ψ : M ≃+* M', IsPointedCurveIso p σ a a' b b' ψ ∧
        ∃ Ψ : AlgebraicClosure M ≃+* AlgebraicClosure M', Ind π π' ψ Ψ φ) ∧
    ∀ ψ : M ≃+* M', IsPointedCurveIso p σ a a' b b' ψ → ∃ φ : F ≃* F', Continuous φ ∧ PreservesCuspClasses x x' φ ∧ IsOuterEquivariant p σ ρ1 ρ1' φ ∧
      ∀ φ1 : F ≃* F', (∃ Ψ : AlgebraicClosure M ≃+* AlgebraicClosure M', Ind π π' ψ Ψ φ1) ↔
        ∃ t : F', ∀ y : F, φ1 y = t * φ y * t⁻¹
def DescentTheorem : Prop := p ≠ 2 → ∀ (G1 : Subgroup (padicAbsGaloisGroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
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
def LocalTheoremOneCusp : Prop := ∀ (X : Ctx p) (A : Arith X) (c0 : Fin X.n), AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ (X.x c0) → X.n = 1 →
    NoStableNoncuspidalClass p X.ρ X.x → IsCurve1 p A.ρ1 X.x X.g
def LocalTheoremPositiveCusps : Prop := ∀ (G1 : Subgroup (padicAbsGaloisGroup p)) (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F]
    (ρ1 : G1 →* MulAut F) (ρ : H0 →* MulAut F) (g n : ℕ) (α β : Fin g → F) (x : Fin n → F) (c0 : Fin n),
    MarkedGaloisHypotheses p H0 F ρ α β x → OnlyWeightsZeroOne p ρ → Ext p ρ1 ρ x → HasHodgeTateHomology ρ1 → AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p ρ (x c0) → NoStableNoncuspidalProcyclic p ρ1 x →
    IsCurve1 p ρ1 x g

end
end AbsoluteGrothendieck.ProPCurveIsomorphisms
