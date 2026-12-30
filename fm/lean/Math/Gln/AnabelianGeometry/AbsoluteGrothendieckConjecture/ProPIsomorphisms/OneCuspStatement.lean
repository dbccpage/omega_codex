import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.IntermediateStatements

namespace AbsoluteGrothendieck.ProPCurveIsomorphisms
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.ClassGroupPTorsion
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def CuspSectionTransport : Prop := ∀ (X X' : Ctx p) (A : Arith X) (A' : Arith X') (σ : padicAbsGaloisGroup p) (φ : X.F ≃* X'.F) (T : Pre A)
    (T' : Pre A') (c : Fin X.n) (c0 : Fin X'.n), AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ (X.x c) →
    AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X'.ρ (X'.x c0) → T.Full → T'.Full → Continuous φ →
    PreservesCuspClasses X.x X'.x φ → IsOpenOuterEquivariant p σ A.ρ1 A'.ρ1 φ → ∃ g : T.KK ≃+* T'.KK,
    (Semi p σ g ∧ ∀ (d : X.F) (z : T.KK), g (T.a d z) = T'.a (φ d) (g z)) ∧
    (∀ g' : T.KK ≃+* T'.KK, Semi p σ g' → (∀ (d : X.F) (z : T.KK), g' (T.a d z) = T'.a (φ d) (g' z)) → g' = g) ∧
    ∀ (e : T.E) (e' : T'.E), Rel σ φ (e : ArithSemidirectProduct₂ A) (e' : ArithSemidirectProduct₂ A') → ∀ z : T.KK, g (T.act e z) = T'.act e' (g z)
def GroupIsoFromFieldIsoPosCusps : Prop := p ≠ 2 → ∀ (G1 : Subgroup (padicAbsGaloisGroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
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
    IsOpen (G1 : Set (padicAbsGaloisGroup p)) → IsOpen (G1' : Set (padicAbsGaloisGroup p)) → 1 ≤ n' → 3 ≤ 2 * g + n → 3 ≤ 2 * g' + n' →
    Continuous φ → PreservesCuspClasses x x' φ → IsOpenOuterEquivariant p σ ρ1 ρ1' φ →
    (∃ (ψ : M ≃+* M') (Ψ : AlgebraicClosure M ≃+* AlgebraicClosure M'), Semi p σ ψ ∧ Ind π π' ψ Ψ φ) ∧
    ∀ (ψ ψ1 : M ≃+* M') (Ψ Ψ1 : AlgebraicClosure M ≃+* AlgebraicClosure M'), Semi p σ ψ → Ind π π' ψ Ψ φ →
      Semi p σ ψ1 → Ind π π' ψ1 Ψ1 φ → ∀ z : KernelFixedField₃ π, Ψ z = Ψ1 z
def CurveIsoIffGroupIsoPosCusps : Prop := p ≠ 2 → ∀ (G1 : Subgroup (padicAbsGaloisGroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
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
    IsOpen (G1 : Set (padicAbsGaloisGroup p)) → (∀ τ : padicAbsGaloisGroup p, τ ∈ G1 ↔ σ * τ * σ⁻¹ ∈ G1') → 1 ≤ n' → 3 ≤ 2 * g + n →
    3 ≤ 2 * g' + n' →
    (∀ φ : F ≃* F', Continuous φ → PreservesCuspClasses x x' φ → IsOuterEquivariant p σ ρ1 ρ1' φ →
      ∃! ψ : M ≃+* M', IsPointedCurveIso p σ a a' b b' ψ ∧
        ∃ Ψ : AlgebraicClosure M ≃+* AlgebraicClosure M', Ind π π' ψ Ψ φ) ∧
    ∀ ψ : M ≃+* M', IsPointedCurveIso p σ a a' b b' ψ → ∃ φ : F ≃* F', Continuous φ ∧ PreservesCuspClasses x x' φ ∧ IsOuterEquivariant p σ ρ1 ρ1' φ ∧
      ∀ φ1 : F ≃* F', (∃ Ψ : AlgebraicClosure M ≃+* AlgebraicClosure M', Ind π π' ψ Ψ φ1) ↔
        ∃ t : F', ∀ y : F, φ1 y = t * φ y * t⁻¹
def CurveDescentPosCusps : Prop := p ≠ 2 → ∀ (G1 : Subgroup (padicAbsGaloisGroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F]
    (ρ1 : G1 →* MulAut F) (g n : ℕ) (x : Fin n → F)
    (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
    [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M] (b : Fin n → Place (Qb p) M)
    (S : Finset (Place (Qb p) M)) (π : GaM M →* F) (a : G1 →* RingAut M) (ε : ℕ → Qb p)
    (Γ : Type) [Group Γ] (pr : Γ →* padicAbsGaloisGroup p) (κ : Γ →* MulAut F), IsCurveW p ρ1 x g M b S π a ε →
    IsOpen (G1 : Set (padicAbsGaloisGroup p)) → 1 ≤ n → 3 ≤ 2 * g + n →
    (∀ e : Γ, Continuous (κ e) ∧ PreservesCuspClasses x x (κ e) ∧ IsOpenOuterEquivariant p (pr e) ρ1 ρ1 (κ e)) →
    ∃ ac : Γ →* RingAut (KernelFixedField₃ π),
      (∀ e : Γ, ∃ (ψ : M ≃+* M) (Ψ : AlgebraicClosure M ≃+* AlgebraicClosure M), Semi p (pr e) ψ ∧ Ind π π ψ Ψ (κ e)) ∧
      (∀ (e : Γ) (ψ : M ≃+* M) (Ψ : AlgebraicClosure M ≃+* AlgebraicClosure M), Semi p (pr e) ψ → Ind π π ψ Ψ (κ e) →
        ∀ z : KernelFixedField₃ π, ((ac e z : KernelFixedField₃ π) : AlgebraicClosure M) = Ψ z) ∧
      (Continuous (fun q : G1 × F => ρ1 q.1 q.2) → ∀ z : KernelFixedField₃ π, ∃ (N : Subgroup F) (U : Subgroup (padicAbsGaloisGroup p)),
        IsOpen (N : Set F) ∧ IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ (e : Γ) (τ : G1) (u : F), u ∈ N → pr e ∈ U →
          pr e = τ → (∀ y : F, κ e y = u * ρ1 τ y * u⁻¹) → ac e z = z)

variable {p} in
def IsOpenNormalSubgroupWithCusps {X Y : Ctx p} (A : Arith X) (B : Arith Y) (ι : Y.F →* X.F) : Prop :=
  Continuous ι ∧ Function.Injective ι ∧ IsOpen (ι.range : Set X.F) ∧ ι.range.Normal ∧ B.G1 ≤ A.G1 ∧
  (∀ (τ : B.G1) (σ : A.G1) (v : Y.F), (τ : padicAbsGaloisGroup p) = σ → ι (B.ρ1 τ v) = A.ρ1 σ (ι v)) ∧
  (∀ (e : Fin Y.n) (s : Y.F), ∃ (c : Fin X.n) (t : X.F), ∀ v : Y.F,
    v ∈ Cyc (s * Y.x e * s⁻¹) ↔ ι v ∈ Cyc (t * X.x c * t⁻¹)) ∧
  ∀ (c : Fin X.n) (t : X.F), ∃ (e : Fin Y.n) (s : Y.F), ∀ v : Y.F,
    v ∈ Cyc (s * Y.x e * s⁻¹) ↔ ι v ∈ Cyc (t * X.x c * t⁻¹)
def StableOpenNormalSubgroups₂ : Prop := ∀ (X : Ctx p) (A : Arith X),
    (∀ N : Subgroup X.F, IsOpen (N : Set X.F) → ∃ V : Subgroup X.F, V ≤ N ∧ IsOpen (V : Set X.F) ∧ V.Normal ∧
      ∀ (σ : A.G1), ∀ v ∈ V, A.ρ1 σ v ∈ V) ∧
    ∀ (c0 : Fin X.n) (V : Subgroup X.F), AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ (X.x c0) → IsOpen (V : Set X.F) → V.Normal →
      ∃ (Y : Ctx p) (B : Arith Y) (ι : Y.F →* X.F) (c1 : Fin Y.n), IsOpenNormalSubgroupWithCusps A B ι ∧ ι.range = V ∧
        AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p Y.ρ (Y.x c1) ∧ (W83.T3 X V → 2 ≤ Y.n)
def Res_Cut : Prop := ∀ (X Y : Ctx p) (A : Arith X) (B : Arith Y) (ι : Y.F →* X.F) (T : Pre A), IsOpenNormalSubgroupWithCusps A B ι → T.Full →
    ∃ (T1 : Pre B) (j : T1.KK ≃ₐ[Qb p] T.KK), T1.Full ∧ ∀ (v : Y.F) (z : T1.KK), j (T1.a v z) = T.a (ι v) (j z)

end
end AbsoluteGrothendieck.ProPCurveIsomorphisms
