import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Statement

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Polynomial
open scoped IntermediateField
noncomputable section

def Big_Cut : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (M : Type) [Field M] [Algebra (RatFunc k) M]
    [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M],
    ∃ (k' : Type) (_ : Field k') (_ : CharZero k') (_ : IsAlgClosed k') (_ : Algebra k k') (M' : Type) (_ : Field M')
      (_ : Algebra (RatFunc k') M') (_ : FiniteDimensional (RatFunc k') M') (_ : Algebra k' M')
      (_ : IsScalarTower k' (RatFunc k') M') (ι : M →+* M') (act : (k' ≃ₐ[k] k') →* RingAut M'),
      IsConstExt k k' ι ∧ (∀ (σ : k' ≃ₐ[k] k') (a : M), act σ (ι a) = ι a) ∧
      (∀ (σ : k' ≃ₐ[k] k') (c : k'), act σ (algebraMap k' M' c) = algebraMap k' M' (σ c)) ∧
      (∀ T : Finset k', ∃ φ : M →ₐ[k] k',
        Transcendental (IntermediateField.adjoin k (T : Set k')) (φ (algebraMap (RatFunc k) M RatFunc.X))) ∧
      ∀ (T : Finset k') (φ ψ : M →ₐ[k] k'),
        Transcendental (IntermediateField.adjoin k (T : Set k')) (φ (algebraMap (RatFunc k) M RatFunc.X)) →
        Transcendental (IntermediateField.adjoin k (T : Set k')) (ψ (algebraMap (RatFunc k) M RatFunc.X)) →
        ∃ τ : k' ≃ₐ[k] k', (∀ c : k', IsAlgebraic (IntermediateField.adjoin k (T : Set k')) c → τ c = c) ∧
          ∀ a : M, τ (φ a) = ψ a

variable (p : ℕ) [Fact p.Prime]

def Pow_Cut : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (M : Type) [Field M] [Algebra (RatFunc k) M]
    [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]
    (Ω : Type) [Field Ω] [Algebra M Ω] [IsAlgClosure M Ω] (ε : ℕ → k) (V : Place k M), Eps p ε →
    (∃ O : ValuationSubring Ω, O.comap (algebraMap M Ω) = V.1) ∧
    (∀ O O' : ValuationSubring Ω, O.comap (algebraMap M Ω) = V.1 → O'.comap (algebraMap M Ω) = V.1 →
      ∃ g : Ω ≃ₐ[M] Ω, ∀ z : Ω, z ∈ O ↔ g z ∈ O') ∧
    ∀ (O : ValuationSubring Ω) (γ δ : Ω ≃ₐ[M] Ω) (t : M) (e m : ℕ) (r : Ω) (P : Type) [Group P] [Finite P]
      (φ : (Ω ≃ₐ[M] Ω) →* P), NuO p ε V O γ → Ine V O δ → IsUnif V t → Nat.card P ∣ p ^ e → IsLocallyConstant φ →
      r ^ p ^ e = algebraMap M Ω t → δ r = algebraMap M Ω (algebraMap k M (ε e)) ^ m * r → φ δ = φ γ ^ m
def Kch_Cut : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (M : Type) [Field M] [Algebra (RatFunc k) M]
    [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]
    (Ω : Type) [Field Ω] [Algebra M Ω] [IsAlgClosure M Ω] (ε : ℕ → k) (e : ℕ), Eps p ε →
    (∀ f : M, f ≠ 0 → ∃ χ : (Ω ≃ₐ[M] Ω) →* Multiplicative (ZMod (p ^ e)), IsLocallyConstant χ ∧
      ∀ (V : Place k M) (O : ValuationSubring Ω) (γ : Ω ≃ₐ[M] Ω),
        (NuO p ε V O γ → χ γ = Multiplicative.ofAdd ((ord V f : ℤ) : ZMod (p ^ e))) ∧
        (Ine V O γ → (p : ℤ) ^ e ∣ ord V f → χ γ = 1)) ∧
    ∀ χ : (Ω ≃ₐ[M] Ω) →* Multiplicative (ZMod (p ^ e)), IsLocallyConstant χ → ∃ f : M, f ≠ 0 ∧
      ∀ (V : Place k M) (O : ValuationSubring Ω) (γ : Ω ≃ₐ[M] Ω),
        NuO p ε V O γ → χ γ = Multiplicative.ofAdd ((ord V f : ℤ) : ZMod (p ^ e))
def Cap_Cut : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (M : Type) [Field M] [Algebra (RatFunc k) M]
    [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]
    (Ω : Type) [Field Ω] [Algebra M Ω] [IsAlgClosure M Ω] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (F' : Type) [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F'] [CompactSpace F'] [T2Space F']
    [TotallyDisconnectedSpace F'] (π : (Ω ≃ₐ[M] Ω) →* F)
    (π' : (Ω ≃ₐ[M] Ω) →* F') (S S' : Finset (Place k M)) (ε : ℕ → k) (n : ℕ) (b : Fin n → Place k M) (x : Fin n → F'),
    Grp p S π → Grp p S' π' → S ⊆ S' → Eps p ε → IsCuspGeneratorFamily p ε S' π' b x →
    ∃ q : F' →* F, Continuous q ∧ (∀ γ : Ω ≃ₐ[M] Ω, q (π' γ) = π γ) ∧ (∀ c : Fin n, b c ∉ S → q (x c) = 1) ∧
      ∀ (P : Type) [Group P] [Finite P] (t : F' →* P), IsPGroup p P → IsLocallyConstant t →
        (∀ c : Fin n, b c ∉ S → t (x c) = 1) → ∃ t' : F →* P, IsLocallyConstant t' ∧ ∀ y : F', t' (q y) = t y
def CuspValuesPadicIntStatement : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (m n : ℕ) (e : Fin m → (⊤ : Subgroup F)) (x : Fin n → F),
    ProP p F → FreeSys p ⊤ m e → Vals p x → CuspValuesSumZeroPadicInt p x
def Lay_Cut : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (M : Type) [Field M] [Algebra (RatFunc k) M]
    [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M],
    (∀ S : Finset (Place k M), ∃ (D : Finset k) (S' : Finset (Place k M)), S ⊆ S' ∧ IsBranchLocusOverLine D S') ∧
    ∀ (D : Finset k) (S' : Finset (Place k M)), IsBranchLocusOverLine D S' →
      Module.finrank (RatFunc k) M * (D.card - 1) + 2 = 2 * gen k M + S'.card
def Sec_Cut : Prop := ∀ (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
    [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]
    (Ω : Type) [Field Ω] [Algebra M Ω] [IsAlgClosure M Ω] (S : Finset (Place (Qb p) M)) (B : Finset Ω) (V : Place (Qb p) M)
    (O : ValuationSubring Ω) (G2 : Subgroup (padicAbsGaloisGroup p)), O.comap (algebraMap M Ω) = V.1 →
    IsOpen (G2 : Set (padicAbsGaloisGroup p)) →
    ∃ (G1 : Subgroup (padicAbsGaloisGroup p)) (s : G1 →* RingAut Ω), IsOpen (G1 : Set (padicAbsGaloisGroup p)) ∧ G1 ≤ G2 ∧ Sec p M s ∧
      (∀ W ∈ S, Fx p s W) ∧ (∀ (σ : G1), ∀ z ∈ B, s σ z = z) ∧ ∀ (σ : G1) (z : Ω), z ∈ O ↔ s σ z ∈ O
def Rho_Cut : Prop := ∀ (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
    [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]
    (Ω : Type) [Field Ω] [Algebra M Ω] [IsAlgClosure M Ω] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (π : (Ω ≃ₐ[M] Ω) →* F) (S : Finset (Place (Qb p) M))
    (G1 : Subgroup (padicAbsGaloisGroup p)) (s : G1 →* RingAut Ω), IsOpen (G1 : Set (padicAbsGaloisGroup p)) → Grp p S π → Sec p M s →
    (∀ W ∈ S, Fx p s W) →
    ∃ (H0 : Subgroup (padicInertiaSubgroup p)) (ρ1 : G1 →* MulAut F) (ρ : H0 →* MulAut F), Act p ρ1 ρ ∧ IsConjugationAction₂ p s π ρ1
def Mk_Cut : Prop := ∀ (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
    [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]
    (Ω : Type) [Field Ω] [Algebra M Ω] [IsAlgClosure M Ω] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (π : (Ω ≃ₐ[M] Ω) →* F) (ε : ℕ → Qb p) (V : Place (Qb p) M)
    (O : ValuationSubring Ω) (γ γ' : Ω ≃ₐ[M] Ω) (σ : padicAbsGaloisGroup p) (a : RingAut M) (T : Ω ≃+* Ω)
    (e : Multiplicative ℤ_[p] →* F), ProP p F → Continuous π → Eps p ε → NuO p ε V O γ →
    (∀ c : Qb p, a (algebraMap (Qb p) M c) = algebraMap (Qb p) M (σ c)) → (∀ z : M, z ∈ V.1 ↔ a z ∈ V.1) →
    (∀ z : M, T (algebraMap M Ω z) = algebraMap M Ω (a z)) → (∀ z : Ω, γ' (T z) = T (γ z)) → Continuous e →
    e (Multiplicative.ofAdd 1) = π γ →
    ∃ t : F, π γ' = t * e (Multiplicative.ofAdd ((padicCyclotomicChar σ : ℤ_[p]ˣ) : ℤ_[p])) * t⁻¹ ∧
      ((∀ z : Ω, z ∈ O ↔ T z ∈ O) → t = 1)
def Inn_Cut : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F]
    (ρ ρ' : G →* MulAut F) (U : Subgroup F), Continuous (fun q : G × F => ρ q.1 q.2) →
    Continuous (fun q : G × F => ρ' q.1 q.2) → (∀ σ : G, ∃ u : F, ∀ y : F, ρ' σ y = u * ρ σ y * u⁻¹) →
    IsOpen (U : Set F) → ∃ H : Subgroup G, IsOpen (H : Set G) ∧
      ∀ σ ∈ H, ∃ u ∈ U, ∀ y : F, ρ' σ y = u * ρ σ y * u⁻¹
def Quo_Cut : Prop := ∀ (H0 H0' H : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (F' : Type) [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F'] [CompactSpace F'] [T2Space F']
    [TotallyDisconnectedSpace F']
    (ρ : H0 →* MulAut F) (ρ' : H0' →* MulAut F') (U : Subgroup F) (q : F' →* F), Continuous q → q.range = U →
    IsOpen (H : Set (padicInertiaSubgroup p)) → H ≤ H0 → H ≤ H0' →
    (∀ (σ : H0) (σ' : H0'), (σ : padicInertiaSubgroup p) = σ' → (σ : padicInertiaSubgroup p) ∈ H →
      ∃ u ∈ U, ∀ y : F', q (ρ' σ' y) = u * ρ σ (q y) * u⁻¹) → HasHodgeTateWeightsLeOne p ρ' ⊤ → HasHodgeTateWeightsLeOne p ρ U

end
end AbsoluteGrothendieck.CurveSurfaceGroup
