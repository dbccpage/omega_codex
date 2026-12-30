import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.Statement

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

def Fr_Cut : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), 1 ≤ n → PreAll α β x →
    ∃ e : Fin (2 * g + n - 1) → F, FreeAll e
def Up_Cut : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (U : Subgroup F), IsOpen (U : Set F) →
    (∃ (F1 : Type) (_ : Group F1) (_ : TopologicalSpace F1) (_ : IsTopologicalGroup F1) (_ : CompactSpace F1)
    (_ : T2Space F1) (_ : TotallyDisconnectedSpace F1) (q : U →* F1), Up l U q) ∧
    ∀ (F1 : Type) [Group F1] [TopologicalSpace F1] [IsTopologicalGroup F1] [CompactSpace F1] [T2Space F1]
    [TotallyDisconnectedSpace F1] (q : U →* F1), Up l U q → ProP l F1 ∧ IsClosed (QuotientKernel q : Set F) ∧
      (∀ (P : Type) [Group P] [Finite P] (t : U →* P), IsPGroup l P → IsLocallyConstant t →
        ∃ t' : F1 →* P, IsLocallyConstant t' ∧ ∀ u : U, t' (q u) = t u) ∧
      (∀ (ψ : MulAut F), Continuous ψ → (∀ f : F, ψ f ∈ U ↔ f ∈ U) → ∃ κ : MulAut F1, Continuous κ ∧
        ∀ u u' : U, (u' : F) = ψ u → q u' = κ (q u)) ∧
      ∀ (U' : Subgroup F) (F2 : Type) [Group F2] [TopologicalSpace F2] [IsTopologicalGroup F2] [CompactSpace F2] [T2Space F2]
    [TotallyDisconnectedSpace F2] (q' : U' →* F2), U' ≤ U → IsOpen (U' : Set F) → Up l U' q' → QuotientKernel q' ≤ QuotientKernel q
def Rank_Cut : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (r : ℕ) (e : Fin (r + 1) → F)
    (U : Subgroup F) (F1 : Type) [Group F1] [TopologicalSpace F1] [IsTopologicalGroup F1] [CompactSpace F1] [T2Space F1]
    [TotallyDisconnectedSpace F1] (q : U →* F1), FreeAll e → IsOpen (U : Set F) → Up l U q →
    (∃ b : Fin (U.index * r + 1) → (⊤ : Subgroup F1), FreeSys l ⊤ (U.index * r + 1) b) ∧
    Nat.card {χ : U →* Multiplicative (ZMod l) // IsLocallyConstant χ} = l ^ (U.index * r + 1)
def Val_Cut : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g n : ℕ) (α β : Fin g → F) (x : Fin n → F) (U : Subgroup F) (n1 : ℕ)
    (cb : Fin n1 → Fin n) (tb : Fin n1 → F) (m : ℕ) (a : Fin n1 → ZMod m), 0 < m → PreAll α β x → IsOpen (U : Set F) →
    ListsCuspDoubleCosets x U cb tb →
    ((∃ l : F → ZMod m, CurveSurfaceGroup.IsLocallyConstantCharacter m U l ∧ ∀ b : Fin n1, l (cu U (tb b) (x (cb b))) = a b) ↔ ∑ b : Fin n1, a b = 0)

section
variable (p : ℕ) [Fact p.Prime]
def Num_Cut : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g n : ℕ) (α β : Fin g → F) (x : Fin n → F)
    (U : Subgroup F) (F1 : Type) [Group F1] [TopologicalSpace F1] [IsTopologicalGroup F1] [CompactSpace F1] [T2Space F1]
    [TotallyDisconnectedSpace F1] (q : U →* F1) (g1 n1 : ℕ) (α1 β1 : Fin g1 → F1) (y : Fin n1 → F1), 1 ≤ n → 3 ≤ 2 * g + n → PreAll α β x →
    IsOpen (U : Set F) → Up p U q → MarkSys p α1 β1 y → 2 * g1 + n1 = U.index * (2 * g + n - 2) + 2
def Mal_Cut : Prop := p ≠ 2 → ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (n : ℕ) (x : Fin n → F)
    (U : Subgroup F) (F1 : Type) [Group F1] [TopologicalSpace F1] [IsTopologicalGroup F1] [CompactSpace F1] [T2Space F1]
    [TotallyDisconnectedSpace F1] (q : U →* F1)
    (g1 n1 : ℕ) (α1 β1 : Fin g1 → F1) (y : Fin n1 → F1) (cb : Fin n1 → Fin n) (tb : Fin n1 → F),
    IsOpen (U : Set F) → U.Normal → Up p U q → ListsCuspDoubleCosets x U cb tb → Img x q cb tb y → MarkSys p α1 β1 y →
    Mal (QuotientKernel q) x ∧ (∀ (b : Fin n1) (u : U), q u ∈ Cyc (y b) ↔ (u : F) ∈ Cyc (tb b * x (cb b) * (tb b)⁻¹) ⊔ QuotientKernel q) ∧
    ∀ (ψ : MulAut F) (κ : MulAut F1), Continuous ψ → (∀ f : F, ψ f ∈ U ↔ f ∈ U) → PreservesCuspClasses₂ x ψ →
      (∀ u u' : U, (u' : F) = ψ u → q u' = κ (q u)) → ProPCurveIsomorphisms.PreservesCuspClasses y y κ
def MarkedExtensionKeepsCuspClasses : Prop := ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (n : ℕ)
    (x : Fin n → π.ker), Continuous π → MkAll p π x → ∀ e : E, PreservesCuspClasses₂ x (MulAut.conjNormal e)
end

def Orb_Cut : Prop := ∀ (k : Type) [Field k] (M : Type) [Field M] [Algebra k M]
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (KK : Type) [Field KK] [Algebra k KK]
    (af : G →* RingAut KK) (j : M →ₐ[k] KK), Lin k af → Fix af j →
    (∀ V : Place k M, ∃ O : Place k KK, O.1.comap (j : M →+* KK) = V.1) ∧
    (∀ O : Place k KK, ∃ V : Place k M, O.1.comap (j : M →+* KK) = V.1) ∧
    ∀ O O' : Place k KK, O.1.comap (j : M →+* KK) = O'.1.comap (j : M →+* KK) ↔ ∃ f : G, MapsPlaceTo af f O O'
def Gal_Cut : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (M : Type) [Field M] [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M]
    [Algebra k M] [IsScalarTower k (RatFunc k) M]
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] (G1 : Type) [Group G1] [TopologicalSpace G1] [IsTopologicalGroup G1] [CompactSpace G1] [T2Space G1]
    [TotallyDisconnectedSpace G1] (KK : Type) [Field KK] [Algebra k KK]
    (af : G →* RingAut KK) (j : M →ₐ[k] KK) (q : G →* G1), Lin k af → Fix af j → Continuous q →
    Function.Surjective q → (∀ f : G, af f = 1 → q f = 1) →
    ∃ (ι : KK →+* AlgebraicClosure M) (ρ : GaM M →* G1), Continuous ρ ∧ Function.Surjective ρ ∧
      (∀ m : M, ι (j m) = algebraMap M (AlgebraicClosure M) m) ∧
      (∀ γ : GaM M, ∃ f : G, ∀ z : KK, ι (af f z) = γ (ι z)) ∧ (∀ f : G, ∃ γ : GaM M, ∀ z : KK, ι (af f z) = γ (ι z)) ∧
      (∀ (γ : GaM M) (f : G), (∀ z : KK, ι (af f z) = γ (ι z)) → ρ γ = q f) ∧
      ∀ w : AlgebraicClosure M, (∀ γ : GaM M, (∀ z : KK, γ (ι z) = ι z) → γ w = w) → ∃ z : KK, ι z = w
def RiemannHurwitzOpenSubgroup : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (M : Type) [Field M] [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M]
    [Algebra k M] [IsScalarTower k (RatFunc k) M]
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] (KK : Type) [Field KK] [Algebra k KK] (af : G →* RingAut KK) (j : M →ₐ[k] KK) (U N : Subgroup G)
    (S : Finset (Place k M)), Lin k af → Fix af j → IsOpen (U : Set G) → N.Normal → N ≤ U → (∀ f : G, af f = 1 → f ∈ N) →
    (∀ (O : Place k KK) (V : Place k M), O.1.comap (j : M →+* KK) = V.1 → V ∉ S → ∀ f : G, MapsPlaceTo af f O O → f ∈ N) →
    ∃ (M' : Type) (_ : Field M') (_ : Algebra (RatFunc k) M') (_ : FiniteDimensional (RatFunc k) M')
    (_ : Algebra k M') (_ : IsScalarTower k (RatFunc k) M') (j' : M' →ₐ[k] KK) (i : M →ₐ[k] M') (S' : Finset (Place k M')),
      Fix (af.comp U.subtype) j' ∧ (∀ m : M, j' (i m) = j m) ∧
      (∀ V' : Place k M', V' ∈ S' ↔ ∃ V ∈ S, V'.1.comap (i : M →+* M') = V.1) ∧
      2 * (FunctionFieldAdelesRiemannRoch.gen k M' : ℤ) - 2 + S'.card = U.index * (2 * (FunctionFieldAdelesRiemannRoch.gen k M : ℤ) - 2 + S.card)
def Cur_Cut : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] (g n : ℕ) (x : Fin n → G)
    (KK : Type) [Field KK] [Algebra k KK] (af : G →* RingAut KK), IsGaloisTowerRamifiedAtCusps k af ⊥ x g → Mal ⊥ x →
    ∃ (M : Type) (_ : Field M) (_ : Algebra (RatFunc k) M) (_ : FiniteDimensional (RatFunc k) M)
    (_ : Algebra k M) (_ : IsScalarTower k (RatFunc k) M) (j : M →ₐ[k] KK) (O : Fin n → Place k KK) (b : Fin n → Place k M)
      (S : Finset (Place k M)) (ρ : GaM M →* G) (θ : KK ≃+* CrossedProductExtension.Fx ρ),
      Fix af j ∧ HasCuspStabilisers af ⊥ x O ∧ (∀ c : Fin n, (O c).1.comap (j : M →+* KK) = (b c).1) ∧
      FunctionFieldAdelesRiemannRoch.gen k M = g ∧ Function.Injective b ∧ (∀ V : Place k M, V ∈ S ↔ ∃ c : Fin n, b c = V) ∧
      Continuous ρ ∧ Function.Surjective ρ ∧ (∀ γ : GaM M, InAll S γ → ρ γ = 1) ∧
      (∀ (V : Place k M) (O' : ValuationSubring (AlgebraicClosure M)) (δ : GaM M), V ∉ S → CurveSurfaceGroup.Ine V O' δ → ρ δ = 1) ∧
      (∀ m : M, θ (j m) = algebraMap M (CrossedProductExtension.Fx ρ) m) ∧
      (∀ (γ : GaM M) (z : KK), ((θ (af (ρ γ) z) : CrossedProductExtension.Fx ρ) : AlgebraicClosure M) = γ (θ z : CrossedProductExtension.Fx ρ)) ∧
      ∀ c : Fin n, ∃ O' : ValuationSubring (AlgebraicClosure M),
        O'.comap (algebraMap M (AlgebraicClosure M)) = (b c).1 ∧
        ∀ f : G, (∃ γ : GaM M, CurveSurfaceGroup.Ine (b c) O' γ ∧ ρ γ = f) ↔ f ∈ Cyc (x c)
def Sub_Cut : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g n : ℕ) (x : Fin n → F) (N : Subgroup F)
    (U : Subgroup F) (F1 : Type) [Group F1] [TopologicalSpace F1] [IsTopologicalGroup F1] [CompactSpace F1] [T2Space F1]
    [TotallyDisconnectedSpace F1] (q : U →* F1) (n1 : ℕ) (y : Fin n1 → F1) (cb : Fin n1 → Fin n) (tb : Fin n1 → F)
    (KK : Type) [Field KK] [Algebra k KK] (ac : F →* RingAut KK), IsGaloisTowerRamifiedAtCusps k ac N x g → Mal N x → IsOpen (U : Set F) → Continuous q →
    Function.Surjective q → QuotientKernel q = N → ListsCuspDoubleCosets x U cb tb → Img x q cb tb y →
    ∃ (af : F1 →* RingAut KK) (g1 : ℕ), (∀ u : U, ac u = af (q u)) ∧ IsGaloisTowerRamifiedAtCusps k af ⊥ y g1 ∧
      2 * (g1 : ℤ) - 2 + n1 = U.index * (2 * (g : ℤ) - 2 + n)
def Nu_Cut : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (M : Type) [Field M] [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M]
    [Algebra k M] [IsScalarTower k (RatFunc k) M]
    (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g n : ℕ) (α β : Fin g → F) (x : Fin n → F) (b : Fin n → Place k M) (S : Finset (Place k M)) (ρ : GaM M →* F), 1 ≤ n → 3 ≤ 2 * g + n → PreAll α β x →
    Function.Injective b → (∀ V : Place k M, V ∈ S ↔ ∃ c : Fin n, b c = V) → Continuous ρ → Function.Surjective ρ →
    (∀ γ : GaM M, InAll S γ → ρ γ = 1) →
    (∀ c : Fin n, ∃ O' : ValuationSubring (AlgebraicClosure M),
      O'.comap (algebraMap M (AlgebraicClosure M)) = (b c).1 ∧
      ∀ f : F, (∃ γ : GaM M, CurveSurfaceGroup.Ine (b c) O' γ ∧ ρ γ = f) ↔ f ∈ Cyc (x c)) →
    ∃ ε : ℕ+ → k, IsCompatiblePrimitiveRootSystem₃ ε ∧ ∀ c : Fin n, ∃ γ : GaM M, NuA ε (b c) γ ∧ IsConj (ρ γ) (x c)

variable (p : ℕ) [Fact p.Prime]

def Step_Cut : Prop := ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (x : Fin n → π.ker) (N N' : Subgroup π.ker) (KK : Type) [Field KK] [Algebra (Qb p) KK] (ac : E →* RingAut KK), Continuous π →
    IsSemilinearTowerAction₂ p π N x g ac → N ≤ N' → IsClosed (N' : Set π.ker) → (∀ (e : E), ∀ u ∈ N', MulAut.conjNormal e u ∈ N') →
    ∃ (L : Type) (_ : Field L) (_ : Algebra (Qb p) L) (al : E →* RingAut L) (i : L →ₐ[Qb p] KK), IsSemilinearTowerAction₂ p π N' x g al ∧
      (∀ (e : E) (z : L), i (al e z) = ac e (i z)) ∧
      ∀ z : KK, (∀ f ∈ N', ac (f : E) z = z) → ∃ w : L, i w = z
def Tr_Cut : Prop := p ≠ 2 → ∀ (F1 : Type) [Group F1] [TopologicalSpace F1] [IsTopologicalGroup F1] [CompactSpace F1] [T2Space F1]
    [TotallyDisconnectedSpace F1] (g1 n1 : ℕ) (α1 β1 : Fin g1 → F1) (y : Fin n1 → F1)
    (KK : Type) [Field KK] [Algebra (Qb p) KK] (af : F1 →* RingAut KK) (KK' : Type) [Field KK'] [Algebra (Qb p) KK'] (af' : F1 →* RingAut KK')
    (D : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] (pr : D →* padicAbsGaloisGroup p)
    (Φ : D →* RingAut KK) (Φ' : D →* RingAut KK') (κ : D →* MulAut F1) (σ : padicAbsGaloisGroup p) (φ : MulAut F1),
    ProP p F1 → MarkSys p α1 β1 y → IsGaloisTowerRamifiedAtCusps (Qb p) af ⊥ y g1 → IsGaloisTowerRamifiedAtCusps (Qb p) af' ⊥ y g1 → IsArithmeticSemilinearAction p af pr Φ → IsArithmeticSemilinearAction p af' pr Φ' →
    (∀ (d : D) (f : F1), Φ d * af f * (Φ d)⁻¹ = af (κ d f) ∧ Φ' d * af' f * (Φ' d)⁻¹ = af' (κ d f)) →
    Continuous φ → ProPCurveIsomorphisms.PreservesCuspClasses y y φ →
    (∃ W : Subgroup (padicAbsGaloisGroup p), IsOpen (W : Set (padicAbsGaloisGroup p)) ∧ ∀ d : D, pr d ∈ W →
      ∃ d' : D, pr d' = σ * pr d * σ⁻¹ ∧ ∀ f : F1, φ (κ d f) = κ d' (φ f)) →
    ∃! θ : KK ≃+* KK', ProPCurveIsomorphisms.Semi p σ θ ∧ ∀ (f : F1) (z : KK), θ (af f z) = af' (φ f) (θ z)
def Act_Cut : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (n : ℕ)
    (x : Fin n → π.ker) (U : Subgroup π.ker) (EU : Subgroup E) (Γ1 : Subgroup (padicAbsGaloisGroup p)) (E1 : Type) [Group E1] [TopologicalSpace E1] [IsTopologicalGroup E1] [CompactSpace E1] [T2Space E1]
    [TotallyDisconnectedSpace E1]
    (π1 : E1 →* Γ1) (Q : EU →* E1) (q : U →* π1.ker) (g1 n1 : ℕ) (α1 β1 : Fin g1 → π1.ker) (y : Fin n1 → π1.ker)
    (cb : Fin n1 → Fin n) (tb : Fin n1 → π.ker), Continuous π → (∀ e : E, PreservesCuspClasses₂ x (MulAut.conjNormal e)) → IsOpenNormalInExtension p π U →
    Quo p π U EU π1 Q q → ListsCuspDoubleCosets x U cb tb → Img x q cb tb y → MarkSys p α1 β1 y →
    CrossedProductExtension.IsCurveE p π1.ker.subtype π1 y g1 →
    ∃ (KK : Type) (_ : Field KK) (_ : Algebra (Qb p) KK) (ac : E →* RingAut KK) (af : π1.ker →* RingAut KK),
      (∀ e : E, ProPCurveIsomorphisms.Semi p (π e : padicAbsGaloisGroup p) (ac e : KK ≃+* KK)) ∧ (∀ z : KK, IsOpen {e : E | ac e z = z}) ∧
      (∀ u : U, ac ((u : π.ker) : E) = af (q u)) ∧ IsGaloisTowerRamifiedAtCusps (Qb p) af ⊥ y g1
def Iso_Cut : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker) (U : Subgroup π.ker) (EU : Subgroup E)
    (F1 : Type) [Group F1] [TopologicalSpace F1] [IsTopologicalGroup F1] [CompactSpace F1] [T2Space F1]
    [TotallyDisconnectedSpace F1] (q : U →* F1) (g1 n1 : ℕ) (α1 β1 : Fin g1 → F1) (y : Fin n1 → F1)
    (cb : Fin n1 → Fin n) (tb : Fin n1 → π.ker) (KK : Type) [Field KK] [Algebra (Qb p) KK] (ac : E →* RingAut KK)
    (KK' : Type) [Field KK'] [Algebra (Qb p) KK'] (ac' : E →* RingAut KK'), IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π → Function.Surjective π →
    1 ≤ n → 3 ≤ 2 * g + n → PreAll α β x →
    (∀ e : E, PreservesCuspClasses₂ x (MulAut.conjNormal e)) → IsOpenNormalInExtension p π U → IsOpen (EU : Set E) →
    (∀ f : π.ker, (f : E) ∈ EU ↔ f ∈ U) → Up p U q → ListsCuspDoubleCosets x U cb tb → Img x q cb tb y → MarkSys p α1 β1 y →
    IsSemilinearTowerAction₂ p π (QuotientKernel q) x g ac → IsSemilinearTowerAction₂ p π (QuotientKernel q) x g ac' →
    ∃ θ : KK ≃ₐ[Qb p] KK', ∀ (e : E) (z : KK), θ (ac e z) = ac' e (θ z)
def End_Cut : Prop := ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker) (KK : Type) [Field KK] [Algebra (Qb p) KK] (ac : E →* RingAut KK), IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π → Function.Surjective π →
    1 ≤ n → 3 ≤ 2 * g + n → PreAll α β x →
    (∀ e : E, PreservesCuspClasses₂ x (MulAut.conjNormal e)) → Mal ⊥ x → IsSemilinearTowerAction₂ p π ⊥ x g ac →
    ∃ (M : Type) (_ : Field M) (_ : Algebra (RatFunc (Qb p)) M) (_ : FiniteDimensional (RatFunc (Qb p)) M)
    (_ : Algebra (Qb p) M) (_ : IsScalarTower (Qb p) (RatFunc (Qb p)) M) (b : Fin n → Place (Qb p) M)
      (S : Finset (Place (Qb p) M)) (ρ : GaM M →* π.ker) (a : Γ →* RingAut M) (ε : ℕ+ → Qb p)
      (Φ : E →* RingAut (CrossedProductExtension.Fx ρ)), IsQuotW p π.ker.subtype π x g M b S ρ a ε Φ
def Full_Cut : Prop := ∀ (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
    [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]
    (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (S : Finset (Place (Qb p) M)) (ρ : GaM M →* F) (m : ℕ) (e : Fin m → F),
    S.Nonempty → Continuous ρ → Function.Surjective ρ → (∀ γ : GaM M, InAll S γ → ρ γ = 1) → FreeAll e →
    m + 1 = 2 * FunctionFieldAdelesRiemannRoch.gen (Qb p) M + S.card → ∀ γ : GaM M, ρ γ = 1 → InAll S γ

end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal
