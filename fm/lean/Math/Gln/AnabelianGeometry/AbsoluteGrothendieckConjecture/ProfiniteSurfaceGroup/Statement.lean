import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.Defs

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def OpenSubgroupProPQuotientType : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g n : ℕ) (α β : Fin g → F) (x : Fin n → F) (U : Subgroup F), 1 ≤ n → 3 ≤ 2 * g + n → PreAll α β x →
    IsOpen (U : Set F) →
    (∃ (F1 : Type) (_ : Group F1) (_ : TopologicalSpace F1) (_ : IsTopologicalGroup F1) (_ : CompactSpace F1)
    (_ : T2Space F1) (_ : TotallyDisconnectedSpace F1) (q : U →* F1), Up p U q) ∧
    (∃ (n1 : ℕ) (cb : Fin n1 → Fin n) (tb : Fin n1 → F), ListsCuspDoubleCosets x U cb tb) ∧
    ∀ (F1 : Type) [Group F1] [TopologicalSpace F1] [IsTopologicalGroup F1] [CompactSpace F1] [T2Space F1]
    [TotallyDisconnectedSpace F1] (q : U →* F1) (n1 : ℕ) (cb : Fin n1 → Fin n) (tb : Fin n1 → F),
      Up p U q → ListsCuspDoubleCosets x U cb tb → ProP p F1 ∧ ∃ (g1 : ℕ) (α1 β1 : Fin g1 → F1) (y : Fin n1 → F1) (u : Fin n1 → U),
        ListsCuspDoubleCosets x U cb (fun b : Fin n1 => (u b : F) * tb b) ∧ Img x q cb (fun b : Fin n1 => (u b : F) * tb b) y ∧
        MarkSys p α1 β1 y ∧ 2 * g1 + n1 = U.index * (2 * g + n - 2) + 2
def FaithfulActionStatement : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g n : ℕ) (α β : Fin g → F) (x : Fin n → F)
    (U : Subgroup F) (F1 : Type) [Group F1] [TopologicalSpace F1] [IsTopologicalGroup F1] [CompactSpace F1] [T2Space F1]
    [TotallyDisconnectedSpace F1] (q : U →* F1), 1 ≤ n → 3 ≤ 2 * g + n → PreAll α β x → IsOpen (U : Set F) → U.Normal → Up p U q →
    ∀ s : F, (∀ u u' : U, (u' : F) = s * u * s⁻¹ → q u' = q u) → s ∈ U
def ComparisonStatement : Prop := p ≠ 2 → ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g n : ℕ) (α β : Fin g → F) (x : Fin n → F)
    (U : Subgroup F) (F1 : Type) [Group F1] [TopologicalSpace F1] [IsTopologicalGroup F1] [CompactSpace F1] [T2Space F1]
    [TotallyDisconnectedSpace F1] (q : U →* F1)
    (g1 n1 : ℕ) (α1 β1 : Fin g1 → F1) (y : Fin n1 → F1) (cb : Fin n1 → Fin n) (tb : Fin n1 → F)
    (KK : Type) [Field KK] [Algebra k KK] (ac : F →* RingAut KK) (af : F1 →* RingAut KK), 1 ≤ n → 3 ≤ 2 * g + n → PreAll α β x →
    IsOpen (U : Set F) → U.Normal → Up p U q → ListsCuspDoubleCosets x U cb tb → Img x q cb tb y → MarkSys p α1 β1 y →
    Lin k ac → (∀ u : U, ac u = af (q u)) → IsGaloisTowerRamifiedAtCusps k af ⊥ y g1 → IsGaloisTowerRamifiedAtCusps k ac (QuotientKernel q) x g
def TowerChainUnion : Prop := ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (x : Fin n → π.ker) (N : ℕ → Subgroup π.ker) (KK : ℕ → Type) [∀ i : ℕ, Field (KK i)]
    [∀ i : ℕ, Algebra (Qb p) (KK i)] (ac : ∀ i : ℕ, E →* RingAut (KK i)) (j : ∀ i : ℕ, KK i →ₐ[Qb p] KK (i + 1)),
    Continuous π → (∀ i : ℕ, IsSemilinearTowerAction₂ p π (N i) x g (ac i) ∧ Mal (N i) x) →
    (∀ (i : ℕ) (e : E) (z : KK i), j i (ac i e z) = ac (i + 1) e (j i z)) →
    (∀ (i : ℕ) (z : KK (i + 1)), (∀ f ∈ N i, ac (i + 1) (f : E) z = z) → ∃ w : KK i, j i w = z) →
    (∀ f : π.ker, (∀ i : ℕ, f ∈ N i) → f = 1) →
    Mal ⊥ x ∧ ∃ (L : Type) (_ : Field L) (_ : Algebra (Qb p) L) (al : E →* RingAut L), IsSemilinearTowerAction₂ p π ⊥ x g al
omit [Fact p.Prime] in
def PerfectnessStatement : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (M : Type) [Field M] [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M]
    [Algebra k M] [IsScalarTower k (RatFunc k) M]
    (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (S : Finset (Place k M)) (ρ : GaM M →* F) (m : ℕ) (e : Fin m → F),
    S.Nonempty → Continuous ρ → Function.Surjective ρ → (∀ γ : GaM M, InAll S γ → ρ γ = 1) → FreeAll e →
    1 ≤ m → m + 1 = 2 * FunctionFieldAdelesRiemannRoch.gen k M + S.card → Perf S ρ
def WeakStatement : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker) (U : Subgroup π.ker), IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π → Function.Surjective π →
    1 ≤ n → 3 ≤ 2 * g + n → PreAll α β x →
    MkAll p π x → IsOpenNormalInExtension p π U → HypW p π x U → QuotientIsMarkedExtension p π x U
def LocalTheoremMarkedQuotient : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker), IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π → Function.Surjective π →
    1 ≤ n → 3 ≤ 2 * g + n → PreAll α β x →
    MkAll p π x → (∀ N : Subgroup π.ker, IsOpen (N : Set π.ker) → ∃ U ≤ N, IsOpenNormalInExtension p π U ∧ QuotientIsMarkedExtension p π x U) →
    IsQuotE p π.ker.subtype π x g False
def LocalTheoremAlgebraicForm : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker), IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π → Function.Surjective π →
    1 ≤ n → 3 ≤ 2 * g + n → PreAll α β x →
    MkAll p π x → (∀ N : Subgroup π.ker, IsOpen (N : Set π.ker) → ∃ U ≤ N, IsOpenNormalInExtension p π U ∧ HypW p π x U) →
    IsQuotE p π.ker.subtype π x g False
def IsGaloisGroupUnramifiedOutside : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker), IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π → Function.Surjective π →
    1 ≤ n → 3 ≤ 2 * g + n → PreAll α β x →
    MkAll p π x → (∀ N : Subgroup π.ker, IsOpen (N : Set π.ker) → ∃ U ≤ N, IsOpenNormalInExtension p π U ∧ HypW p π x U) →
    IsQuotE p π.ker.subtype π x g True

end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal
