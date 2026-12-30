import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.Defs

namespace AbsoluteGrothendieck.CurveGroupType
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.LocalLinesDensityOne (Geo)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll ListsCuspDoubleCosets IsCompatiblePrimitiveRootSystem₃ NuA IsQuotW IsQuotE)
noncomputable section

def QuadraticWordNormalForm : Prop := ∀ (G : Type) [Group G] (α : Type) (A : Finset α) (e : α → G) (s : ℕ)
    (w : Fin (s + 1) → List (α × Bool)), Quad w → Conn w →
    (∀ (j : Fin (s + 1)) (a : α) (b : Bool), (a, b) ∈ w j → a ∈ A) →
    ∃ (g r : ℕ) (a b : Fin g → G) (y : Fin (s + 1) → G) (z : Fin r → G), 2 * g + s + r = A.card ∧ rel a b y = 1 ∧
      (∀ j : Fin (s + 1), ∃ c ∈ Subgroup.closure (e '' (A : Set α)), y j = c * ev e (w j) * c⁻¹) ∧
      Subgroup.closure (Set.range (Sum.elim (bs a b y) z)) = Subgroup.closure (e '' (A : Set α))
def OpenSubgroupHasType : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g n : ℕ) (α β : Fin g → F) (x : Fin n → F) (U : Subgroup F)
    (n1 : ℕ) (cb : Fin n1 → Fin n) (tb : Fin n1 → F), 1 ≤ n → PreAll α β x → IsOpen (U : Set F) → ListsCuspDoubleCosets x U cb tb →
    ∃ (g1 : ℕ) (α1 β1 : Fin g1 → U) (y : Fin n1 → U), IsConjCuspElements x U cb tb y ∧ PreAll α1 β1 y ∧
      2 * (g1 : ℤ) - 2 + n1 = U.index * (2 * (g : ℤ) - 2 + n)
def QuotientByCuspInertia : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (F' : Type) [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F'] [CompactSpace F'] [T2Space F']
    [TotallyDisconnectedSpace F']
    (g n n' : ℕ) (α β : Fin g → F) (x : Fin (n + n') → F) (q : F →* F'), PreAll α β x →
    Kill (Set.range fun c : Fin n' => x (Fin.natAdd n c)) q →
    PreAll (fun i : Fin g => q (α i)) (fun i : Fin g => q (β i)) fun c : Fin n => q (x (Fin.castAdd n' c))
def TypeTheorem : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (M : Type) [Field M] [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M]
    [Algebra k M] [IsScalarTower k (RatFunc k) M]
    (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (n : ℕ) (b : Fin n → Place k M) (S : Finset (Place k M)) (ρ : GaM M →* F),
    Cardinal.mk k ≤ Cardinal.continuum → Lists b S → IsUnramifiedOutsideGroup S ρ →
    ∃ (α β : Fin (FunctionFieldAdelesRiemannRoch.gen k M) → F) (x : Fin n → F) (ε : ℕ+ → k), PreAll α β x ∧ GeneratesInertiaImages b ρ x ∧ IsCompatiblePrimitiveRootSystem₃ ε ∧
      ∀ c : Fin n, ∃ γ : GaM M, NuA ε (b c) γ ∧ IsConj (ρ γ) (x c)

section
variable (p : ℕ) [Fact p.Prime]
def CurveGroupLocalHypotheses : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ) (x : Fin n → π.ker),
    IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π → Function.Surjective π → 1 ≤ n → 3 ≤ 2 * g + n →
    IsQuotE p π.ker.subtype π x g True →
    ∃ (α β : Fin g → π.ker) (x' : Fin n → π.ker), (∀ c : Fin n, ConjCyc (x c) (x' c)) ∧ Hyp p π α β x' ∧
      IsQuotE p π.ker.subtype π x' g True
def LocalTheoremEquivalenceForCurves : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ),
    IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π → Function.Surjective π → 1 ≤ n → 3 ≤ 2 * g + n →
    ((∃ (α β : Fin g → π.ker) (x : Fin n → π.ker), Hyp p π α β x) ↔
      ∃ x : Fin n → π.ker, IsQuotE p π.ker.subtype π x g True)
def PadicInstanceOfLocalHypotheses : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
    [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]
    (n : ℕ) (b : Fin n → Place (Qb p) M) (S : Finset (Place (Qb p) M)) (a : Γ →* RingAut M),
    IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Lists b S → Mod p b a → 1 ≤ n → 3 ≤ 2 * FunctionFieldAdelesRiemannRoch.gen (Qb p) M + n →
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E)
      (_ : T2Space E) (_ : TotallyDisconnectedSpace E) (π : E →* Γ) (α β : Fin (FunctionFieldAdelesRiemannRoch.gen (Qb p) M) → π.ker) (x : Fin n → π.ker)
      (ρ : GaM M →* π.ker) (ε : ℕ+ → Qb p) (Φ : E →* RingAut (CrossedProductExtension.Fx ρ)),
      Continuous π ∧ Function.Surjective π ∧ IsUnramifiedOutsideGroup S ρ ∧
      IsQuotW p π.ker.subtype π x (FunctionFieldAdelesRiemannRoch.gen (Qb p) M) M b S ρ a ε Φ ∧ Hyp p π α β x
def ExistsMarkedExtensionInstance : Prop := p ≠ 2 → ∀ g n : ℕ, 1 ≤ n → 3 ≤ 2 * g + n →
    ∃ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E)
      (_ : T2Space E) (_ : TotallyDisconnectedSpace E) (π : E →* Γ) (α β : Fin g → π.ker) (x : Fin n → π.ker),
      IsOpen (Γ : Set (padicAbsGaloisGroup p)) ∧ Continuous π ∧ Function.Surjective π ∧ Hyp p π α β x
end

def Bas_Cut : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g m : ℕ) (α β : Fin g → F) (x : Fin (m + 1) → F),
    PreAll α β x ↔ rel α β x = 1 ∧ FreeOn Finset.univ (bs α β x)
def Word_Cut : Prop := ∀ g m : ℕ, ∃ v : Fin (m + 1) → List ((Fin g ⊕ Fin g ⊕ Fin m) × Bool), Quad v ∧
    ∀ (G : Type) [Group G] (α β : Fin g → G) (x : Fin (m + 1) → G), rel α β x = 1 →
      ∀ c : Fin (m + 1), ev (bs α β x) (v c) = x c
def Sch_Cut : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ι : Type) [Fintype ι] (e : ι → F) (U : Subgroup F),
    FreeOn Finset.univ e → IsOpen (U : Set F) →
    ∃ (σ : Fin U.index → F) (pt : F → Fin U.index) (s : Fin U.index × ι → U) (A : Finset (Fin U.index × ι)),
      IsCosetTransversal U σ pt ∧ IsSchreierSystem σ pt e s ∧ (∀ a : Fin U.index × ι, a ∉ A → s a = 1) ∧
      A.card + U.index = U.index * Fintype.card ι + 1 ∧ FreeOn A s
def Lift_Cut : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ι : Type) (e : ι → F) (n : ℕ) (v : Fin n → List (ι × Bool))
    (x : Fin n → F) (U : Subgroup F) (N : ℕ) (σ : Fin N → F) (pt : F → Fin N) (s : Fin N × ι → U)
    (n1 : ℕ) (cb : Fin n1 → Fin n) (tb : Fin n1 → F), Quad v → (∀ c : Fin n, ev e (v c) = x c) →
    IsOpen (U : Set F) → IsCosetTransversal U σ pt → IsSchreierSystem σ pt e s → ListsCuspDoubleCosets x U cb tb →
    ∃ w : Fin n1 → List ((Fin N × ι) × Bool), Quad w ∧ IsConjCuspElements x U cb tb fun b : Fin n1 => ev s (w b)
def Cnt_Cut : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (α : Type) (A : Finset α) (e : α → F) (κ : Type) [Fintype κ]
    (e' : κ → F), FreeOn A e → Fintype.card κ = A.card →
    Subgroup.closure (e '' (A : Set α)) ≤ Subgroup.closure (Set.range e') → FreeOn Finset.univ e'
def Con_Cut : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g n : ℕ) (α β : Fin g → F) (x : Fin n → F) (U : Subgroup F)
    (n1 : ℕ) (cb : Fin n1 → Fin n) (tb : Fin n1 → F) (κ : Type) (s : κ → U) (w : Fin n1 → List (κ × Bool)),
    PreAll α β x → IsOpen (U : Set F) → ListsCuspDoubleCosets x U cb tb → Quad w → (IsConjCuspElements x U cb tb fun b : Fin n1 => ev s (w b)) → Conn w
def Zero_Cut : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g n : ℕ) (α β : Fin g → F) (x : Fin n → F) (U : Subgroup F)
    (s : ℕ) (cb : Fin (s + 1) → Fin n) (tb : Fin (s + 1) → F) (g1 r : ℕ) (a b : Fin g1 → U) (y : Fin (s + 1) → U)
    (z : Fin r → U), PreAll α β x → IsOpen (U : Set F) → ListsCuspDoubleCosets x U cb tb → IsConjCuspElements x U cb tb y → rel a b y = 1 →
    FreeOn Finset.univ (Sum.elim (bs a b y) z) → r = 0

def Cov_Cut : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (M : Type) [Field M] [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M]
    [Algebra k M] [IsScalarTower k (RatFunc k) M]
    (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (m : ℕ) (y : Fin m → k) (D : Finset k) (S : Finset (Place k M))
    (π : Geo k (AlgebraicClosure M) →* F), CurveSurfaceGroup.IsBranchLocusOverLine D S → (∀ a : k, a ∈ D ↔ ∃ c : Fin m, y c = a) → PuncturedLineGroup.Grp k y π →
    ∃ (U : Subgroup F) (ρ : GaM M →* U), IsOpen (U : Set F) ∧ U.index = Module.finrank (RatFunc k) M ∧
      Cv π U ρ ∧ IsUnramifiedOutsideGroup S ρ
def Dbl_Cut : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (M : Type) [Field M] [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M]
    [Algebra k M] [IsScalarTower k (RatFunc k) M]
    (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (m : ℕ) (y : Fin m → k) (S : Finset (Place k M))
    (π : Geo k (AlgebraicClosure M) →* F) (ζ : ℕ+ → AlgebraicClosure M) (ν : Fin (m + 1) → Geo k (AlgebraicClosure M))
    (U : Subgroup F) (ρ : GaM M →* U) (n1 : ℕ) (b : Fin n1 → Place k M), Function.Injective y →
    (∀ V : Place k M, V ∈ S ↔ LiesOverInfty V ∨ ∃ c : Fin m, LiesOver V (Polynomial.X - Polynomial.C (y c))) →
    Continuous π → Function.Surjective π → PuncturedLineGroup.Sys ζ → PuncturedLineGroup.AreCanonicalGenerators k y ζ ν → IsOpen (U : Set F) → Cv π U ρ → Lists b S →
    ∃ (cb : Fin n1 → Fin (m + 1)) (tb : Fin n1 → F), ListsCuspDoubleCosets (fun c : Fin (m + 1) => π (ν c)) U cb tb ∧
      ∀ x : Fin n1 → U, IsConjCuspElements (fun c : Fin (m + 1) => π (ν c)) U cb tb x → GeneratesInertiaImages b ρ x
def OpenCurveCuspQuotient : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (M : Type) [Field M] [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M]
    [Algebra k M] [IsScalarTower k (RatFunc k) M]
    (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (F' : Type) [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F'] [CompactSpace F'] [T2Space F']
    [TotallyDisconnectedSpace F']
    (S S' : Finset (Place k M)) (ρ : GaM M →* F) (ρ' : GaM M →* F') (n n' : ℕ) (b : Fin (n + n') → Place k M)
    (x : Fin (n + n') → F'), IsUnramifiedOutsideGroup S ρ → IsUnramifiedOutsideGroup S' ρ' → Lists b S' → Lists (fun c : Fin n => b (Fin.castAdd n' c)) S →
    GeneratesInertiaImages b ρ' x → ∃ q : F' →* F, (∀ γ : GaM M, q (ρ' γ) = ρ γ) ∧ Kill (Set.range fun c : Fin n' => x (Fin.natAdd n c)) q ∧
      GeneratesInertiaImages (fun c : Fin n => b (Fin.castAdd n' c)) ρ fun c : Fin n => q (x (Fin.castAdd n' c))
def Pui_Cut : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (M : Type) [Field M] [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M]
    [Algebra k M] [IsScalarTower k (RatFunc k) M]
    (ε ε' : ℕ+ → k) (V : Place k M), IsCompatiblePrimitiveRootSystem₃ ε → IsCompatiblePrimitiveRootSystem₃ ε' → (∃ γ : GaM M, NuA ε V γ) ∧
    ∀ γ γ' : GaM M, NuA ε V γ → NuA ε' V γ' → ConjCyc γ γ'

section
variable (p : ℕ) [Fact p.Prime]
def BranchCycleArgument : Prop := ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
    [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]
    (g n : ℕ) (x : Fin n → π.ker) (b : Fin n → Place (Qb p) M) (S : Finset (Place (Qb p) M)) (ρ : GaM M →* π.ker)
    (a : Γ →* RingAut M) (ε : ℕ+ → Qb p) (Φ : E →* RingAut (CrossedProductExtension.Fx ρ)),
    IsQuotW p π.ker.subtype π x g M b S ρ a ε Φ → ProfiniteSurfaceGroupLocal.MkAll p π x
def Ex_Cut : Prop := ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
    [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]
    (n : ℕ) (b : Fin n → Place (Qb p) M) (S : Finset (Place (Qb p) M)) (a : Γ →* RingAut M),
    IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Lists b S → Mod p b a →
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E)
      (_ : T2Space E) (_ : TotallyDisconnectedSpace E) (π : E →* Γ) (ρ : GaM M →* π.ker) (Φ : E →* RingAut (CrossedProductExtension.Fx ρ)),
      Continuous π ∧ Function.Surjective π ∧ IsUnramifiedOutsideGroup S ρ ∧ ∀ (x : Fin n → π.ker) (ε : ℕ+ → Qb p), IsCompatiblePrimitiveRootSystem₃ ε →
        (∀ c : Fin n, ∃ γ : GaM M, NuA ε (b c) γ ∧ IsConj (ρ γ) (x c)) →
        IsQuotW p π.ker.subtype π x (FunctionFieldAdelesRiemannRoch.gen (Qb p) M) M b S ρ a ε Φ
def Mod_Cut : Prop := (∀ (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
    [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]
    (n : ℕ) (b : Fin n → Place (Qb p) M), ∃ (Γ : Subgroup (padicAbsGaloisGroup p)) (a : Γ →* RingAut M),
      IsOpen (Γ : Set (padicAbsGaloisGroup p)) ∧ Mod p b a) ∧
    ∀ g n : ℕ, ∃ (M : Type) (_ : Field M) (_ : Algebra (RatFunc (Qb p)) M) (_ : FiniteDimensional (RatFunc (Qb p)) M)
      (_ : Algebra (Qb p) M) (_ : IsScalarTower (Qb p) (RatFunc (Qb p)) M) (b : Fin n → Place (Qb p) M),
      FunctionFieldAdelesRiemannRoch.gen (Qb p) M = g ∧ Function.Injective b
end

end
end AbsoluteGrothendieck.CurveGroupType
