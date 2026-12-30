import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InvariantCentralSubgroup.Statement

namespace AbsoluteGrothendieck.ProLSurfaceCentralSubgroup
open AbsoluteGrothendieck.SecondMomentDistributions TensorProduct
noncomputable section
variable (l : ℕ) [Fact l.Prime]

def SecondAuxiliaryStatement : Prop :=
  ∀ (Y : Type) (wt : Y → ℕ), (∀ y : Y, 1 ≤ wt y) → ∀ (d : ℕ) (φ : T l Y →ₗ[ZMod l] ZMod l),
    ∃ D : T l Y →ₗ[ZMod l] T l Y,
      (∀ e ∈ HomogeneousSubmodule₂ l wt d, D e = algebraMap (ZMod l) (T l Y) (φ e)) ∧
      ∀ k : ℕ, ∀ v ∈ HomogeneousSubmodule₂ l wt (d + k), D v ∈ HomogeneousSubmodule₂ l wt k ∧ ∀ t : T l Y, D (v * t) = D v * t

def IsFreePair {A : Type} [Ring A] [Algebra (ZMod l) A] (u v : A) : Prop :=
  Function.Injective (FreeAlgebra.lift (ZMod l) (![u, v] : Fin 2 → A))

def HomogeneousPairFreeOrPowers : Prop :=
  ∀ (Y : Type) (wt : Y → ℕ), (∀ y : Y, 1 ≤ wt y) → ∀ (m n : ℕ) (u v : T l Y), 1 ≤ m → 1 ≤ n →
    u ∈ HomogeneousSubmodule₂ l wt m → v ∈ HomogeneousSubmodule₂ l wt n → u ≠ 0 → v ≠ 0 →
    IsFreePair l u v ∨ ∃ (k p q : ℕ) (z : T l Y) (α β : ZMod l), 1 ≤ k ∧ z ∈ HomogeneousSubmodule₂ l wt k ∧
      m = k * p ∧ n = k * q ∧ u = α • z ^ p ∧ v = β • z ^ q

def IndependentBracketsOneBidegree : Prop :=
  ∀ (A : Type) [Ring A] [Algebra (ZMod l) A] (u v : A), IsFreePair l u v → ∀ R : ℕ,
    LinearIndependent (ZMod l) fun i : Fin R =>
      br ((br u)^[(i : ℕ)] v) ((br u)^[2 * R - (i : ℕ)] v)

def CommutingPrimitiveHomogeneous : Prop :=
  ∀ (Y : Type) (wt : Y → ℕ), (∀ y : Y, 1 ≤ wt y) → ∀ (m n : ℕ) (u v : T l Y), 1 ≤ m → m ≤ n →
    u ∈ HomogeneousSubmodule₂ l wt m → v ∈ HomogeneousSubmodule₂ l wt n → u ≠ 0 → v ≠ 0 → Prim l u → Prim l v → u * v = v * u →
    ∃ (c : ℕ) (β : ZMod l), n = m * l ^ c ∧ v = β • u ^ l ^ c

def NonProcyclicManyLeadingForms : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (Y : Type) (wt : Y → ℕ) (K : ℕ → Subgroup G) (ld : ℕ → G → T l Y), IsLocallyFinitePositiveWeight wt → Lead l wt K ld →
    ∀ H : Subgroup G, IsClosed (H : Set G) → H ≤ Der G → ¬ IsProcyclicSubgroup H → ∀ R : ℕ,
    ∃ (d : ℕ) (h : Fin R → G), 1 ≤ d ∧ (∀ i : Fin R, h i ∈ H ∧ h i ∈ K d) ∧
      LinearIndependent (ZMod l) fun i : Fin R => ld d (h i)

def IteratedBracketNorms : Prop :=
  ∀ (P : Type) [Group P] [Fintype P], ¬ l ∣ Nat.card P → ∀ R : ℕ, ∃ R' : ℕ,
    ∀ (Y : Type) (wt : Y → ℕ), (∀ y : Y, 1 ≤ wt y) → ∀ (d : ℕ) (E : Type) [AddCommGroup E]
      [Module (ZMod l) E] (ρ : Representation (ZMod l) P E) (em : E →ₗ[ZMod l] T l Y),
      Function.Injective em → (∀ e : E, em e ∈ HomogeneousSubmodule₂ l wt d) →
      ∀ (W : Submodule (ZMod l) E) (e : Fin R' → E), (∀ i : Fin R', e i ∈ W) →
        LinearIndependent (ZMod l) e → ∀ j : ℕ, 2 * Nat.card P ≤ j → (l - 1) ∣ (j + 1) →
        ∃ a ∈ W, ∃ b : Fin R → E, (∀ t : Fin R, b t ∈ W) ∧
          LinearIndependent (ZMod l) fun t : Fin R =>
            ∑ π : P, (br (em (ρ π a)))^[j] (em (ρ π (b t)))

def ClassDuality : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module (ZMod l) V] (ι : Type) [Finite ι] (R : ℕ)
    (v : ι → Fin R → V), Nat.card ι < l ^ R → (∀ i : ι, LinearIndependent (ZMod l) (v i)) →
    ∃ f : V →ₗ[ZMod l] ZMod l, ∀ i : ι, ∃ t : Fin R, f (v i t) ≠ 0

def Tfg (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] : Prop :=
  ∃ S : Set G, S.Finite ∧ (Subgroup.closure S).topologicalClosure = ⊤

def CharacteristicSubgroupsCofinal : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G], Tfg G →
    ∀ U : Subgroup G, IsOpen (U : Set G) → ∃ V : Subgroup G, IsOpen (V : Set G) ∧ V.Normal ∧ V ≤ U ∧
      ∀ φ : G →* G, Continuous φ → ∀ x ∈ V, φ x ∈ V

def AssemblyStatement : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] (Φ : Type) [Group Φ] (act : Φ →* MulAut G) (N : Subgroup Φ)
    (ι : Type) [Finite ι] [Nonempty ι] (B : ι → Subgroup G) (U : Subgroup G)
    (Y : Type) (wt : Y → ℕ) (K : ℕ → Subgroup G) (ld : ℕ → G → T l Y), IsLocallyFinitePositiveWeight wt → Lead l wt K ld →
    Tfg G → N.Normal → ¬ l ∣ N.index → (∀ π ∈ N, Tr l (act π).toMonoidHom) →
    (∀ π : Φ, Continuous (act π)) →
    (∀ i : ι, IsClosed (B i : Set G) ∧ B i ≤ Der G ∧ ¬ IsProcyclicSubgroup (B i)) → IsOpen (U : Set G) →
    ∃ M C : Subgroup G, Cen l act B U M C

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

structure Tau {Y : Type} (wt : Y → ℕ) (τ : ℕ → G → T l Y) : Prop where
  uni : ∀ n : ℕ, ∀ g ∈ Der G, τ n g - 1 ∈ J l wt 1
  mul : ∀ n : ℕ, ∀ g ∈ Der G, ∀ h ∈ Der G, τ n (g * h) - τ n g * τ n h ∈ J l wt n
  cmp : ∀ m n : ℕ, m ≤ n → ∀ g ∈ Der G, τ n g - τ m g ∈ J l wt m
  closed : ∀ n : ℕ, IsClosed {g : G | g ∈ Der G ∧ τ n g - 1 ∈ J l wt n}
  sep : ∀ g ∈ Der G, (∀ n : ℕ, τ n g - 1 ∈ J l wt n) → g = 1
  conj : ∀ n : ℕ, ∀ g ∈ Der G, τ n g - 1 ∈ J l wt n → ∀ x : G,
    τ (n + 1) (x * g * x⁻¹) - τ (n + 1) g ∈ J l wt (n + 1)
  char : ∀ φ : G →* G, Continuous φ → ∀ n : ℕ, ∀ g ∈ Der G, τ n g - 1 ∈ J l wt n →
    τ n (φ g) - 1 ∈ J l wt n
  triv : ∀ φ : G →* G, Continuous φ → Tr l φ → ∀ n : ℕ, ∀ g ∈ Der G, τ n g - 1 ∈ J l wt n →
    τ (n + 1) (φ g) - τ (n + 1) g ∈ J l wt (n + 1)
  grp : ∀ n : ℕ, ∃ Δ : T l Y →ₐ[ZMod l] T l Y ⊗[ZMod l] T l Y,
    (∀ y : Y, Δ (FreeAlgebra.ι (ZMod l) y) - cop l Y (FreeAlgebra.ι (ZMod l) y) ∈ J2 l wt (wt y + 1)) ∧
    ∀ g ∈ Der G, Δ (τ n g) = τ n g ⊗ₜ[ZMod l] τ n g
end

def AuxiliaryGroupStatement : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (Y : Type) (wt : Y → ℕ) (τ : ℕ → G → T l Y), IsLocallyFinitePositiveWeight wt → Tau l wt τ →
    ∃ (K : ℕ → Subgroup G) (ld : ℕ → G → T l Y), Lead l wt K ld

section HNN
variable {X : Type}

def wtY : Option (X × ℕ) → ℕ
  | none => 1
  | some (_, j) => j + 1

def oneAddGenerator (x : X) : T l (Option (X × ℕ)) := 1 + FreeAlgebra.ι (ZMod l) (some (x, 0))

def oneAddExtraGenerator (X : Type) : T l (Option (X × ℕ)) := 1 + FreeAlgebra.ι (ZMod l) none

def sig (w : FreeMonoid X) : T l (Option (X × ℕ)) →ₐ[ZMod l] T l (Option (X × ℕ)) :=
  FreeAlgebra.lift (ZMod l) fun y : Option (X × ℕ) =>
    match y with
    | none => FreeMonoid.lift (oneAddGenerator l) w * oneAddExtraGenerator l X - 1
    | some (x, j) => FreeAlgebra.ι (ZMod l) (some (x, j)) + FreeAlgebra.ι (ZMod l) (some (x, j + 1))

def Gam (w : FreeMonoid X) : Submonoid (T l (Option (X × ℕ))) :=
  Submonoid.closure ({oneAddExtraGenerator l X} ∪ {t | ∃ (x : X) (i : ℕ), t = (sig l w ^ i) (oneAddGenerator l x)})
end HNN

def TwistSubOneRaisesOrder : Prop :=
  ∀ (X : Type) (w : FreeMonoid X), FreeMonoid.lift (oneAddGenerator l) w - 1 ∈ J l wtY 2 →
    ∀ k : ℕ, ∀ t ∈ J l (wtY (X := X)) k, sig l w t - t ∈ J l wtY (k + 1)

def GroupLikeDeformedCoproduct : Prop :=
  ∀ (X : Type) (w : FreeMonoid X), FreeMonoid.lift (oneAddGenerator l) w - 1 ∈ J l wtY 2 →
    ∃ Δ : T l (Option (X × ℕ)) →ₐ[ZMod l] T l (Option (X × ℕ)) ⊗[ZMod l] T l (Option (X × ℕ)),
      (∀ y : Option (X × ℕ), Δ (FreeAlgebra.ι (ZMod l) y) - cop l _ (FreeAlgebra.ι (ZMod l) y) ∈
        J2 l wtY (wtY y + 1)) ∧ ∀ u ∈ Gam l w, Δ u = u ⊗ₜ[ZMod l] u

def Filt {S : Type} [Ring S] [Algebra (ZMod l) S] (I : ℕ → Submodule (ZMod l) S) (N : ℕ) : Prop :=
  (1 : S) ∈ I 0 ∧ (∀ k : ℕ, I (k + 1) ≤ I k) ∧
    (∀ j k : ℕ, ∀ s ∈ I j, ∀ t ∈ I k, s * t ∈ I (j + k)) ∧ I N = ⊥

def PsiEq {X S : Type} [Ring S] [Algebra (ZMod l) S] (α β : Sˣ) (ξ : X → Sˣ)
    (ψ : T l (Option (X × ℕ)) →ₐ[ZMod l] S) : Prop :=
  ψ (oneAddExtraGenerator l X) = β ∧ (∀ x : X, ψ (oneAddGenerator l x) = ξ x) ∧ ∀ (x : X) (j : ℕ),
    ψ (FreeAlgebra.ι (ZMod l) (some (x, j + 1))) =
      α * ψ (FreeAlgebra.ι (ZMod l) (some (x, j))) * (α⁻¹ : Sˣ) -
        ψ (FreeAlgebra.ι (ZMod l) (some (x, j)))

def FilteredAlgebraMapExists : Prop :=
  ∀ (X S : Type) [Ring S] [Algebra (ZMod l) S] (I : ℕ → Submodule (ZMod l) S) (N : ℕ)
    (α β : Sˣ) (ξ : X → Sˣ), Filt l I N → (α : S) - 1 ∈ I 1 → (β : S) - 1 ∈ I 1 →
    (∀ x : X, (ξ x : S) - 1 ∈ I 1) →
    ∃ ψ : T l (Option (X × ℕ)) →ₐ[ZMod l] S, PsiEq l α β ξ ψ ∧
      ∀ k : ℕ, ∀ t ∈ J l (wtY (X := X)) k, ψ t ∈ I k

def FilteredAlgebraMapsAgree : Prop :=
  ∀ (X S : Type) [Ring S] [Algebra (ZMod l) S] (I : ℕ → Submodule (ZMod l) S) (N : ℕ)
    (α β α' β' : Sˣ) (ξ ξ' : X → Sˣ) (ψ ψ' : T l (Option (X × ℕ)) →ₐ[ZMod l] S), Filt l I N →
    (α : S) - 1 ∈ I 1 → (β : S) - 1 ∈ I 1 → (∀ x : X, (ξ x : S) - 1 ∈ I 1) →
    (α' : S) - 1 ∈ I 1 → (β' : S) - β ∈ I 2 → (∀ x : X, (ξ' x : S) - ξ x ∈ I 2) →
    (α' : S) - α ∈ I 2 → PsiEq l α β ξ ψ → PsiEq l α' β' ξ' ψ' →
    ∀ k : ℕ, ∀ t ∈ J l (wtY (X := X)) k, ψ' t - ψ t ∈ I (k + 1)

def PGroupEmbedsUnipotentUnits : Prop :=
  ∀ (Q : Type) [Group Q] [Finite Q], IsPGroup l Q →
    ∃ (S : Type) (_ : Ring S) (_ : Algebra (ZMod l) S) (I : ℕ → Submodule (ZMod l) S) (N : ℕ)
      (q : Q →* Sˣ), Filt l I N ∧ Function.Injective q ∧ ∀ g : Q, (q g : S) - 1 ∈ I 1

def IsHNNPresentation {G X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (A B : G) (x : X → G)
    (c : FreeGroup X) : Prop :=
  c ∈ commutator (FreeGroup X) ∧ A * B * A⁻¹ = FreeGroup.lift x c * B ∧
    (Subgroup.closure ({A, B} ∪ Set.range x)).topologicalClosure = ⊤ ∧
    ∀ (P : Type) [Group P] [Finite P], IsPGroup l P → ∀ (α β : P) (ξ : X → P),
      α * β * α⁻¹ = FreeGroup.lift ξ c * β →
      ∃ t : G →* P, IsLocallyConstant t ∧ t A = α ∧ t B = β ∧ ∀ i : X, t (x i) = ξ i

def SurfaceGroupHnnPresentation : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G], ProP l G → Surf l (⊤ : Subgroup G) →
    ∃ (X : Type) (_ : Finite X) (A B : G) (x : X → G) (c : FreeGroup X), IsHNNPresentation l A B x c

def TruncatedExpansionsOfPresentation : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] (X : Type) [Finite X] (A B : G) (x : X → G) (c : FreeGroup X),
    ProP l G → IsHNNPresentation l A B x c → ∃ τ : ℕ → G → T l (Option (X × ℕ)), Tau l wtY τ

end
end AbsoluteGrothendieck.ProLSurfaceCentralSubgroup
