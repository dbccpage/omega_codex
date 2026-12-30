import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.SplitCase
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.IntermediateStatements

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy)
def IsFunctionFieldOfGenus (k M : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field M] [Algebra k M] (n : ℕ) : Prop := ∃ (_ : Algebra (RatFunc k) M)
  (_ : FiniteDimensional (RatFunc k) M) (_ : IsScalarTower k (RatFunc k) M), FunctionFieldAdelesRiemannRoch.gen k M = n
def fx (k : Type) {KK Q : Type} [Field k] [Field KK] [Algebra k KK] [Group Q] (af : Q →* RingAut KK) (V : Subgroup Q) :
    IntermediateField k KK := IntermediateField.adjoin k {z | ∀ d ∈ V, af d z = z}
structure BranchedGaloisCover (k Q : Type) [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q] where
  KK : Type
  [iF : Field KK]
  [iA : Algebra k KK]
  af : Q →* RingAut KK
  lin : ProfiniteSurfaceGroupLocal.Lin k af
  inj : Function.Injective af
  curveCondition : ∃ n, IsFunctionFieldOfGenus k (fx k af ⊤) n
  ram : ∃ S : Finset (Place k KK), ∀ (O : Place k KK) (d : Q), d ≠ 1 → ProfiniteSurfaceGroupLocal.MapsPlaceTo af d O O → ∃ O0 ∈ S, ∃ f, ProfiniteSurfaceGroupLocal.MapsPlaceTo af f O0 O
attribute [instance] BranchedGaloisCover.iF BranchedGaloisCover.iA
variable (p : ℕ) [Fact p.Prime] {k k' Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field k'] [CharZero k'] [IsAlgClosed k']
  [Group Q] [TopologicalSpace Q] {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q))
def IsOddProPSurfaceGroup : Prop := p ≠ 2 ∧ ProP p Q ∧ SurfSys p ⊤ g a b
namespace BranchedGaloisCover
variable (T T' : BranchedGaloisCover k Q)
def IsFreeOnPlacesWithGenus (n : ℕ) : Prop := IsFunctionFieldOfGenus k (fx k T.af ⊤) n ∧ ∀ (O : Place k T.KK) (d : Q), ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af d O O → d = 1
def Mor (θ : T.KK →ₐ[k] T'.KK) : Prop := ∀ d z, θ (T.af d z) = T'.af d (θ z)
def Sol (n : ℕ) (K1 : IntermediateField k T.KK) : Prop :=
  ∃ (T1 : BranchedGaloisCover k Q) (θ : T1.KK →ₐ[k] T.KK), T1.IsFreeOnPlacesWithGenus n ∧ T1.Mor T θ ∧ θ.fieldRange = K1
def LiesOverWithActionFixing (σ : k → k) (τ : RingAut T.KK) (κ : MulAut Q) (B : Finset T.KK) : Prop :=
  (∀ c, τ (algebraMap k T.KK c) = algebraMap k T.KK (σ c)) ∧ (∀ d z, τ (T.af d z) = T.af (κ d) (τ z)) ∧ ∀ z ∈ B, τ z = z
def SmallAutomorphismsLiftToTowers (K : Type) [Field K] [Algebra K k] (R : ℤ_[p]ˣ → MulAut Q → Prop) : Prop := ∀ B B', ∃ c : Finset k, ∀ σ : k ≃ₐ[K] k,
  (∀ x ∈ c, σ x = x) → ∃ τ τ' κ, T.LiesOverWithActionFixing σ τ κ B ∧ T'.LiesOverWithActionFixing σ τ' κ B' ∧ R (cyclotomicCharacter k p σ.toRingEquiv) κ
def Mvd (ι : k →+* Qb p) : Prop := ∀ B, ∃ (σ : padicAbsGaloisGroup p) (σ0 : k → k) (τ : RingAut T.KK) (κ : MulAut Q), σ ∈ padicInertiaSubgroup p ∧
  (∀ c, ι (σ0 c) = σ (ι c)) ∧ T.LiesOverWithActionFixing σ0 τ κ B ∧ ¬ ActsOnSecondHomologyBy p a b κ 1
structure Ext (ι : k →+* k') (U : BranchedGaloisCover k' Q) (J : T.KK →+* U.KK) : Prop where
  cst : ∀ c, J (algebraMap k T.KK c) = algebraMap k' U.KK (ι c)
  eqv : ∀ d z, J (T.af d z) = U.af d (J z)
  gen : IntermediateField.adjoin k' (Set.range J) = ⊤
def Low (g : ℕ) : Prop := ∃ N : Subgroup Q, IsOpen (N : Set Q) ∧ ∀ V : Subgroup Q, IsOpen (V : Set Q) → V.Normal → V ≤ N →
  ∃ n ≤ V.index * (g - 1) + 1, IsFunctionFieldOfGenus k (fx k T.af V) n
def Fam (g : ℕ) (Y : OpenNormalSubgroup Q → IntermediateField k T.KK) : Prop := Antitone Y ∧ ∀ V,
  (∀ d, ∀ z ∈ Y V, T.af d z ∈ Y V) ∧ (∀ d, (∀ z ∈ Y V, T.af d z = z) ↔ d ∈ V) ∧ ∃ n ≤ V.toSubgroup.index * (g - 1) + 1, IsFunctionFieldOfGenus k (Y V) n
end BranchedGaloisCover
abbrev Tr : ℤ_[p]ˣ → MulAut Q → Prop := fun _ _ => True
end ProPGrothendieck
