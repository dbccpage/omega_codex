import Gln.ArtinConjecture.AllFields.EveryField.Operators.TestVectors.InducedModule.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Operators.BoundedChains.Defs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Operators
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.An.Core
open CategoryTheory MonoidalCategory Sh Ch _root_.ArtinAllFields.Cx
open _root_.ArtinAllFields.EF.Op.TestVectors₂ (At IndOp)
open _root_.ArtinAllFields.EF.Op.BoundedChains (Bdd)
variable {p N : ℕ} [Fact p.Prime] {K G : Type} [Field K] [NumberField K] [Group G] [TopologicalSpace G] (X : Side p K) {𝔲 : Set (Pl K)} {L : At N G 𝔲} {J : Subgroup G}

section
variable {R B : Type} [CommRing R] [Ring B] [Algebra R B] (S : Set (Pl K)) (M : ℕ) (V : Rep.{0} R (GA K N)) {σ : G → B}

abbrev SystemChains : Type := (sysOf X S (idRel N R S) V ∅).Ch

abbrev cm {V V' : Rep.{0} R (GA K N)} (φ : V ⟶ V') : SystemChains X S V →ₗ[R] SystemChains X S V' := Sys.map _ _ id (φ.hom ∘ ·)

abbrev coefOf : X.Coef N R S := ⟨V, indSub (idRel N R S) V, ∅, by simp [Side.IsSupp]⟩

def HasRet : Prop := ∃ H : ∀ W, ℕ → Module.End R (SystemChains X S (V ⊗ W)), ∀ W, IsMod (wild p K)ᶜ W → EF.Op.BoundedChains.IsRet X M _ (H W) ∧
  ∀ W', IsMod (wild p K)ᶜ W' → ∀ (φ : W ⟶ W') m x, H W' m (cm X S (V ◁ φ) x) = cm X S (V ◁ φ) (H W m x)

variable {X S} (Z Z' : IndOp R X S L J σ ∅) (H : G → B)

def ofOp (T : Oper N R X S) : IndOp R X S L J σ ∅ := fun I => T.ch (coefOf X S I.V)

def Adm : Prop := Z.Nat ∧ ∀ I, Deg 0 (Z I) ∧ ∀ x ∈ Bdd X M _, d (Z I x) = Z I (d x)

def IsNullHomotopicOnBounded : Prop := ∃ h : IndOp R X S L J σ ∅, h.Nat ∧ ∀ I, Deg 1 (h I) ∧ ∀ x ∈ Bdd X M _, Z I x = d (h I x) + h I (d x)

def IsHeckeEndomorphism (I : EF.Op.TestVectors₂.Ind R L J σ) (T : I.V ⟶ I.V) : Prop := ∀ w, T.hom (I.β 1 w) = ∑ᶠ q : G ⧸ J, I.V.ρ (L.inc q.out) (I.β (H q.out) w)

def Hec : Prop := ∃ h : IndOp R X S L J σ ∅, h.Nat ∧ ∀ I, Deg 1 (h I) ∧ ∀ T, IsHeckeEndomorphism H I T → ∀ x ∈ Bdd X M _, cm X S T (Z I x) - Z' I x = d (h I x) + h I (d x)
end

variable {X} {A : Type} [CommRing A] {R : ℕ → Type} [∀ j, CommRing (R j)] {B : StageIndex₂ → Type} [∀ i, Ring (B i)] [∀ i : StageIndex₂, Algebra (R i.1) (B i)] {S : ℕ → Set (Pl K)}
  {σ : ∀ i, G → B i}

structure IsVal (M : ℕ) (x : StageRingProduct R →+* A) (θ : (∀ i : StageIndex₂, Oper N (R i.1) X (S i.2)) → A) (eig : (∀ i, G → B i) → ℕ → A → Prop)
    (Val : (∀ i : StageIndex₂, IndOp (R i.1) X (S i.2) L J (σ i) ∅) → A → Prop) : Prop where
  unique : ∀ {Z a b}, Val Z a → Val Z b → a = b
  ex : ∀ {Z : ∀ i : StageIndex₂, IndOp (R i.1) X (S i.2) L J (σ i) ∅}, (∀ᶠ i in StageUltrafilter₃, Adm M (Z i)) → ∃ a, Val Z a
  lin : ∀ {Z Z' a b} (c : StageRingProduct R), Val Z a → Val Z' b → Val (fun i I => c i • Z i I + Z' i I) (x c * a + b)
  null : ∀ {Z : ∀ i : StageIndex₂, IndOp (R i.1) X (S i.2) L J (σ i) ∅}, (∀ᶠ i in StageUltrafilter₃, IsNullHomotopicOnBounded M (Z i)) → Val Z 0
  op : ∀ T : ∀ i : StageIndex₂, Oper N (R i.1) X (S i.2), Val (fun i => ofOp (T i)) (θ T)
  hecke : ∀ {H n b a} {Z Z' : ∀ i : StageIndex₂, IndOp (R i.1) X (S i.2) L J (σ i) ∅}, eig H n b → Val Z a → (∀ᶠ i in StageUltrafilter₃, Adm M (Z i) ∧ Hec M (Z i) (Z' i) (H i)) →
    ∃ a', Val Z' a' ∧ n * a' = b * a

end ArtinAllFields.EF.An.Core
