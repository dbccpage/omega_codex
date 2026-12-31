import Gln.ArtinConjecture.AllFields.Monodromy.Basic
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.TransferDefs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.Field
noncomputable section
open scoped Classical
namespace ArtinAllFields
open ArtinSoluble NumberField
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p}

variable (p) in
def Cx.Root : Type := {θ : Qb // ∃ n : ℕ, θ ^ 2 = -n ∧ p ∣ n + 1}

instance : Nonempty (Cx.Root p) :=
  let ⟨θ, h⟩ := IsAlgClosed.exists_pow_nat_eq (-(p - 1 : ℕ) : Qb) two_pos
  ⟨θ, _, h, by rw [Nat.sub_add_cancel (Fact.out : p.Prime).one_le]⟩

variable (E) in
def Cx.root : Cx.Root p := Classical.epsilon fun θ => (∀ g, g ∈ E.E ↔ toAbsoluteGalois p g θ.1 = θ.1) ∧
  ∀ v : QPlace, Place.ofQ p v ∈ E.P → ∃ z ∈ v.ideal, z.1 = θ.1 - 1

namespace Fld
variable (F : Fld E) (m : ℕ)

def gens : ℕ → Finset Qb := Classical.epsilon fun T => ∀ s, ofSeq p s ∈ F.K ↔ ∀ᶠ m in NatHyperfilter, ∀ x ∈ T m, s m x = x

def field : IntermediateField ℚ Qb :=
  .adjoin ℚ (insert (Cx.root E).1 (insert (HasEnoughRootsOfUnity.exists_primitiveRoot Qb p).choose (F.gens m)))

instance : NumberField (F.field m) :=
  { to_finiteDimensional := IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x }

def StageField : Type := F.field m

instance : Field (F.StageField m) := inferInstanceAs (Field (F.field m))
instance : NumberField (F.StageField m) := inferInstanceAs (NumberField (F.field m))

def toAlgebraicClosure : F.StageField m →+* Qb := (F.field m).val.toRingHom

theorem exists_root : ∃ θ : 𝓞 (F.StageField m), F.toAlgebraicClosure m θ = (Cx.root E).1 ∧ ∃ n : ℕ, θ ^ 2 = -n ∧ p ∣ n + 1 := by
  obtain ⟨n, h, k⟩ := (Cx.root E).2
  obtain ⟨θ, e⟩ : ∃ θ, F.toAlgebraicClosure m θ = (Cx.root E).1 := ⟨⟨_, IntermediateField.subset_adjoin _ _ (.inl rfl)⟩, rfl⟩
  have q : θ ^ 2 = -n := (F.toAlgebraicClosure m).injective (by simp [e, h])
  obtain ⟨t, rfl⟩ : ∃ t : 𝓞 (F.StageField m), t = θ :=
    ⟨⟨θ, IsIntegral.of_pow two_pos (by simpa [q] using isIntegral_algebraMap (A := F.StageField m) (x := (-n : ℤ)))⟩, rfl⟩
  exact ⟨t, e, n, RingOfIntegers.ext (by simpa using q), k⟩

def side : Cx.Side p (F.StageField m) where
  P := {v ∈ Cx.wild p _ | (F.exists_root m).choose - 1 ∈ v.asIdeal}
  odd := F.odd
  mu := ⟨⟨_, IntermediateField.subset_adjoin _ _ (.inr (.inl rfl))⟩,
    IsPrimitiveRoot.of_map_of_injective (f := F.toAlgebraicClosure m) (HasEnoughRootsOfUnity.exists_primitiveRoot Qb p).choose_spec (F.toAlgebraicClosure m).injective⟩
  quad := let ⟨n, a, b⟩ := (F.exists_root m).choose_spec.2; ⟨_, n, a, b, rfl⟩

abbrev IdeleSequence : Type := ∀ m, (Cx.Af (F.StageField m))ˣ

def under (u : QPlace) : Cx.Pl (F.StageField m) := C.Zeta.pl (F.field m) u

def symbol (u : QPlace) (x : (Cx.Af (F.StageField m))ˣ) : GQ :=
  (Function.invFun (WeilDeligneTheory.weilReciprocityMap (C.Zeta.ArtinReciprocity.pt (F.field m) u)) (Units.map (Cx.ev (F.under m u)).toMonoidHom x)).1

variable {F}

def Prime.seq (v : F.Prime) : ℕ → QPlace :=
  haveI : Nonempty (ℕ → QPlace) := ⟨(Quot.out v.place).2⟩
  Classical.epsilon fun u => F.prime (.ofSeq p u) = v

def Prime.st (v : F.Prime) (m : ℕ) : Cx.Pl (F.StageField m) := F.under m (v.seq m)

namespace Lev
variable (S : F.Lev) {A : Type} [CommGroup A]

def st (m : ℕ) : Set (Cx.Pl (F.StageField m)) := (·.st m) '' (S.primes : Set F.Prime) ∪ Cx.wild p _

def localArtinSymbol : F.IdeleSequence →* S.H := Classical.epsilon fun r => ∀ x,
  r x = ∏ v ∈ S.primes, S.loc (.ofSeq p v.seq) (ofSeq p fun m => F.symbol m (v.seq m) (x m))

structure IsRecCl (r : F.IdeleSequence →* S.LevelClassGroup) : Prop where
  princ : ∀ u : ∀ m, (F.StageField m)ˣ, r (fun m => Cx.princ (u m)) = 1
  unram : ∀ x : F.IdeleSequence, (∀ᶠ m in NatHyperfilter, Cx.IsSUnit (S.st m) (x m)) → r x = S.art (S.localArtinSymbol x)
  frob : ∀ w ∉ S, ∀ φ : F.G, w.IsFrob F.G φ → r (fun m => Cx.unif ((F.prime w).st m)) = S.toCl φ

def recCl : F.IdeleSequence →* S.LevelClassGroup := Classical.epsilon S.IsRecCl

structure IsChrH (f : S.H →* A) (χ : ∀ m, (Cx.Af (F.StageField m))ˣ →* A) : Prop where
  smooth : ∀ m, IsLocallyConstant (χ m)
  part : ∀ m x, χ m (Cx.part (S.st m) x) = χ m x
  lim : ∀ x : F.IdeleSequence, ∀ᶠ m in NatHyperfilter, χ m (x m) = f (S.localArtinSymbol x)

structure IsChrCl {Y : Type} (f : S.LevelClassGroup → Y) (χ : ∀ m, (Cx.Af (F.StageField m))ˣ → Y) : Prop where
  cls : ∀ m, Cx.IsClassFn (S.st m) (χ m)
  lim : ∀ x : F.IdeleSequence, ∀ᶠ m in NatHyperfilter, χ m (x m) = f (S.recCl x)

def stageCharacter (f : S.H →* A) : ∀ m, (Cx.Af (F.StageField m))ˣ →* A := Classical.epsilon (S.IsChrH f)

def chrCl (f : S.LevelClassGroup →* A) : ∀ m, (Cx.Af (F.StageField m))ˣ →* A := Classical.epsilon fun χ => S.IsChrCl f fun m => χ m

end ArtinAllFields.Fld.Lev
