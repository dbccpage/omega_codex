import Gln.ArtinConjecture.AllFields.Chains.FundamentalChainDefs
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele.StrongApproximation
noncomputable section
open scoped Classical Pointwise
open Matrix NumberField
namespace ArtinAllFields.Cx
open Ch
export ArtinSoluble.Z.K (Af Pl idem)
export ArtinSoluble.Z.K.Ad (ev)
variable (p : ℕ) (K : Type) [Field K] [NumberField K] (N N₁ N₂ : ℕ)

def wild : Set (Pl K) := {v | (p : 𝓞 K) ∈ v.asIdeal}

structure Side where
  P : Set (Pl K)
  odd : p ≠ 2
  mu : ∃ ζ : K, IsPrimitiveRoot ζ p
  quad : ∃ (θ : 𝓞 K) (n : ℕ), θ ^ 2 = -n ∧ p ∣ n + 1 ∧ P = {v ∈ wild p K | θ - 1 ∈ v.asIdeal}

abbrev deg : ℕ := Fintype.card (InfinitePlace K)

abbrev GA : Type := GL (Fin N) (Af K)

abbrev Mat : Type := Matrix (Fin N₂) (Fin N₁) (Af K)

variable {K N N₁ N₂} {B : Type} [Ring B] [Algebra (Af K) B] (T : Set (Pl K))

structure IsLev (S : Set (Pl K)) : Prop where
  finite : S.Finite
  wild : wild p K ⊆ S

theorem idem_mul (T' : Set (Pl K)) : idem T * idem T' = idem (T ∩ T') :=
  ArtinSoluble.Z.K.Ad.ev_ext fun w => by by_cases h : w ∈ T <;> by_cases h' : w ∈ T' <;> simp [ArtinSoluble.Z.K.Ad.ev_idem, h, h']

@[simp] theorem idem_empty : idem (∅ : Set (Pl K)) = 0 := ArtinSoluble.Z.K.Ad.ev_ext fun w => by simp [ArtinSoluble.Z.K.Ad.ev_idem]

theorem idem_add_compl : idem T + idem Tᶜ = 1 := ArtinSoluble.Z.K.Ad.ev_ext fun w => by by_cases h : w ∈ T <;> simp [ArtinSoluble.Z.K.Ad.ev_idem, h]

def mix : Bˣ × Bˣ →* Bˣ := (Units.map
  { toFun := fun x : B × B => idem T • x.1 + idem Tᶜ • x.2
    map_one' := by simp [← add_smul, idem_add_compl]
    map_mul' := by simp [add_mul, mul_add, smul_smul, idem_mul] }).comp MulEquiv.prodUnits.symm.toMonoidHom

theorem val_mix (x : Bˣ × Bˣ) : (mix T x).val = idem T • x.1.val + idem Tᶜ • x.2.val := rfl

def part : Bˣ →* Bˣ := (mix T).comp (.inl _ _)

def contra : GA K N →* GA K N := MonoidHom.toHomUnits ⟨⟨fun a => a⁻¹.valᵀ, by simp⟩, by simp [-coe_units_inv]⟩

def rat : GeneralLinearOver K N →* GA K N := GeneralLinearGroup.map (algebraMap K (Af K))
def princ : Kˣ →* (Af K)ˣ := Units.map (algebraMap K (Af K))

def diag : (Fin N → (Af K)ˣ) →* GA K N := (Units.map (diagonalRingHom _ _).toMonoidHom).comp MulEquiv.piUnits.symm.toMonoidHom

def unif (v : Pl K) : (Af K)ˣ := part {v} (princ (Classical.epsilon fun x : Kˣ => v.valuation K x = WithZero.exp (-1)))

def IsSUnit (S : Set (Pl K)) (x : (Af K)ˣ) : Prop := ∀ v ∉ S, ArtinSoluble.Z.K.Ad.val v x.val = 1

variable (K N) in
def cong : Subgroup (GA K N) :=
  (GeneralLinearGroup.map (Ideal.Quotient.mk (.span {(p : ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K)}))).ker.map (GeneralLinearGroup.map (ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K).subtype)

structure IsLevelSubgroup (U : Subgroup (GA K N)) : Prop where
  isOpen : IsOpen (U : Set (GA K N))
  le : U ≤ cong p K N
  part : ∀ T : Set (Pl K), ∀ u ∈ U, part T u ∈ U

def integ {Y R W : Type} [CommRing R] [AddCommGroup W] [Module R W] (μ : Set Y → R) (f : Y → W) : W := ∑ᶠ w, μ (f ⁻¹' {w}) • w

variable [Fact p.Prime] (R : Type) [CommRing R] [Algebra ℤ_[p] R]

structure IsEps (ε : (Af K)ˣ →* ℤ_[p]ˣ) : Prop where
  cont : Continuous ε
  princ : ∀ x, ε (princ x) = 1
  tame : ∀ x, part (wild p K) x = 1 →
    ((ε x : ℤ_[p]) : ℚ_[p]) = ∏ᶠ v : Pl K, (Ideal.absNorm v.asIdeal : ℚ_[p]) ^ WithZero.log (ArtinSoluble.Z.K.Ad.val v x.val)

def eps : (Af K)ˣ →* Rˣ := (Units.map (algebraMap ℤ_[p] R).toMonoidHom).comp ((Classical.epsilon (IsEps p)).comp (part T))

namespace Side
variable {p} (X : Side p K)

def nat : GA K N →* GA K N := (mix X.P).comp (contra.prod (.id _))

def emb : GeneralLinearOver K N →* GA K N := X.nat.comp rat

def cls : GA K N →* (Af K)ˣ := GeneralLinearGroup.det.comp X.nat

def loc (F : CoordSubspace K N) (v : Pl K) : Submodule (v.adicCompletion K) (Fin N → v.adicCompletion K) :=
  .span _ ((algebraMap K _ ∘ ·) '' if v ∈ X.P then {ξ | ∀ x ∈ F, ξ ⬝ᵥ x = 0} else F)

def latAct : GeneralLinearOver K N →* Equiv.Perm (Set (GA K N)) := (MulAction.toPermHom (GA K N) _).comp X.emb

def good : Set (Set (GA K N)) := {a | IsNeat (stab X.latAct [a])}

def fund (N m : ℕ) : List (Set (GA K N)) → List (FibreVertex₂ K N) → ℤ := Classical.epsilon ((fib K N m).IsFund (dimX K N) X.latAct X.good)

end ArtinAllFields.Cx.Side
