import Gln.AnabelianGeometry.TeichmullerForms.Moduli.ProfiniteGalois
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Slice
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli
open Rigidity
open scoped Pointwise

variable {P : ProfiniteGrp.{0}}

def Deck (N : OpenNormalSubgroup P) : Type := P ⧸ N.toSubgroup

instance instGroupDeck (N : OpenNormalSubgroup P) : Group (Deck N) := inferInstanceAs (Group (P ⧸ N.toSubgroup))

instance instFintypeDeck (N : OpenNormalSubgroup P) : Fintype (Deck N) := Fintype.ofFinite (P ⧸ N.toSubgroup)

def Deck.mk (N : OpenNormalSubgroup P) : P →* Deck N := QuotientGroup.mk' _

def Deck.map {N N' : OpenNormalSubgroup P} (h : N' ≤ N) : Deck N' →* Deck N :=
  QuotientGroup.map _ _ (.id P) h

structure ProCurve (K : Type) [Field K] [IsAlgClosed K] [CharZero K] (g : ℕ) (P : ProfiniteGrp.{0}) where
  E : Type
  [coverField : Field E]
  [coverAlgebra : Algebra K E]
  [action : MulSemiringAction P E]
  [commutes : SMulCommClass P K E]
  isOpen : ∀ y : E, IsOpen (MulAction.stabilizer P y : Set P)
  free : ∀ (v : Rigidity.Place K E) (γ : P), γ • v.ring = v.ring → γ = 1
  [isFunctionField : IsFunctionField K (FixedPoints.intermediateField P : IntermediateField K E)]
  genus_eq : genus K (FixedPoints.intermediateField P : IntermediateField K E) = g

attribute [instance] ProCurve.coverField ProCurve.coverAlgebra ProCurve.action ProCurve.commutes
  ProCurve.isFunctionField

namespace ProCurve
variable {K K' : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field K'] [IsAlgClosed K'] [CharZero K']
  {g : ℕ} (X : ProCurve K g P) (N : OpenNormalSubgroup P)

abbrev base : IntermediateField K X.E := FixedPoints.intermediateField P

theorem exists_level : ∃ (C : GaloisCurve K g (Deck N)) (j : C.F →ₐ[K] X.E),
    (∀ (γ : P) f, j (Deck.mk N γ • f) = γ • j f) ∧ ∀ y, y ∈ j.range ↔ ∀ γ ∈ N, γ • y = y := by
  have : Nonempty (Rigidity.Place K X.E) := (Place.exists_over X.base.val (Classical.arbitrary _)).nonempty
  have := ProfiniteGalois.isGaloisGroup_fixedPoints X.free
  have ker : (Deck.mk N).ker = N.toSubgroup := QuotientGroup.ker_mk' _
  have := ProfiniteGalois.exists_galoisCurve X.base X.isOpen X.free X.genus_eq (π := Deck.mk N)
    QuotientGroup.mk_surjective (ker ▸ N.isClosed)
  rwa [ker] at this

def level : GaloisCurve K g (Deck N) := (X.exists_level N).choose

def inclusion : (X.level N).F →ₐ[K] X.E := (X.exists_level N).choose_spec.choose

theorem inclusion_smul (γ : P) (f : (X.level N).F) : X.inclusion N (Deck.mk N γ • f) = γ • X.inclusion N f :=
  (X.exists_level N).choose_spec.choose_spec.1 γ f

theorem mem_range_inclusion {y : X.E} : y ∈ (X.inclusion N).range ↔ ∀ γ ∈ N, γ • y = y :=
  (X.exists_level N).choose_spec.choose_spec.2 y

def Induces (Y : ProCurve K' g P) (α : P ≃ₜ* P) (σ : K ≃+* K') : Prop :=
  ∃ ε : X.E ≃+* Y.E, (∀ c, ε (algebraMap K _ c) = algebraMap K' _ (σ c)) ∧
    ∀ (γ : P) y, ε (γ • y) = α γ • ε y

end ProCurve

def GaloisCurve.MapsTo {K K' : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field K'] [IsAlgClosed K']
    [CharZero K'] {g : ℕ} {G : Type} [Group G] (C : GaloisCurve K g G) (σ : K →+* K')
    (C' : GaloisCurve K' g G) : Prop :=
  ∃ ε : C.F →+* C'.F, (∀ c, ε (algebraMap K _ c) = algebraMap K' _ (σ c)) ∧
    (∀ (γ : G) f, ε (γ • f) = γ • ε f) ∧ IntermediateField.adjoin K' (Set.range ε) = ⊤

structure GenericCurve (g : ℕ) (P : ProfiniteGrp.{0}) where
  K : Type
  [field : Field K]
  [isAlgClosed : IsAlgClosed K]
  [charZero : CharZero K]
  [algebra : Algebra Qbar K]
  curve : ProCurve K g P
  isGeneric : IsGeneric Qbar K curve.base g

attribute [instance] GenericCurve.field GenericCurve.isAlgClosed GenericCurve.charZero
  GenericCurve.algebra

namespace GenericCurve
variable {g : ℕ} (𝒳 : GenericCurve g P)

def moduliField (N : OpenNormalSubgroup P) : IntermediateField Qbar 𝒳.K :=
  .fixedField (Subgroup.closure
    {σ : 𝒳.K ≃ₐ[Qbar] 𝒳.K | (𝒳.curve.level N).MapsTo (σ : 𝒳.K →+* 𝒳.K) (𝒳.curve.level N)})

def F : Type := ↥(⨆ N, 𝒳.moduliField N)

instance instFieldF : Field 𝒳.F := inferInstanceAs (Field ↥(⨆ N, 𝒳.moduliField N))

instance instAlgebraQbarF : Algebra Qbar 𝒳.F := inferInstanceAs (Algebra Qbar ↥(⨆ N, 𝒳.moduliField N))

def val : 𝒳.F →ₐ[Qbar] 𝒳.K := (⨆ N, 𝒳.moduliField N).val

theorem fieldRange_val : 𝒳.val.fieldRange = ⨆ N, 𝒳.moduliField N := IntermediateField.fieldRange_val _

def levelField (N : OpenNormalSubgroup P) : IntermediateField Qbar 𝒳.F := (𝒳.moduliField N).comap 𝒳.val

structure LocalModel (N : OpenNormalSubgroup P) extends Slice Qbar g (Deck N) where
  embed : A →ₐ[Qbar] 𝒳.K
  injective : Function.Injective embed
  presentation : (𝒳.curve.level N).Presentation (toSlice.fibre embed)

variable {𝒳} in
def LocalModel.HasCentre {N : OpenNormalSubgroup P} (M : 𝒳.LocalModel N) (z : Transfer.Point 𝒳.K)
    (t : M.A →ₐ[Qbar] Qbar) : Prop :=
  ∀ a, M.embed a ∈ z.ring ∧ z (M.embed a) = t a

def LiesOver (w : Transfer.Point 𝒳.K) (z : Transfer.Point 𝒳.F) : Prop := ∀ f, f ∈ z.ring ↔ 𝒳.val f ∈ w.ring

def interior : Set (Transfer.Point 𝒳.F) :=
  {z | ∃ (N : OpenNormalSubgroup P) (M : 𝒳.LocalModel N) (w : Transfer.Point 𝒳.K) (t : M.A →ₐ[Qbar] Qbar),
    𝒳.LiesOver w z ∧ M.HasCentre w t ∧ t M.boundary ≠ 0}

structure IsCompactLevel (N : OpenNormalSubgroup P) (X : IntermediateField Qbar 𝒳.F) (t : Set 𝒳.F) :
    Prop where
  le : 𝒳.levelField N ≤ X
  fg : X.FG
  isLinearSystem : Transfer.IsLinearSystem X t
  one_mem : 1 ∈ t
  exists_etale : ∀ (M : 𝒳.LocalModel N) (w : Transfer.Point 𝒳.K), M.HasCentre w M.centre → ∃ s ∈ t,
    ∃ (R : Subalgebra Qbar 𝒳.K) (ψ : M.A →ₐ[Qbar] R) (φ : Transfer.chart X t s →ₐ[Qbar] R),
      (∀ r ∈ R, r ∈ w.ring) ∧ (∀ a, ψ a = M.embed a) ∧ (∀ f, φ f = 𝒳.val f) ∧
      ψ.toRingHom.Etale ∧ φ.toRingHom.Etale

end GenericCurve
end MainClauses.AnabelianReciprocity.Forms.Moduli
