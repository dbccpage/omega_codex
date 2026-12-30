import Gln.AnabelianGeometry.CoveringTowers.Defs

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower

namespace Lifts

variable {p : ℕ} [Fact p.Prime]

section Marking

variable {T : Type} [CommGroup T] [TopologicalSpace T]

structure Marking (K : Crowell p T) (W : Type) [Group W] [TopologicalSpace W]
    [IsTopologicalGroup W] where
  ab : W →ₜ* T
  ab_surjective : Function.Surjective ab
  ab_eq_one : ∀ x, ab x = 1 ↔ x ∈ derived (⊤ : Subgroup W) 1
  coord : W → K.module
  continuousOn : ContinuousOn coord {x | ab x = 1}
  coord_mul : ∀ x y, ab x = 1 → ab y = 1 → coord (x * y) = coord x + coord y
  coord_surjective : ∀ v, ∃ x, ab x = 1 ∧ coord x = v
  coord_conj : ∀ w x, ab x = 1 → coord (w * x * w⁻¹) = Iwasawa.of p (ab w) • coord x

variable {K : Crowell p T} {W W' : Type} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
  [Group W'] [TopologicalSpace W'] [IsTopologicalGroup W']

def Marking.Faithful (m : Marking K W) : Prop := ∀ x, m.ab x = 1 → m.coord x = 0 → x = 1

structure Marking.IsHom (m : Marking K W) (m' : Marking K W') (j : W →ₜ* W') : Prop where
  ab : ∀ x, m'.ab (j x) = m.ab x
  coord : ∃ c : ℤ_[p]ˣ, ∀ x, m.ab x = 1 → m'.coord (j x) = (c : ℤ_[p]) • m.coord x

end Marking

variable {g k : ℕ} {G : ProfiniteGrp.{0}} {X : Level p g k G}

def above {E Y : Type} [Group E] [TopologicalSpace E] [Group Y] [TopologicalSpace Y] {R : Subgroup E}
    [R.Normal] (π : Y →ₜ* E ⧸ R) (U : Subgroup E) : Subgroup Y :=
  (U.map (QuotientGroup.mk' R)).comap π.toMonoidHom

theorem mem_above {E Y : Type} [Group E] [TopologicalSpace E] [Group Y] [TopologicalSpace Y]
    {R : Subgroup E} [R.Normal] {π : Y →ₜ* E ⧸ R} {U : Subgroup E} {y : Y} :
    y ∈ above π U ↔ ∃ e ∈ U, (e : E ⧸ R) = π y := Iff.rfl

structure Stage (S : System X) (N : Cover X) [N.subgroup.Normal] (Y : ProfiniteGrp.{0}) where
  proj : Y →ₜ* X.group ⧸ derived N.subgroup 1
  proj_surjective : Function.Surjective proj
  proj_eq_one : ∀ y, proj y = 1 ↔ y ∈ derived (above proj N.subgroup) 1
  coord : Y → (S.complex N).module
  continuousOn : ContinuousOn coord {x | proj x = 1}
  coord_mul : ∀ x y, proj x = 1 → proj y = 1 → coord (x * y) = coord x + coord y
  coord_surjective : ∀ v, ∃ x, proj x = 1 ∧ coord x = v
  coord_conj : ∀ (y : Y) (e : N.normalizer), proj y = e.1 → ∃ c : ℤ_[p]ˣ, (e.1 ∈ N.subgroup → c = 1) ∧
    ∀ x, proj x = 1 → coord (y * x * y⁻¹) = (c : ℤ_[p]) • (S.action N).rep e (coord x)

def Stage.Faithful {S : System X} {N : Cover X} [N.subgroup.Normal] {Y : ProfiniteGrp.{0}}
    (s : Stage S N Y) : Prop :=
  ∀ x, s.proj x = 1 → s.coord x = 0 → x = 1

end Lifts

end MainClauses.AnabelianReciprocity.Tower
