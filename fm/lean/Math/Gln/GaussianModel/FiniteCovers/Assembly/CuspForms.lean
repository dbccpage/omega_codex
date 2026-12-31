import Gln.GaussianModel.FiniteCovers.Assembly.GoodPrimes
import Gln.GaussianModel.FiniteCovers.CuspForms.Main
import Gln.GaussianModel.LanglandsGroup.Models.GL2
import Gln.GaussianModel.LanglandsGroup.AutomorphicForms.GL2
import Gln.GaussianModel.LanglandsGroup.AutomorphicForms.GL1

namespace FiniteCoverTheory.Join
open GaussianFoundations GaussianFoundations.Integers LanglandsGroupTheory FiniteCoverTheory.Statement

variable {L : Lin} [World L] [Integers.Large L] {F : Type} [Field F] [NumberField F]

theorem represents_character (h : Equipped L) (Θ : Integers.Theta L) (χ : Ideles.Class F →ₜ* Circle) :
    Represents Θ fun v : Ideles.Place F => {(χ (Ideles.primeClass v) : ℂ)} :=
  have ⟨O, copy⟩ := h.exists_origin Integers.Large.swaps
  (copy.inherits.reaches (reaches_self (P := fun _ _ Θ => Represents Θ _)
    ((hasClassFields_ground O.codes (Classical.arbitrary _)).represents_ideles χ))).represents h.hard Θ

theorem represents_form (h : Equipped L) (Θ : Integers.Theta L) (f : RankTwoForms.Statement.Eigenform F) : Represents Θ (satake f) := by
  refine Reaches.represents ((h.reaches_traces f).mono ?_) h.hard Θ
  rintro _ _ _ _ ⟨_, _, _, _, rfl, t⟩
  exact represents_cuspForm t

variable [FiniteCoverConverse.HasInfinite]

theorem of_covers {f : RankTwoForms.Statement.Eigenform F} {a : ℕ} (h : Statement.IsAlgebraic f a) {P : Prop}
    (k : Always fun _ N ι => ∀ (Λ : Labels N F) (ρ : Unitary Λ.group 2), HasWeight ι ρ a → HasEigenvalues Λ ρ (satake f) → P) : P := by
  obtain ⟨L, _, _, ⟨Θ⟩, equipped⟩ := setting.world
  obtain ⟨Z, N, abs⟩ := setting.closure Θ
  obtain ⟨ι, i⟩ := setting.infinite N equipped
  obtain ⟨⟨Λ⟩, carries⟩ := (represents_form equipped Θ f).absolute abs
  obtain ⟨d, ρ, e⟩ := carries Λ
  obtain rfl : d = 2 := by
    obtain ⟨v, ⟨u, frob⟩, e⟩ := (Λ.eventually_exists.and e).exists
    simpa [satake, IsAlgClosed.card_roots_eq_natDegree] using congrArg Multiset.card (e u frob)
  exact k equipped abs i Λ ρ (Forms.algebraic_at_infinity Λ i (fun χ => ((represents_character equipped Θ χ).absolute abs).2 Λ) h ρ e) e

theorem finiteGroups (k : Covers.NoLegs) : FiniteGroups := fun _ _ _ _ h => of_covers h fun _ _ _ _ _ _ _ h abs i Λ ρ w e =>
  fromFiniteGroup e (k h abs i _ _ ρ Λ.isOpen ((hasWeight_zero Λ.isOpen).1 w))

theorem weilNumbers (k : Covers.Weil) : WeilNumbers := fun F _ _ _ a h => of_covers h fun _ _ _ _ _ _ _ h abs i Λ ρ => k h abs i F Λ 2 a ρ _

theorem artinRepresentations (k : Covers.NoLegs) (artin : Covers.Artin) : ArtinRepresentations := fun F _ _ _ h =>
  of_covers h fun _ _ _ _ _ _ _ h abs i Λ ρ w e => artin h abs i F Λ 2 ρ _ e (k h abs i _ _ ρ Λ.isOpen ((hasWeight_zero Λ.isOpen).1 w))

theorem galoisRepresentations (k : Covers.Compatible) : GaloisRepresentations := fun F _ _ _ a h =>
  of_covers h fun _ _ _ _ _ _ _ h abs i Λ ρ => k h abs i F Λ 2 a ρ _

end FiniteCoverTheory.Join
