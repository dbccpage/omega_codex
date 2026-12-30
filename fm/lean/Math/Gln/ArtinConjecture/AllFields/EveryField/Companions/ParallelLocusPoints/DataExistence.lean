import Gln.ArtinConjecture.AllFields.EveryField.Companions.ParallelLocusDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Edge
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Block.Existence
import Gln.ArtinConjecture.AllFields.EveryField.Companions.ParallelLocusPoints.GaloisRepresentation
noncomputable section
namespace ArtinAllFields.EF.Companions₂.ParallelLocusPoints
open MC
open scoped An
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {W : Type} [CommRing W] [IsScal p W]

theorem all_choices {α : Type*} {β : α → Type*} [∀ a, Nonempty (β a)] {l : Filter α} {P : ∀ a, β a → Prop} (h : ∀ f : ∀ a, β a, ∀ᶠ a in l, P a (f a)) :
    ∀ᶠ a in l, ∀ b, P a b := by
  have ex (a) : ∃ b, P a b → ∀ b, P a b := (em (∀ b, P a b)).elim (fun k => ⟨Classical.arbitrary _, fun _ => k⟩) fun k => (not_forall.1 k).imp fun _ => Not.elim
  choose f k using ex
  exact (h f).mono k

variable (W) in
theorem exists_tie_numerics_eq [Ints p W] [Big D W] (𝔫 : Sh.Num D.K) : ∃ 𝔱 : RankInduction₂.ComplexChoices W D, 𝔱.𝔫 = 𝔫 := by
  obtain ⟨V⟩ : Nonempty (An.Block D 𝔫) := by apply An.Block.nonempty
  have ex (u) : ∃ j : An.NormalClosureIntegers (V.𝒦 u) →+* W, ∀ a, Ints.e (j a) = ((a.1 : PadicAlgCl p) : ℂ_[p]) := by
    obtain ⟨v, -, e, -⟩ := V.eqCompletion u
    rw [e]; exact ⟨(Big.j v).comp (((algebraMap (PadicAlgCl p) ℂ_[p]).comp (An.NormalClosureIntegers v.K).subtype).codRestrict _ (integer_coe_mem_coefficients v)), fun _ => Big.e_j v _⟩
  choose j h using ex
  exact ⟨⟨𝔫, V, j, fun _ _ _ _ e => Ints.inj (p := p) (by rw [h, h, e]), fun _ _ => Classical.arbitrary _⟩, rfl⟩

end ArtinAllFields.EF.Companions₂.ParallelLocusPoints
