import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.RealTowers
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ApproximateLifting.BaseChangePersistence
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ApproximateLifting.FirstOrderLifts
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ApproximateLifting.FamilyLifting
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ApproximateLifting.LinkingRepresentations
noncomputable section
namespace ArtinAllFields.EF.EveryFieldAutomorphy
open ArtinSoluble ArtinSoluble.L Gal
open RankInduction₂ (WildPrime TamePrime far)
variable {p : ℕ} [Fact p.Prime] {D D' : Setting p} {T T' : Finset ℕ} {n j : ℕ} {y : Arc p n} {ι : Type} (G : Guards D T T')
include G

theorem exists_indep_and_apart (hN : ¬ p ∣ n + 1) (ι : Type) [Finite ι] (hj : 2 ≤ j) {E : PField p} [FiniteDimensional ℚ_[p] E] {r : 𝔾 p → Mat n (IntegerSubring₂ E)}
    (hr : IsLift fun g : D.K.G => r g) (unr : ∀ w ∉ pPlaces p, ∀ g ∈ w.I ⊓ D.K.G, r g = 1) :
    ∃ D', Further D T T' D' ∧ ∃ y : ι → Arc p n, (∀ i, IsFirstOrderSurjectiveSolution D' (pPlaces p) j (.span {PowerSeries.X ^ j}) (y i)) ∧ Indep D' y ∧
      ∀ D'', Further D' T T' D'' → ∀ i, Apart D'' r (y i) := by
  obtain ⟨D₁, a₁, y₁, h₁, i₁, p₁⟩ := GaloisApproximation.first_order (ι := ι) G hr unr
  suffices h : ∀ k : ℕ, ∃ D', Further D T T' D' ∧ ∃ y : ι → Arc p n,
      (∀ i, IsFirstOrderSurjectiveSolution D' (pPlaces p) (2 + k) (.span {PowerSeries.X ^ (2 + k)}) (y i)) ∧ Indep D' y ∧
      ∀ D'', Further D' T T' D'' → ∀ i, Apart D'' r (y i) by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
    exact h k
  intro k
  induction k with
  | zero => exact ⟨D₁, a₁, y₁, h₁, i₁, p₁⟩
  | succ k ih =>
    obtain ⟨D₂, a₂, y₂, h₂, i₂, p₂⟩ := ih
    obtain ⟨D₃, a₃, y₃, h₃, i₃, p₃⟩ := GaloisApproximation.family_step (a₂.guards G) hN (by omega) h₂ i₂ p₂
    exact ⟨D₃, a₂.trans a₃, y₃, h₃, i₃, p₃⟩

theorem Further.hubs (a : Further D T T' D') (hj : 2 ≤ j) {y : ι → Arc p n} (hy : ∀ i, IsFirstOrderSurjectiveSolution D (pPlaces p) j (.span {PowerSeries.X ^ j}) (y i))
    (hi : Indep D y) : (∀ i, IsFirstOrderSurjectiveSolution D' (pPlaces p) j (.span {PowerSeries.X ^ j}) (y i)) ∧ Indep D' y :=
  GaloisApproximation.isIrreducibleBaseSolution_and_indep_baseChange G a hj hy hi

theorem exists_links [Finite ι] {E : PField p} [FiniteDimensional ℚ_[p] E] {r : 𝔾 p → Mat n (IntegerSubring₂ E)} (hr : IsLift fun g : D.K.G => r g)
    (unr : ∀ w ∉ pPlaces p, ∀ g ∈ w.I ⊓ D.K.G, r g = 1) {y : ι → Arc p n}
    (hy : ∀ i, IsFirstOrderSurjectiveSolution D (pPlaces p) (j + 1) (.span {PowerSeries.X ^ (j + 1)}) (y i)) :
    ∃ D', Further D T T' D' ∧ ∀ i, ∃ x, IsLink D'.K.G j r (y i) x :=
  GaloisApproximation.links G hr unr hy

end ArtinAllFields.EF.EveryFieldAutomorphy
