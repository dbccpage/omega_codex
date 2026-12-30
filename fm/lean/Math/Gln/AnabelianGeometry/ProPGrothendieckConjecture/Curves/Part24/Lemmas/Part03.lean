import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part24.Lemmas.Part02

noncomputable section
namespace ProPGrothendieck.CurveTowers.X.E
open ProPGrothendieck.SurfaceActionWeightCriterion
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] (I : Subgroup Q) (τ : Q →* Multiplicative ℤ_[p])
def LevelSubgroupAt (k : ℕ) : Subgroup Q := (Ideal.span {(p : ℤ_[p]) ^ k}).toAddSubgroup.toSubgroup.comap τ
def SurjectsOntoAllLevelsOver (S : Subgroup Q) : Prop := ∀ b u, ∃ d ∈ I, u * d⁻¹ ∈ S ⊓ LevelSubgroupAt τ b
def NormsSupportedOn : Prop := Continuous τ ∧ ∃ t ∈ I, (τ t).toAdd = 1 ∧ ∀ k, ∃ (l : LevelSubgroupAt τ k →* Multiplicative ℤ_[p]) (y : _) (z : Fin (p ^ k) → LevelSubgroupAt τ k), Continuous l ∧ y ∈ I ⊓ τ.ker ∧ (∀ i, (z i).1 = t ^ i.1 * y * (t ^ i.1)⁻¹) ∧ ¬ (p : ℤ_[p]) ∣ (∏ i, l (z i)).toAdd
end
def FreeClassesOnHighLevels : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (I : Subgroup Y.Q) (τ : _ →* Multiplicative ℤ_[p]) (U : OpenNormalSubgroup Y.Q), NormsSupportedOn I τ → ∀ᶠ k in Filter.atTop, ∀ O : OpenNormalSubgroup Y.Q, O.toSubgroup = U.toSubgroup ⊓ LevelSubgroupAt τ k →
  ∃ l : _ →* Multiplicative ℤ_[p], Continuous l ∧ ConjugatesIndependentOn (I ⊓ τ.ker) (LevelSubgroupAt τ k) O.toSubgroup l
def EnoughLayersLemma : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (I : Subgroup Y.Q) (τ : _ →* Multiplicative ℤ_[p]), NormsSupportedOn I τ → HasEnoughLayers p (SurjectsOntoAllLevelsOver I τ)
def OfF : Prop := (R1 → FreeClassesOnHighLevels) ∧ (FreeClassesOnHighLevels → R2 → EnoughLayersLemma)
end ProPGrothendieck.CurveTowers.X.E
