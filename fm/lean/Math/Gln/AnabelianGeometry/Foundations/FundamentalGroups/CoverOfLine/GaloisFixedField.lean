import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CoverOfLine.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CoverOfLine.RationalFunctionField
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Main
import Gln.AnabelianGeometry.Foundations.Curves.ProjectiveLine.LinearPrimes

noncomputable section

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

open B HR

variable {k : Type} [Field k]

abbrev lineCoverField (l : ℕ) {n : ℕ} (b : Fin n → Option k) (z : MarkedLineTower l b) :
    IntermediateField (RatFunc k) (MarkedLineTower l b) :=
  IntermediateField.adjoin (RatFunc k) {z}

def towerConstantsHom (l : ℕ) {n : ℕ} (b : Fin n → Option k) : k →+* MarkedLineTower l b :=
  (algebraMap (RatFunc k) (MarkedLineTower l b)).comp (algebraMap k (RatFunc k))

theorem towerConstantsHom_apply (l : ℕ) {n : ℕ} (b : Fin n → Option k) (c : k) : towerConstantsHom l b c = cM l b c := rfl

theorem towerConstantsHom_range (l : ℕ) {n : ℕ} (b : Fin n → Option k) :
    Set.range (towerConstantsHom l b) = Set.range (cM l b) := rfl

theorem param_not_mem_range_constantsHom (l : ℕ) {n : ℕ} (b : Fin n → Option k) : tM l b ∉ Set.range (towerConstantsHom l b) := by
  rintro ⟨c, hc⟩
  have h1 : algebraMap (RatFunc k) (MarkedLineTower l b) (algebraMap k (RatFunc k) c) =
      algebraMap (RatFunc k) (MarkedLineTower l b) RatFunc.X := hc
  have h2 := (algebraMap (RatFunc k) (MarkedLineTower l b)).injective h1
  have hT : Transcendental k (RatFunc.X : RatFunc k) := RatFunc.transcendental_X
  exact hT (h2 ▸ isAlgebraic_algebraMap c)

theorem lineCoverField_sub (l : ℕ) {n : ℕ} (b : Fin n → Option k) (z : MarkedLineTower l b)
    (ht : tM l b ∈ Subfield.closure (Set.range (cM l b) ∪ {z})) :
    (lineCoverField l b z).toSubfield = Subfield.closure (Set.range (towerConstantsHom l b) ∪ {z}) := by
  rw [IntermediateField.adjoin_toSubfield, towerConstantsHom_range]
  apply le_antisymm
  · rw [Subfield.closure_le]
    rintro y (⟨f, rfl⟩ | hy)
    · let S' : Subfield (RatFunc k) :=
        (Subfield.closure (Set.range (cM l b) ∪ {z})).comap (algebraMap (RatFunc k) (MarkedLineTower l b))
      let I : IntermediateField k (RatFunc k) := S'.toIntermediateField (fun c =>
        Subfield.subset_closure (Or.inl ⟨c, rfl⟩))
      have hX : RatFunc.X ∈ I := ht
      have hI : I = ⊤ := by
        rw [eq_top_iff, ← RatFunc.adjoin_X]
        exact IntermediateField.adjoin_simple_le_iff.2 hX
      have hf : f ∈ I := hI ▸ IntermediateField.mem_top
      exact hf
    · exact Subfield.subset_closure (Or.inr hy)
  · rw [Subfield.closure_le]
    rintro y (⟨c, rfl⟩ | hy)
    · exact Subfield.subset_closure (Or.inl ⟨_, rfl⟩)
    · exact Subfield.subset_closure (Or.inr hy)

theorem lineCoverField_fin (l : ℕ) {n : ℕ} (b : Fin n → Option k) (z : MarkedLineTower l b) :
    FiniteDimensional (RatFunc k) (lineCoverField l b z) :=
  IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral z)

theorem lineCoverFixingSubgroup_fixed (l : ℕ) {n : ℕ} (b : Fin n → Option k) (z : MarkedLineTower l b) :
    IntermediateField.fixedField (lineCoverFixingSubgroup l b z) = lineCoverField l b z := by
  haveI := isGalois_proLTower k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS b)
  exact InfiniteGalois.fixedField_fixingSubgroup _

theorem lineCoverFixingSubgroup_open (l : ℕ) {n : ℕ} (b : Fin n → Option k) (z : MarkedLineTower l b) :
    IsOpen (lineCoverFixingSubgroup l b z : Set (MarkedLineGaloisGroup l b)) := by
  haveI := lineCoverField_fin l b z
  exact IntermediateField.fixingSubgroup_isOpen _

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
