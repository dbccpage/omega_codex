import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenModuleBundle.LeafBundle.Hypotheses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.SectionSpace
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.PowerSeriesDecomposition

namespace AbsoluteGrothendieck.SenModuleBundle.SenLeafBundle₂

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt MvPowerSeries Filter Topology

noncomputable section

section Blocks

variable {A : Type*} [Ring A] {R : ℕ}

theorem one_matrix_entry_mem_subring (Sb : Subring A) (a b : Fin R) : (1 : Matrix (Fin R) (Fin R) A) a b ∈ Sb := by
  rw [Matrix.one_apply]
  split_ifs
  · exact Sb.one_mem
  · exact Sb.zero_mem

theorem reindex_fromBlocks_entry_mem_subring (Sb : Subring A) (P Q U V : Matrix (Fin R) (Fin R) A)
    (hP : ∀ a b, P a b ∈ Sb) (hQ : ∀ a b, Q a b ∈ Sb) (hU : ∀ a b, U a b ∈ Sb)
    (hV : ∀ a b, V a b ∈ Sb) (i j : Fin (R + R)) :
    Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks P Q U V) i j ∈ Sb := by
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  generalize finSumFinEquiv.symm i = x
  generalize finSumFinEquiv.symm j = y
  rcases x with a | a <;> rcases y with b | b
  · exact hP a b
  · exact hQ a b
  · exact hU a b
  · exact hV a b

end Blocks

section Act

variable {A : Type*} [CommRing A] {n : ℕ}

def addMonoidHomOfAdditive (act : A → A) (hadd : ∀ f g, act (f + g) = act f + act g) : A →+ A where
  toFun := act
  map_zero' := by
    have h := hadd 0 0
    rw [add_zero] at h
    linear_combination -h
  map_add' := hadd

theorem map_mulVec_of_map_add_of_map_mul (act : A → A) (hadd : ∀ f g, act (f + g) = act f + act g)
    (hmul : ∀ f g, act (f * g) = act f * act g) (M : Matrix (Fin n) (Fin n) A) (v : Fin n → A) :
    (fun i => act (M.mulVec v i)) = (M.map act).mulVec (fun i => act (v i)) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
  have := map_sum (addMonoidHomOfAdditive act hadd) (fun j => M i j * v j) Finset.univ
  simp only [addMonoidHomOfAdditive, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at this
  rw [this]
  exact Finset.sum_congr rfl fun j _ => hmul _ _

end Act

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem chiInv_tendsto (S : W4Base p Cp G) :
    Tendsto (chiInvScalar S) (𝓝 1) (𝓝 1) := by
  have hc : Continuous (fun σ : G => S.ι ((S.chi σ⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) :=
    S.ι_cont.comp (S.chi_cont.comp continuous_inv)
  have heq : chiInvScalar S = fun σ : G => S.ι ((S.chi σ⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) := by
    funext σ
    simp [chiInvScalar, map_inv]
  rw [heq]
  simpa using hc.tendsto 1

theorem chiInv_one (S : W4Base p Cp G) : chiInvScalar S 1 = 1 := by
  simp [chiInvScalar]

end

end AbsoluteGrothendieck.SenModuleBundle.SenLeafBundle₂
