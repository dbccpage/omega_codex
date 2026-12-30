import Gln.AnabelianGeometry.Foundations.Curves.PicardDivisibility.DivisibleClasses
import Gln.AnabelianGeometry.Foundations.Curves.PicardDivisibility.Lifting
import Gln.AnabelianGeometry.Foundations.Curves.PicardDivisibility.ConstantPoints

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

theorem sum_single_sub_single_mem_degreeZero {κ F : Type} [Field κ] [Field F] [Algebra κ F] (hdeg : ∀ V : B.HPlace κ F, V.deg = 1)
    (g : ℕ) (v : Fin g → B.HPlace κ F) (x : B.HPlace κ F) :
    (∑ i, Finsupp.single (v i) (1 : ℤ)) - Finsupp.single x (g : ℤ) ∈ B.DegreeZeroDivisors κ F := by
  have e : (∑ i, Finsupp.single (v i) (1 : ℤ)) - Finsupp.single x (g : ℤ) =
      ∑ i, (Finsupp.single (v i) (1 : ℤ) - Finsupp.single x (1 : ℤ)) := by
    rw [Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finsupp.smul_single, nsmul_eq_mul, mul_one]
  rw [e]
  refine sum_mem fun i _ => ?_
  show B.HDiv.deg _ = 0
  rw [sub_eq_add_neg, deg_add_of_forall_deg_eq_one hdeg, ← Finsupp.single_neg, deg_single_of_forall_deg_eq_one₂ hdeg, deg_single_of_forall_deg_eq_one₂ hdeg]
  norm_num

theorem picardDivisibility_constantClass (hLV : PicardDivisibilityPointCriterion) {k L κ F : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L]
    [Field κ] [IsAlgClosed κ] [Field F] [Algebra k κ] [Algebra κ F] [Algebra L F]
    (hL : B.IsFunField k L) (hF : B.IsFunField κ F) (htr : Algebra.trdeg k κ = 1)
    (hc : ∀ a, algebraMap L F (algebraMap k L a) = algebraMap κ F (algebraMap k κ a))
    (htop : Subfield.closure (Set.range (algebraMap L F) ∪ Set.range (algebraMap κ F)) = ⊤)
    (hex : ∃ f : L, algebraMap L F f ∉ Set.range (algebraMap κ F))
    (up : B.HPlace k L → B.HPlace κ F) (hup : ∀ y : B.HPlace k L, (up y).1.comap (algebraMap L F) = y.1)
    (hdiv : ∀ f : L, f ≠ 0 → dvF κ (algebraMap L F f) = Finsupp.mapDomain up (dvF k f))
    (hdich : ∀ P : B.HPlace κ F, (∃ y, P = up y) ∨ ∀ f : L, algebraMap L F f ∈ P.1)
    (n g : ℕ) (hn : (n : k) ≠ 0) (x0 : B.HPlace k L) (v u : Fin g → B.HPlace κ F)
    (hv : Function.Injective v) (hh0 : Module.finrank κ (B.LSp (∑ i, Finsupp.single (v i) (1 : ℤ))) = 1)
    (hrel : n • ((∑ i, Finsupp.single (v i) (1 : ℤ)) - Finsupp.single (up x0) (g : ℤ)) -
      ((∑ i, Finsupp.single (u i) (1 : ℤ)) - Finsupp.single (up x0) (g : ℤ)) ∈ B.Prin κ F)
    (j j0 : Fin g) (hvj : ∀ y, v j ≠ up y) (hu : ∀ i, i ≠ j0 → ∃ y, u i = up y) : degZeroDivisible n k L := by
  obtain ⟨-, -, -, -, -, hdegL, -⟩ := PadicSections.V.CBaseT_base k L hL
  obtain ⟨-, -, -, -, -, hdegF, -⟩ := PadicSections.V.CBaseT_base κ F hF
  let yy : Fin g → B.HPlace k L := fun i => if h : i = j0 then x0 else (hu i h).choose
  have hyy : ∀ i, i ≠ j0 → u i = up (yy i) := by
    intro i hi
    simp only [yy, dif_neg hi]
    exact (hu i hi).choose_spec
  have hoff : ∀ f : L, algebraMap L F f ∈ (u j0).1 := by
    rcases hdich (u j0) with ⟨y0, hy0⟩ | h
    · exfalso
      let y' : Fin g → B.HPlace k L := Function.update yy j0 y0
      have hy' : ∀ i, u i = up (y' i) := by
        intro i
        by_cases hi : i = j0
        · subst hi; simp only [y', Function.update_self]; exact hy0
        · simp only [y', Function.update_of_ne hi]; exact hyy i hi
      have hrel' : n • ((∑ i, Finsupp.single (v i) (1 : ℤ)) - Finsupp.single (up x0) (g : ℤ)) -
          ((∑ i, Finsupp.single (up (y' i)) (1 : ℤ)) - Finsupp.single (up x0) (g : ℤ)) ∈ B.Prin κ F := by
        simp only [← hy']; exact hrel
      have hC := constantMultipleClassForcesConstant_of hLV
      unfold constantMultipleClassForcesConstant ForAllConstantFieldExtensions at hC
      obtain ⟨y, hy⟩ := hC k L κ F hL hF htr hc htop hex up hup hdiv n g g g v y' x0 hn hv hh0 hrel' j
      exact hvj y hy
    · exact h
  have hupd : ∀ V : B.HPlace k L,
      Function.update (fun i => up (Function.update yy j0 V i)) j0 (u j0) = u := by
    intro V
    funext i
    by_cases hi : i = j0
    · subst hi; simp
    · simp only [Function.update_of_ne hi]; exact (hyy i hi).symm
  apply degZeroDivisible_of_shift hdegL n x0 ((∑ i ∈ Finset.univ.erase j0, Finsupp.single (yy i) (1 : ℤ)) -
    Finsupp.single x0 (g : ℤ))
  intro V
  have hLf := divisibleClassSpecializationStep_holds
  unfold divisibleClassSpecializationStep ForAllConstantFieldExtensions at hLf
  have hprem : ∃ y' ∈ B.DegreeZeroDivisors κ F, (∑ i, Finsupp.single (Function.update (fun i => up (Function.update yy j0 V i)) j0 (u j0) i) (1 : ℤ)) -
      Finsupp.single (up x0) (g : ℤ) - n • y' ∈ B.Prin κ F := by
    refine ⟨_, sum_single_sub_single_mem_degreeZero hdegF g v (up x0), ?_⟩
    rw [hupd V]
    have e : (∑ i, Finsupp.single (u i) (1 : ℤ)) - Finsupp.single (up x0) (g : ℤ) -
        n • ((∑ i, Finsupp.single (v i) (1 : ℤ)) - Finsupp.single (up x0) (g : ℤ)) =
        -(n • ((∑ i, Finsupp.single (v i) (1 : ℤ)) - Finsupp.single (up x0) (g : ℤ)) -
          ((∑ i, Finsupp.single (u i) (1 : ℤ)) - Finsupp.single (up x0) (g : ℤ))) := by abel
    rw [e]; exact neg_mem hrel
  obtain ⟨z, hz, hzP⟩ := hLf k L κ F hL hF htr hc htop hex up hup n g x0 (Function.update yy j0 V) j0 (u j0) hoff hprem
  refine ⟨z, hz, ?_⟩
  have e2 : (∑ i, Finsupp.single (Function.update yy j0 V i) (1 : ℤ)) =
      Finsupp.single V (1 : ℤ) + ∑ i ∈ Finset.univ.erase j0, Finsupp.single (yy i) (1 : ℤ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0), Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [e2] at hzP
  have e3 : (∑ i ∈ Finset.univ.erase j0, Finsupp.single (yy i) (1 : ℤ)) - Finsupp.single x0 (g : ℤ) +
      Finsupp.single V (1 : ℤ) - n • z =
      Finsupp.single V (1 : ℤ) + ∑ i ∈ Finset.univ.erase j0, Finsupp.single (yy i) (1 : ℤ) -
        Finsupp.single x0 (g : ℤ) - n • z := by abel
  rw [e3]; exact hzP

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
