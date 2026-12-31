import Gln.AnabelianGeometry.Foundations.Curves.GaloisSymmetry.ModuleStatement
import Gln.AnabelianGeometry.Foundations.Curves.GaloisSymmetry.GoodWords
import Gln.AnabelianGeometry.Foundations.Curves.GaloisSymmetry.ReductionNonzero
import Gln.AnabelianGeometry.Foundations.Statements.DigitWordLemma.Decomposition

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel

theorem HzkLkaTop_of (hBL3 : GaloisModelSubmoduleStatement) (hFin : FiniteZerosAndPoles) : DigitWordLemmaFieldPart := by
  intro p _ K _ X _ hX om hom j ist hist b y Fs th hy hMD hS Kt hfd hgal hff htht hres Gt hGt hGal
  obtain ⟨rd, act, hu, hGd⟩ := hGal
  have hX' := hX
  obtain ⟨hfin, hchar, -, hc0, hc1, -, -, -, hh, -⟩ := hX'
  haveI := hfin
  haveI := hchar
  have hnz : ∀ i, (fun i => algebraMap K Kt (X.h i)) i ≠ 0 := fun i h => (hh i).1 ((map_eq_zero _).1 h)
  obtain ⟨tht, hmdt⟩ := htht
  have htr : Transcendental X.k (algebraMap K Kt y) := hmdt.1
  haveI : FiniteDimensional (IntermediateField.adjoin X.k {(algebraMap K Kt y)}) Kt := finiteDimensional_adjoin_of_monogenic hmdt
  haveI : Finite (Kt ≃ₐ[IntermediateField.adjoin X.k {(algebraMap K Kt y)}] Kt) := finite_algEquiv_adjoin_simple X Kt (algebraMap K Kt y)
  haveI : Fintype (ScalingSubgroup X Kt (algebraMap K Kt y) (fun i => algebraMap K Kt (X.h i))) := Fintype.ofFinite _
  haveI := Fintype.ofFinite X.k
  obtain ⟨f, -, hfc⟩ := FiniteField.card X.k p
  have hf : qq X = p ^ (f : ℕ) := by rw [qq, Nat.card_eq_fintype_card, hfc]
  have hf1 : 1 ≤ (f : ℕ) := f.pos
  have hq3 : 3 ≤ qq X := by
    classical
    have h3 : ({0, 1, X.c} : Finset X.k).card = 3 :=
      Finset.card_eq_three.mpr ⟨0, 1, X.c, zero_ne_one, fun h => hc0 h.symm, fun h => hc1 h.symm, rfl⟩
    rw [qq, Nat.card_eq_fintype_card, ← h3]
    exact Finset.card_le_univ _
  have hEy : LinearFactorProduct₃ (algebraMap K Kt y) Fs ≠ 0 := by
    unfold LinearFactorProduct₃
    refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.2 fun a _ => ?_)
    · intro h; apply htr; rw [h]; exact isAlgebraic_zero
    · intro h; apply htr; rw [sub_eq_zero] at h; rw [h]; exact isAlgebraic_algebraMap a
  have hfix : ∀ de : Kt ≃ₐ[IntermediateField.adjoin X.k {(algebraMap K Kt y)}] Kt, de ((fun i => algebraMap K Kt (X.h i)) ist) = (fun i => algebraMap K Kt (X.h i)) ist := by
    intro de
    have h1 : de (algebraMap K Kt y) = (algebraMap K Kt y) := de.commutes ⟨(algebraMap K Kt y), IntermediateField.subset_adjoin X.k {(algebraMap K Kt y)} rfl⟩
    show de (algebraMap K Kt (X.h ist)) = algebraMap K Kt (X.h ist)
    rw [hy, map_pow, map_pow, h1]
  have hcc1 := automorphismScalingConstant_eq_one X Kt (algebraMap K Kt y) (fun i => algebraMap K Kt (X.h i)) ist hnz hfix
  have hsym := symmetry_levelLinearAction X om Gt Kt (algebraMap K Kt y) Fs (fun i => algebraMap K Kt (X.h i)) ist b rd act hu hGt hGd hnz f hf hf1
  obtain ⟨w1, hw1, hgood⟩ := exists_infix_good_of_character_eq_one X om Kt (algebraMap K Kt y) Fs (fun i => algebraMap K Kt (X.h i)) hff hnz hEy hFin hq3 ist b j f hf hf1
  have hB : GaloisSymmetryLevelConclusion X om Gt Kt (algebraMap K Kt y) Fs (fun i => algebraMap K Kt (X.h i)) ist b act := fun κ n0 x0 hg n hn E' h1 h2 =>
    hBL3 p K X hX om hom ist b y Fs th hy hMD Kt hfd hgal hff ⟨tht, hmdt⟩ hres Gt hGt rd act hu hGd
      κ n0 x0 hg n hn E' h1 h2
  have hdiv := fun κ D hD => red_eval_ne_zero_of_isUnit_coeff X om Gt Kt (algebraMap K Kt y) Fs (fun i => algebraMap K Kt (X.h i)) ist b rd act hu hom hGd hff htr κ D hD
  have hblm := symmetricModelLevelStatement_of_galoisCover X om Gt Kt (algebraMap K Kt y) Fs (fun i => algebraMap K Kt (X.h i)) ist b rd act hu j hGt hGd hist hcc1 w1 hw1 hgood hB hdiv
  exact ⟨ScalingSubgroup X Kt (algebraMap K Kt y) (fun i => algebraMap K Kt (X.h i)), inferInstance, inferInstance, LevelLinearAction X om Gt Kt (algebraMap K Kt y) (fun i => algebraMap K Kt (X.h i)) act,
    ScalingTeichmullerCharacter X om Kt (algebraMap K Kt y) (fun i => algebraMap K Kt (X.h i)), hsym, hblm⟩

end Hzk
end G
end PadicSections
