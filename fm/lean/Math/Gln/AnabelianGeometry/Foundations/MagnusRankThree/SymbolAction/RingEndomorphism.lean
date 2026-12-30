import Gln.AnabelianGeometry.Foundations.MagnusRankThree.SymbolAction.WordEvaluation
import Gln.AnabelianGeometry.Foundations.MagnusRankThree.NormalForm.Filtration

namespace PadicSections
namespace MagnusRankThree
open PadicSections.MagnusFiltration PadicSections.MagnusFiltration.SurfaceWeightFiltration PadicSections.MagnusFiltration.LetterRaisingWeights

section
variable {p g w n : ℕ} (β μ : SL g → SurfaceWordRing p g w n) (βu : SurfaceWordRing p g w n)

noncomputable def LeibnizSum : List (SL g) → SurfaceWordRing p g w n
  | [] => 0
  | a :: l => μ a * (l.map β).prod + β a * LeibnizSum l

variable (Θ : SurfaceWordRing p g w n →+* SurfaceWordRing p g w n) (v j r : ℕ)
  (hβ : ∀ a, β a ∈ J p g w n w)
  (hΘ : ∀ k y, y ∈ J p g w n k → Θ y - y ∈ J p g w n (k + v))
  (hδ : ∀ a, Θ (β a) - β a - ((p : ℤ) ^ v • μ a + (p : ℤ) ^ j • (βu * β a - β a * βu)) ∈
    J p g w n (w + v + r))
  (hvr : r ≤ v)

include hβ hΘ hδ hvr in
theorem map_word_sub_leibnizSum_sub_commutator_mem : ∀ l : List (SL g),
    Θ ((l.map β).prod) - (l.map β).prod - ((p : ℤ) ^ v • LeibnizSum β μ l +
      (p : ℤ) ^ j • (βu * (l.map β).prod - (l.map β).prod * βu)) ∈ J p g w n (w * l.length + v + r)
  | [] => by simp [LeibnizSum]
  | a :: l => by
    have ih := map_word_sub_leibnizSum_sub_commutator_mem l
    have hQ := list_mem β hβ l
    have hdQ := hΘ _ _ hQ
    have hda := hΘ _ _ (hβ a)
    have e : Θ (((a :: l).map β).prod) - ((a :: l).map β).prod - ((p : ℤ) ^ v • LeibnizSum β μ (a :: l) +
        (p : ℤ) ^ j • (βu * ((a :: l).map β).prod - ((a :: l).map β).prod * βu)) =
        (Θ (β a) - β a - ((p : ℤ) ^ v • μ a + (p : ℤ) ^ j • (βu * β a - β a * βu))) * (l.map β).prod +
        (Θ (β a) - β a) * (Θ ((l.map β).prod) - (l.map β).prod) +
        β a * (Θ ((l.map β).prod) - (l.map β).prod - ((p : ℤ) ^ v • LeibnizSum β μ l +
          (p : ℤ) ^ j • (βu * (l.map β).prod - (l.map β).prod * βu))) := by
      simp only [List.map_cons, List.prod_cons, map_mul, LeibnizSum, smul_add, smul_sub, mul_add,
        add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc]
      abel
    rw [e, List.length_cons]
    refine add_mem (add_mem ?_ ?_) ?_
    · exact anti (le_of_eq (by ring)) (mul_mem (hδ a) hQ)
    · exact anti (by rw [Nat.mul_succ]; omega) (mul_mem hda hdQ)
    · exact anti (le_of_eq (by ring)) (mul_mem (hβ a) ih)

noncomputable def LeibnizSumHom : IntWordComb (SL g) →+ SurfaceWordRing p g w n :=
  Finsupp.liftAddHom fun l => zmultiplesHom _ (LeibnizSum β μ l)

theorem leibnizSumHom_single (l : List (SL g)) (c : ℤ) :
    LeibnizSumHom β μ (Finsupp.single l c) = c • LeibnizSum β μ l := by
  simp [LeibnizSumHom]

include hβ hΘ hδ hvr in
theorem map_wordEval_sub_leibnizSumHom_sub_commutator_mem {k : ℕ} {s : IntWordComb (SL g)} (hs : s ∈ WordWeightFiltration p (fun _ => w) k) :
    Θ (WordEval β s) - WordEval β s - ((p : ℤ) ^ v • LeibnizSumHom β μ s +
      (p : ℤ) ^ j • (βu * WordEval β s - WordEval β s * βu)) ∈ J p g w n (k + v + r) := by
  let V : IntWordComb (SL g) →+ SurfaceWordRing p g w n := WordEvalHom β
  let Ψ : IntWordComb (SL g) →+ SurfaceWordRing p g w n := Θ.toAddMonoidHom.comp V - V -
    ((p : ℤ) ^ v • LeibnizSumHom β μ + (p : ℤ) ^ j • ((AddMonoidHom.mulLeft βu).comp V -
      (AddMonoidHom.mulRight βu).comp V))
  have hΨ : ∀ t, Ψ t = Θ (WordEval β t) - WordEval β t - ((p : ℤ) ^ v • LeibnizSumHom β μ t +
      (p : ℤ) ^ j • (βu * WordEval β t - WordEval β t * βu)) := fun t => rfl
  rw [← hΨ]
  rw [← Finsupp.sum_single s, map_finsuppSum]
  refine AddSubgroup.sum_mem _ fun l _ => ?_
  show Ψ (Finsupp.single l (s l)) ∈ _
  rw [← Finsupp.smul_single_one, map_zsmul, hΨ, leibnizSumHom_single, one_smul]
  have hv1 : WordEval β (Finsupp.single l 1) = (l.map β).prod := by
    rw [wordEval_single, one_smul]
  rw [hv1]
  have h := smul_mem_weightIdeal_add (hs l) (map_word_sub_leibnizSum_sub_commutator_mem β μ βu Θ v j r hβ hΘ hδ hvr l)
  rw [listWeight_const] at h
  refine anti ?_ h
  rw [Nat.mul_comm w]; generalize l.length * w = W; omega

end

end MagnusRankThree
end PadicSections
