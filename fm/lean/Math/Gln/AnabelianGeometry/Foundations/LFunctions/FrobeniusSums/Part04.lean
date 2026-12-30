import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FunctionFieldEulerCharacteristic.Defs
import Gln.AnabelianGeometry.Foundations.LFunctions.FrobeniusCounts.LinearTerms
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
open HE HR CosetSums BrauerInductionTensorProduct FiniteQuotientRepresentations
theorem frobeniusSum_three_of_characterInduction (hB : B1) (hM : Monomiality) : X3 := by
  intro l p _ ka K _ _ _ _ H d f hf
  obtain ⟨N, ho, hN, _, ⟨hf, h1⟩, hk⟩ := TwistingFormula.ker hf
  have := LocalFrobenius.fi ho
  obtain ⟨n, Hs, μ, A, a1, a2⟩ := br l hB N H hN
  choose m U χ e M b1 b2 using fun i => mo hM (SecondReduction.rg l) (a1 i).1 (a1 i).2.2.1
    (rn_sc (a1 i).2.2.2.1 (isMultiplicativeOn_of_le hf (a1 i).2.1) fun g hg => ⟨(a1 i).2.2.2.2 g hg, h1 g hg⟩)
  have f1 := fun i => Subgroup.finiteIndex_of_le (a1 i).1
  have f2 := fun i j => Subgroup.finiteIndex_of_le (b1 i j).1
  have hm : ∀ i j, IsMultiplicativeOn₄ (U i j) (o1 (up (PadicAlgClosure₃ l) (χ i j))) := fun i j => by
    have m := isMultiplicativeOn_rankOne_iff.1 (b1 i j).2.2.2.1.1
    exact isMultiplicativeOn_rankOne_iff.2 ⟨by simp [up, m.1], fun x a y b => by simp [up, m.2 x a y b]⟩
  have c : ∀ i g, iy H (fun g => (sc (fun g => algebraMap _ (PadicAlgClosure₃ l) (μ i g)) f g).trace) (Hs i) g =
      ∑ q : Σ j, Fin (e i j), iy H (up (PadicAlgClosure₃ l) (χ i q.1)) (U i q.1) g := fun i g => by
    simp only [← iy_iy_eq_of_le (b1 i _).2.1 (a1 i).2.1 (character_conj_eq_of_isMultiplicativeOn (hm i _))]
    rw [← iy_finset_sum]
    refine iy_congr fun x hx => ?_
    have q := (hasLinearPart_trace (sc (fun g => algebraMap _ (PadicAlgClosure₃ l) (μ i g)) f) x).2
    rw [b2 i _ _ (hm_o1_one _) ⟨x, hx⟩, (hasLinearPart_prod _ fun j => hasLinearPart_ik_iy (hasLinearPart_trace _) _).2, neg_inj] at q
    rw [← q, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Eq.trans ?_ (iy_finset_sum (H' := U i j) _ fun _ : Fin (e i j) => up (PadicAlgClosure₃ l) (χ i j))
    exact iy_congr fun z hz => by simp [sc, up, ConductorBound₂.ba1 (b1 i j).2.2.2.1 z hz, mul_comm]
  let E := (Fintype.equivFin (Σ i, Σ j, Fin (e i j))).symm
  refine ⟨_, fun k => U (E k).1 (E k).2.1, fun k => up _ (χ (E k).1 (E k).2.1), Finset.univ.filter fun k => (E k).1 ∈ A,
    fun k => ⟨(b1 _ _).2.1.trans (a1 _).2.1, hm _ _, fun g hg e => ⟨(b1 _ _).1 (hk g hg e), by simp [up, ((b1 _ _).2.2.2.2 g (hk g hg e)).1]⟩⟩, fun g hg => ?_⟩
  have q := congrArg (coeff · 1) (a2 (PadicAlgClosure₃ l) _ _ f _ hf (hm_o1_one _) ⟨g, hg⟩)
  simp only [(hasLinearPart_prod _ fun j => hasLinearPart_ik_iy (hasLinearPart_trace _) _).2,
    (hasLinearPart_mul (hasLinearPart_prod _ fun j => hasLinearPart_ik_iy (hasLinearPart_trace _) _) (hasLinearPart_trace _ _)).2, neg_inj, c] at q
  have r : ∀ S : Finset (Fin n), ∑ k ∈ Finset.univ.filter fun k => (E k).1 ∈ S, iy H (up (PadicAlgClosure₃ l) (χ (E k).1 (E k).2.1)) (U (E k).1 (E k).2.1) g =
      ∑ i ∈ S, ∑ q : Σ j, Fin (e i j), iy H (up (PadicAlgClosure₃ l) (χ i q.1)) (U i q.1) g := fun S => by
    rw [Finset.sum_sigma']
    exact Finset.sum_equiv E (by simp) fun _ _ => rfl
  rw [Finset.compl_filter]
  simp only [← Finset.mem_compl]
  rw [r, r, q]; ring
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
