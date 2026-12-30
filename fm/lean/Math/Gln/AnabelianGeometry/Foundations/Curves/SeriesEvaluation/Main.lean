import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SeriesEvaluation.InductionStep
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.Curves.Differentials.UniformizerAlmostEverywhere

noncomputable section

namespace PadicSections
namespace G
open PadicSections.B PadicSections.O UniformizerSeriesValues BlockEvaluationNonvanishing

theorem hEv_holds : EvaluatedDetNeZero := by
  intro k F _ _ _ _ p _ _ hp2 g hF hg hg1 B hB t htd b c gb a hD u ah hc hdet
  classical
  obtain ⟨-, hunif, hdiv, -, hinf, hdeg1, -⟩ := PadicSections.V.CBaseT_base k F hF
  have hfin : ∀ f : F, f ≠ 0 → {V : HPlace k F | V.1.valuation f ≠ 1}.Finite :=
    fun f hf => PadicSections.V.finite_places_valuation_ne_one hunif hdiv hf
  have hbad := PadicSections.V.finite_not_isUnif_sub_const PadicSections.V.CBaseT_base hF htd
  let T : Fin g → F := fun j => t - algebraMap k F (c j)
  have hT : ∀ j, IsUnif (b j) (T j) := hD.2.2.1
  let h : Fin g × Fin (p - 1) → Fin g × Fin (p - 1) → F := fun r i => T i.1 * u r (FinPredSucc i.2)
  have hser : ∀ r i, IsSer (b i.1) (T i.1) (h r i) (ah r i.1 i.2) := fun r i => hc.2 r i.1 i.2
  let Good : Set (HPlace k F) :=
    {V | B V = 0 ∧ (∃ a : k, IsUnif V (t - algebraMap k F a)) ∧ ∀ r s, V.1.valuation (u r s) ≤ 1}
  have hpole : ∀ r s, {V : HPlace k F | 1 < V.1.valuation (u r s)}.Finite := by
    intro r s
    by_cases h0 : u r s = 0
    · simp [h0]
    · exact (hfin _ h0).subset fun V hV => ne_of_gt hV
  have hGood : ∀ E : Set (HPlace k F), E.Finite → ∃ V ∈ Good, V ∉ E := by
    intro E hE
    have hfinAll : (E ∪ {V | ¬ ∃ a : k, IsUnif V (t - algebraMap k F a)} ∪ ↑B.support ∪
        ⋃ r, ⋃ s, {V : HPlace k F | 1 < V.1.valuation (u r s)}).Finite :=
      ((hE.union hbad).union B.support.finite_toSet).union
        (Set.finite_iUnion fun r => Set.finite_iUnion fun s => hpole r s)
    obtain ⟨V, hV⟩ := hfinAll.exists_notMem
    have h1 : V ∉ E := fun h' => hV (Or.inl (Or.inl (Or.inl h')))
    have h2 : ∃ a : k, IsUnif V (t - algebraMap k F a) := by
      by_contra hn; exact hV (Or.inl (Or.inl (Or.inr hn)))
    have h3 : B V = 0 := by
      by_contra hn; exact hV (Or.inl (Or.inr (Finsupp.mem_support_iff.2 hn)))
    have h4 : ∀ r s, V.1.valuation (u r s) ≤ 1 := fun r s => not_lt.1 fun hn =>
      hV (Or.inr (Set.mem_iUnion.2 ⟨r, Set.mem_iUnion.2 ⟨s, hn⟩⟩))
    exact ⟨V, ⟨h3, h2, h4⟩, h1⟩
  have hreg : ∀ V ∈ Good, V.deg = 1 ∧ ∀ r i, V.1.valuation (h r i) ≤ 1 := by
    intro V hV
    refine ⟨hdeg1 V, fun r i => ?_⟩
    obtain ⟨a0, ha0⟩ := hV.2.1
    have ht : V.1.valuation t ≤ 1 := val_le (show HValAt V t a0 from ha0.1)
    have hTV : V.1.valuation (T i.1) ≤ 1 :=
      (V.1.valuation.map_sub _ _).trans (max_le ht (TwistSeriesSums.vc V _))
    simp only [h, map_mul]
    exact mul_le_one' hTV (hV.2.2 _ _)
  have claim : ∀ S : Finset (Fin g), ∃ z : Fin g → HPlace k F, (∀ j ∈ S, z j ∈ Good) ∧
      Set.InjOn z S ∧ (MixedBlockMatrix h ah S z).det ≠ 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨b, by simp, by simp, ?_⟩
      convert hdet using 2
      ext r i; simp [MixedBlockMatrix]
    | @insert m S hm ih =>
      obtain ⟨z, hzG, hzi, hzd⟩ := ih
      obtain ⟨w, hwG, hwz, hwd⟩ := step b T hT h ah hser Good hGood hreg hfin S m hm z hzd
      refine ⟨Function.update z m w, fun j hj => ?_, ?_, hwd⟩
      · by_cases hjm : j = m
        · subst hjm; rw [Function.update_self]; exact hwG
        · rw [Function.update_of_ne hjm]
          exact hzG j ((Finset.mem_insert.1 hj).resolve_left hjm)
      · rw [Finset.coe_insert, Set.injOn_insert (by simpa using hm)]
        have heq : Set.EqOn (Function.update z m w) z S := fun j hj =>
          Function.update_of_ne (fun e => hm (by rw [← e]; exact_mod_cast hj)) _ _
        refine ⟨hzi.congr heq.symm, ?_⟩
        rw [heq.image_eq, Function.update_self]
        exact hwz
  obtain ⟨z, hzG, hzi, hzd⟩ := claim Finset.univ
  let val : Fin g × Fin (p - 1) → Fin g → Fin p → k := fun r j s => ev (z j) (u r s)
  have hzG' : ∀ j, z j ∈ Good := fun j => hzG j (Finset.mem_univ _)
  have hval : ∀ r j s, HValAt (z j) (u r s) (val r j s) :=
    fun r j s => ev_spec (hdeg1 _) ((hzG' j).2.2 r s)
  refine ⟨z, val, fun x y e => hzi (by simp) (by simp) e,
    fun j => ⟨hdeg1 _, (hzG' j).1, (hzG' j).2.1⟩, fun r j s => ⟨(hzG' j).2.2 r s, hval r j s⟩, ?_⟩
  let E : Matrix (Fin g × Fin (p - 1)) (Fin g × Fin (p - 1)) k :=
    Matrix.of fun r i => ev (z i.1) (h r i)
  let τ : Fin g × Fin (p - 1) → k := fun i => ev (z i.1) (T i.1)
  have hE : (MixedBlockMatrix h ah Finset.univ z) = (MvPowerSeries.C).mapMatrix E := by
    ext r i; simp [MixedBlockMatrix, E]
  have hEd : E.det ≠ 0 := by
    intro h0; apply hzd; rw [hE, ← RingHom.map_det, h0, map_zero]
  have hEM : E = (Matrix.of fun (r js : Fin g × Fin (p - 1)) => val r js.1 (FinPredSucc js.2)) *
      Matrix.diagonal τ := by
    ext r i
    rw [Matrix.mul_diagonal]
    simp only [E, τ, val, Matrix.of_apply]
    obtain ⟨a0, ha0⟩ := (hzG' i.1).2.1
    have hTv : HValAt (z i.1) (T i.1) (a0 - c i.1) :=
      val_sub (show HValAt (z i.1) t a0 from ha0.1) (val_const _ _)
    rw [ev_eq (val_mul hTv (hval r i.1 (FinPredSucc i.2))), ev_eq hTv, mul_comm]
  intro h0
  apply hEd
  rw [hEM, Matrix.det_mul, h0, zero_mul]

end G
end PadicSections

end
