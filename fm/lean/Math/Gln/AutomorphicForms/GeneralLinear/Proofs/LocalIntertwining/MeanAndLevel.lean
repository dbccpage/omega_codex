import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.LocalSeries.CompactAverageFiniteSum
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.Recurrence.LevelSpan

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MaximalCompactMean
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.Proofs₂.TorusLaurentExpansion GeneralLinearForms.Proofs₂.FactorisationAtPlaces GeneralLinearForms.Proofs₂.LocallyConstantCompactMean GeneralLinearForms.Proofs₂.GammaRecurrenceRelation

variable {k : Type} [Field k] [NumberField k] {m : ℕ} [AdeleTopologyProperties k]

def HasRightLevel (u : Pl k) (t : u.adicCompletion k) (f : GL (Fin m) (u.adicCompletion k) → ℂ) : Prop := ∀ κ' ∈ PrincipalCongruenceSubgroup₉ u m t, ∀ g, f (g * κ') = f g

theorem compactMean_one (ho : ReductionTheoryDef3) (hc : St_cmp) (u : Pl k) : mK (m := m) u (fun _ => 1) = 1 := by
  have V0 : ((Measure.haar : Measure (G k m)) (B0 k m)).toReal ≠ 0 := (ENNReal.toReal_pos (B0_pos (hc k m)).ne' (B0_fin (ho k m) (hc k m)).ne).ne'
  unfold mK
  rw [setIntegral_const, Measure.real]
  simp [V0]

theorem compactMean_eq_finite_mean_of_level (ho : ReductionTheoryDef3) (hb : St_bas) (hc : St_cmp) (u : Pl k) {t : u.adicCompletion k} (ht : t ≠ 0) :
    ∃ (ι : Type) (T : Finset ι) (κ : ι → GL (Fin m) (u.adicCompletion k)) (a : ι → ℂ), (∀ c ∈ T, κ c ∈ KO u m) ∧ ∑ c ∈ T, a c = 1 ∧
      ∀ f : GL (Fin m) (u.adicCompletion k) → ℂ, HasRightLevel u t f → mK u f = ∑ c ∈ T, a c * f (κ c) := by
  obtain ⟨ι, T, κ, a, h⟩ := compactAverage_eq_finite_sum (m := m) ho hb hc u ht
  have key : ∀ f : GL (Fin m) (u.adicCompletion k) → ℂ, HasRightLevel u t f → mK u f = ∑ c ∈ T.filter (fun c => κ c ∈ KO u m), a c * f (κ c) := by
    intro f hf
    have e : mK u f = mK u (fun g => if g ∈ KO u m then f g else 0) := compactMean_congr hc u fun κ' hκ' => by simp [hκ']
    rw [e, h _ (fun κ' hκ' g => by
      have : g * κ' ∈ KO u m ↔ g ∈ KO u m := Subgroup.mul_mem_cancel_right _ hκ'.1
      simp only [this, hf κ' hκ' g]), Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs <;> simp
  refine ⟨ι, T.filter (fun c => κ c ∈ KO u m), κ, a, fun c hc' => (Finset.mem_filter.1 hc').2, ?_, key⟩
  have := key (fun _ => 1) (fun _ _ _ => rfl)
  rw [compactMean_one ho hc] at this
  simpa using this.symm

theorem compactMean_sum_of_level (ho : ReductionTheoryDef3) (hb : St_bas) (hc : St_cmp) (u : Pl k) {t : u.adicCompletion k} (ht : t ≠ 0) {ι : Type*} (S : Finset ι)
    (g : ι → GL (Fin m) (u.adicCompletion k) → ℂ) (hg : ∀ i ∈ S, HasRightLevel u t (g i)) : mK u (fun κ => ∑ i ∈ S, g i κ) = ∑ i ∈ S, mK u (g i) := by
  obtain ⟨_, T, κ, a, h⟩ := compactAverage_eq_finite_sum (m := m) ho hb hc u ht
  rw [h _ (fun κ' hκ' x => Finset.sum_congr rfl fun i hi => hg i hi κ' hκ' x), Finset.sum_congr rfl fun i hi => h _ (hg i hi), Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => Finset.mul_sum ..

theorem up_Kl (hc : St_cmp) (hm : St_mat) (u : Pl k) {t : u.adicCompletion k} {κ : GL (Fin m) (u.adicCompletion k)} (h : κ ∈ PrincipalCongruenceSubgroup₉ u m t) :
    up m.le_succ κ ∈ PrincipalCongruenceSubgroup₉ u (m + 1) t := by
  refine ⟨upperLeftEmbedding_mem_maximalCompact hc hm u h.1, fun i j => ?_⟩
  rw [Matrix.sub_apply, ((hm _ (m + 1)).up m m.le_succ κ).2.2.2.2 i j]
  by_cases e : i.val < m ∧ j.val < m
  · rw [dif_pos e]
    have := h.2 ⟨i, e.1⟩ ⟨j, e.2⟩
    rw [Matrix.sub_apply] at this
    have e1 : (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) (u.adicCompletion k)) i j = (1 : Matrix (Fin m) (Fin m) (u.adicCompletion k)) ⟨i, e.1⟩ ⟨j, e.2⟩ := by
      simp [Matrix.one_apply, Fin.ext_iff]
    rwa [e1]
  · rw [dif_neg e, Matrix.one_apply, sub_self, norm_zero]; exact norm_nonneg _

end GeneralLinearForms.Proofs₂.MaximalCompactMean
