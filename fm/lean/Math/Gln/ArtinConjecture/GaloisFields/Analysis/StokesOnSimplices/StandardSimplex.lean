import Gln.ArtinConjecture.GaloisFields.Statements.DeRhamDuality.StraightSimplexDeRhamMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
set_option autoImplicit false
open MeasureTheory Set
open ArtinGalois.Z
noncomputable section
namespace ArtinGaloisProofs.DeRhamCocycleStokes
variable {n : ℕ}

def top (k : Fin (n + 1)) (s : Fin n → ℝ) : Fin (n + 1) → ℝ := k.insertNth (1 - ∑ i, s i) s

theorem insert_mem (k : Fin (n + 1)) (τ : ℝ) (s : Fin n → ℝ) :
    k.insertNth τ s ∈ Setup.simp (n + 1) ↔ 0 ≤ τ ∧ (∀ i, 0 ≤ s i) ∧ τ + ∑ i, s i ≤ 1 := by
  simp [Setup.simp, Fin.forall_iff_succAbove k, Fin.sum_univ_succAbove _ k, and_assoc]

theorem insert_zero_mem (k : Fin (n + 1)) {s : Fin n → ℝ} (hs : s ∈ Setup.simp n) :
    k.insertNth (0 : ℝ) s ∈ Setup.simp (n + 1) := by
  rw [insert_mem]; exact ⟨le_rfl, hs.1, by simpa using hs.2⟩

theorem top_mem (k : Fin (n + 1)) {s : Fin n → ℝ} (hs : s ∈ Setup.simp n) : top k s ∈ Setup.simp (n + 1) := by
  rw [top, insert_mem]; exact ⟨sub_nonneg.2 hs.2, hs.1, by simp⟩

theorem mem_iff_top (k : Fin (n + 1)) (s : Fin n → ℝ) : s ∈ Setup.simp n ↔ ∀ i, 0 ≤ top k s i := by
  simp [top, Setup.simp, Fin.forall_iff_succAbove k, and_comm]

theorem simp_compact (n : ℕ) : IsCompact (Setup.simp n) := by
  refine (isCompact_Icc (a := (0 : Fin n → ℝ)) (b := 1)).of_isClosed_subset ?_ ?_
  · have e : Setup.simp n = (⋂ i : Fin n, {t : Fin n → ℝ | 0 ≤ t i}) ∩ {t | ∑ i, t i ≤ 1} := by
      ext t; simp [Setup.simp]
    rw [e]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_le (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  · intro t ht
    exact ⟨ht.1, fun i => (Finset.single_le_sum (fun j _ => ht.1 j) (Finset.mem_univ i)).trans ht.2⟩

theorem simp_meas (n : ℕ) : MeasurableSet (Setup.simp n) := (simp_compact n).measurableSet

theorem insert_cont (k : Fin (n + 1)) (f : (Fin n → ℝ) → ℝ) (hf : Continuous f) :
    Continuous fun s : Fin n → ℝ => (k.insertNth (f s) s : Fin (n + 1) → ℝ) :=
  Continuous.finInsertNth k hf continuous_id

theorem top_cont (k : Fin (n + 1)) : Continuous (top k) :=
  insert_cont k _ (by fun_prop)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

omit [CompleteSpace V] in
theorem fubini (k : Fin (n + 1)) {f : (Fin (n + 1) → ℝ) → V} (hf : IntegrableOn f (Setup.simp (n + 1))) :
    ∫ t in Setup.simp (n + 1), f t =
      ∫ s in Setup.simp n, ∫ τ in (0 : ℝ)..(1 - ∑ i, s i), f (k.insertNth τ s) := by
  rw [← integral_indicator (simp_meas _), ← integral_indicator (simp_meas n)]
  have hi : Integrable ((Setup.simp (n + 1)).indicator f) := hf.integrable_indicator (simp_meas _)
  have he := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) k).symm
  rw [← he.integral_comp' ((Setup.simp (n + 1)).indicator f)]
  have hi' := (he.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hi
  rw [Measure.volume_eq_prod] at hi' ⊢
  refine (integral_prod_symm _ hi').trans (integral_congr_ae (.of_forall fun s => ?_))
  have e : ∀ τ : ℝ, (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) k).symm (τ, s) = k.insertNth τ s :=
    fun τ => rfl
  by_cases hs : s ∈ Setup.simp n
  · have h0 : 0 ≤ 1 - ∑ i, s i := sub_nonneg.2 hs.2
    rw [indicator_of_mem hs, intervalIntegral.integral_of_le h0, ← integral_Icc_eq_integral_Ioc,
      ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (.of_forall fun τ => ?_)
    by_cases hτ : τ ∈ Icc 0 (1 - ∑ i, s i)
    · have : k.insertNth τ s ∈ Setup.simp (n + 1) := (insert_mem k τ s).2 ⟨hτ.1, hs.1, by linarith [hτ.2]⟩
      simp only [Function.comp_apply, e, indicator_of_mem hτ, indicator_of_mem this]
    · have : k.insertNth τ s ∉ Setup.simp (n + 1) := fun h =>
        hτ ⟨((insert_mem k τ s).1 h).1, by linarith [((insert_mem k τ s).1 h).2.2]⟩
      simp only [Function.comp_apply, e, indicator_of_notMem hτ, indicator_of_notMem this]
  · have : ∀ τ : ℝ, k.insertNth τ s ∉ Setup.simp (n + 1) := fun τ h => by
      obtain ⟨a, b, c⟩ := (insert_mem k τ s).1 h
      exact hs ⟨b, by linarith⟩
    simp only [Function.comp_apply, e, indicator_of_notMem (this _), integral_zero, indicator_of_notMem hs]

theorem stokes (k : Fin (n + 1)) {g g' : (Fin (n + 1) → ℝ) → V}
    (hg : ContinuousOn g (Setup.simp (n + 1))) (hg' : ContinuousOn g' (Setup.simp (n + 1)))
    (hd : ∀ τ s, k.insertNth τ s ∈ Setup.simp (n + 1) →
      HasDerivAt (fun u : ℝ => g (k.insertNth u s)) (g' (k.insertNth τ s)) τ) :
    ∫ t in Setup.simp (n + 1), g' t =
      (∫ s in Setup.simp n, g (top k s)) - ∫ s in Setup.simp n, g (k.insertNth (0 : ℝ) s) := by
  rw [fubini k (hg'.integrableOn_compact (simp_compact _)), ← integral_sub]
  · refine setIntegral_congr_fun (simp_meas n) fun s hs => ?_
    have h0 : 0 ≤ 1 - ∑ i, s i := sub_nonneg.2 hs.2
    have hm : ∀ τ ∈ uIcc 0 (1 - ∑ i, s i), k.insertNth τ s ∈ Setup.simp (n + 1) := fun τ hτ => by
      rw [uIcc_of_le h0] at hτ
      exact (insert_mem k τ s).2 ⟨hτ.1, hs.1, by linarith [hτ.2]⟩
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ hτ => hd τ s (hm τ hτ))
      ((hg'.comp (Continuous.finInsertNth k continuous_id continuous_const).continuousOn hm).intervalIntegrable)
  · exact (hg.comp (top_cont k).continuousOn fun s hs => top_mem k hs).integrableOn_compact (simp_compact n)
  · exact (hg.comp (insert_cont k _ continuous_const).continuousOn
      fun s hs => insert_zero_mem k hs).integrableOn_compact (simp_compact n)

def swapFirstLastBarycentric (n : ℕ) : ℝ × (Fin n → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
  MeasurableEquiv.ofInvolutive (fun p => (1 - ∑ i, p.2 i - p.1, p.2))
    (fun p => Prod.ext (by simp) rfl) (by fun_prop)

theorem measurePreserving_swapFirstLastBarycentric (n : ℕ) : MeasurePreserving (swapFirstLastBarycentric n) := by
  have h1 : MeasurePreserving (fun p : (Fin n → ℝ) × ℝ => (p.1, 1 - ∑ i, p.1 i - p.2))
      ((volume : Measure (Fin n → ℝ)).prod volume) ((volume : Measure (Fin n → ℝ)).prod volume) :=
    (MeasurePreserving.id _).skew_product (g := fun (s : Fin n → ℝ) (τ : ℝ) => 1 - ∑ i, s i - τ) (by fun_prop)
      (.of_forall fun s => (Measure.measurePreserving_sub_left volume _).map_eq)
  rw [Measure.volume_eq_prod]
  exact (Measure.measurePreserving_swap.comp h1).comp Measure.measurePreserving_swap

omit [CompleteSpace V] in
theorem top_eq (k : Fin (n + 1)) (h : (Fin (n + 1) → ℝ) → V) :
    ∫ s in Setup.simp n, h (top k s) = ∫ s in Setup.simp n, h (top 0 s) := by
  induction k using Fin.cases with
  | zero => rfl
  | succ j =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := j.isLt; omega⟩
    let Φ : (Fin (m + 1) → ℝ) ≃ᵐ (Fin (m + 1) → ℝ) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).trans
        ((swapFirstLastBarycentric m).trans (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) j).symm)
    have hΦ : MeasurePreserving Φ :=
      ((volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j).symm.comp (measurePreserving_swapFirstLastBarycentric m)).comp
        (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0)
    have e : ∀ s, top 0 (Φ s) = top j.succ s := fun s => by
      have h1 : Φ s = j.insertNth (1 - ∑ i, Fin.tail s i - s 0) (Fin.tail s) := rfl
      obtain ⟨a, r, rfl⟩ : ∃ a r, s = Fin.cons a r := ⟨_, _, (Fin.cons_self_tail s).symm⟩
      rw [h1]
      simp only [top, Fin.tail_cons, Fin.cons_zero, Fin.insertNth_zero', Fin.insertNth_succ_cons]
      congr 1
      · simp [Fin.sum_univ_succAbove _ j]; ring
      · congr 1; simp [Fin.sum_univ_succ]; ring
    rw [← integral_indicator (simp_meas _), ← integral_indicator (simp_meas _)]
    conv_rhs => rw [← hΦ.integral_comp']
    refine integral_congr_ae (.of_forall fun s => ?_)
    have hm : Φ s ∈ Setup.simp (m + 1) ↔ s ∈ Setup.simp (m + 1) := by
      rw [mem_iff_top 0, mem_iff_top j.succ s, e]
    by_cases hs : s ∈ Setup.simp (m + 1)
    · simp [indicator_of_mem hs, indicator_of_mem (hm.2 hs), e]
    · simp [indicator_of_notMem hs, indicator_of_notMem (fun h' => hs (hm.1 h'))]

end ArtinGaloisProofs.DeRhamCocycleStokes
