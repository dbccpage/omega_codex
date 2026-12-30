import Mathlib

open MeasureTheory Set
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdelicIteratedConvolution

theorem prod_single {H : Type} [Monoid H] : ∀ (m : ℕ) (f : Fin m → H) (a0 : Fin m), (∀ a, a ≠ a0 → f a = 1) →
    (List.ofFn f).prod = f a0 := by
  intro m
  induction m with
  | zero => intro f a0; exact a0.elim0
  | succ m ih =>
    intro f a0 h
    rw [List.ofFn_succ, List.prod_cons]
    induction a0 using Fin.cases with
    | zero =>
      have : (fun a : Fin m => f a.succ) = fun _ => 1 := funext fun a => h _ (Fin.succ_ne_zero a)
      rw [this, List.ofFn_const, List.prod_replicate, one_pow, mul_one]
    | succ b =>
      rw [h 0 (Fin.succ_ne_zero b).symm, one_mul]
      exact ih (fun a => f a.succ) b fun a ha => h _ fun e => ha (Fin.succ_injective _ e)

section iter
variable {ι H Γ : Type} [TopologicalSpace H] [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  [Monoid Γ] [TopologicalSpace Γ] [ContinuousMul Γ] (ν : Measure H) [SigmaFinite ν] [IsFiniteMeasureOnCompacts ν]
  (j : ι → H → Γ) (F : ι → H → ℂ) (h : Γ → ℂ)

def IteratedIntegrand {m : ℕ} (σ : Fin m → ι) (g : Γ) (o : Fin m → H) : ℂ :=
  (∏ a, F (σ a) (o a)) * h (g * (List.ofFn fun a => j (σ a) (o a)).prod)

variable {j F h}

theorem continuous_iteratedIntegrand (hj : ∀ i, Continuous (j i)) (hF : ∀ i, Continuous (F i)) (hh : Continuous h) {m : ℕ} (σ : Fin m → ι) (g : Γ) :
    Continuous (IteratedIntegrand j F h σ g) := by
  unfold IteratedIntegrand
  refine (continuous_finsetProd _ fun a _ => (hF _).comp (continuous_apply a)).mul (hh.comp (continuous_const.mul ?_))
  simp only [List.ofFn_eq_map]
  exact continuous_list_prod _ fun a _ => (hj _).comp (continuous_apply a)

theorem hasCompactSupport_iteratedIntegrand (hc : ∀ i, HasCompactSupport (F i)) {m : ℕ} (σ : Fin m → ι) (g : Γ) : HasCompactSupport (IteratedIntegrand j F h σ g) := by
  refine HasCompactSupport.intro (isCompact_univ_pi fun a => hc (σ a)) fun o ho => ?_
  simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at ho
  obtain ⟨a, ha⟩ := ho
  unfold IteratedIntegrand
  rw [Finset.prod_eq_zero (Finset.mem_univ a) (image_eq_zero_of_notMem_tsupport (f := F (σ a)) ha), zero_mul]

theorem iter (hj : ∀ i, Continuous (j i)) (hF : ∀ i, Continuous (F i)) (hc : ∀ i, HasCompactSupport (F i)) (hh : Continuous h) :
    ∀ (m : ℕ) (σ : Fin m → ι) (g : Γ),
      (List.ofFn σ).foldr (fun i w g => ∫ x, F i x * w (g * j i x) ∂ν) h g = ∫ o, IteratedIntegrand j F h σ g o ∂Measure.pi fun _ : Fin m => ν := by
  intro m
  induction m with
  | zero =>
    intro σ g
    rw [Measure.pi_of_empty, integral_dirac]
    simp [IteratedIntegrand]
  | succ m ih =>
    intro σ g
    have mp := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => ν) 0).symm
    have hi : Integrable (IteratedIntegrand j F h σ g) (Measure.pi fun _ : Fin (m + 1) => ν) :=
      (continuous_iteratedIntegrand hj hF hh σ g).integrable_of_hasCompactSupport (hasCompactSupport_iteratedIntegrand hc σ g)
    have hi2 : Integrable (fun z => IteratedIntegrand j F h σ g ((MeasurableEquiv.piFinSuccAbove (fun _ => H) 0).symm z))
        (ν.prod (Measure.pi fun _ : Fin m => ν)) := mp.integrable_comp_of_integrable hi
    rw [← mp.integral_comp' (IteratedIntegrand j F h σ g), integral_prod _ hi2, List.ofFn_succ, List.foldr_cons]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    show F (σ 0) x * _ = _
    rw [ih (fun a => σ a.succ) (g * j (σ 0) x), ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun o => ?_)
    show _ = IteratedIntegrand j F h σ g (Fin.insertNth 0 x o)
    unfold IteratedIntegrand
    rw [Fin.prod_univ_succ, List.ofFn_succ, List.prod_cons]
    simp only [Fin.insertNth_zero', Fin.cons_zero, Fin.cons_succ]
    rw [mul_assoc, mul_assoc]
end iter

end GeneralLinearForms.Proofs₂.AdelicIteratedConvolution
