import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.BumpProducts

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConvolutionIntegralFormula

theorem in_cons {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] (n : ℕ) (f : (Fin (n + 1) → X) → ℂ) (hf : Integrable f (Measure.pi fun _ : Fin (n + 1) => μ)) :
    ∫ z, f z ∂(Measure.pi fun _ : Fin (n + 1) => μ) = ∫ t, ∫ c, f (Fin.cons t c) ∂(Measure.pi fun _ : Fin n => μ) ∂μ ∧
    ∀ᵐ t ∂μ, Integrable (fun c => f (Fin.cons t c)) (Measure.pi fun _ : Fin n => μ) := by
  have mp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm
  have e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) 0).symm.measurableEmbedding
  have hi := (mp.integrable_comp_emb e).2 hf
  have key : ∀ (t : X) (c : Fin n → X), (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) 0).symm (t, c) = Fin.cons t c := by
    intro t c
    simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
  constructor
  · rw [← mp.integral_comp e f, integral_prod (fun a => f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) 0).symm a)) hi]
    refine integral_congr_ae (Eventually.of_forall fun t => integral_congr_ae (Eventually.of_forall fun c => ?_))
    simp only
    rw [key]
  · filter_upwards [hi.prod_right_ae] with t ht
    refine ht.congr (Eventually.of_forall fun c => ?_)
    simp only [Function.comp]
    rw [key]

theorem fubini_list_prod {X H ι : Type} [MeasurableSpace X] [Monoid H] (μ : Measure X) [SigmaFinite μ] (v : H → ℂ) (c : ι → X → ℂ) (t : ι → X → H) :
    ∀ (N : ℕ) (e : Fin N → ι) (g : H),
      Integrable (fun x : Fin N → X => (∏ i, c (e i) (x i)) * v (g * (List.ofFn fun i => t (e i) (x i)).prod)) (Measure.pi fun _ : Fin N => μ) →
      (List.ofFn e).foldr (fun i (w : H → ℂ) (g : H) => ∫ x, c i x * w (g * t i x) ∂μ) v g =
        ∫ x : Fin N → X, (∏ i, c (e i) (x i)) * v (g * (List.ofFn fun i => t (e i) (x i)).prod) ∂(Measure.pi fun _ : Fin N => μ) := by
  intro N
  induction N with
  | zero =>
    intro e g _
    simp [Measure.real, Measure.pi_univ]
  | succ N ih =>
    intro e g hf
    obtain ⟨h1, h2⟩ := in_cons μ N _ hf
    rw [h1, List.ofFn_succ, List.foldr_cons]
    refine integral_congr_ae ?_
    filter_upwards [h2] with x0 hx0
    have key : ∀ y : Fin N → X, (∏ i, c (e i) ((Fin.cons x0 y : Fin (N + 1) → X) i)) * v (g * (List.ofFn fun i => t (e i) ((Fin.cons x0 y : Fin (N + 1) → X) i)).prod) =
        c (e 0) x0 * ((∏ i : Fin N, c (e i.succ) (y i)) * v (g * t (e 0) x0 * (List.ofFn fun i : Fin N => t (e i.succ) (y i)).prod)) := by
      intro y
      rw [Fin.prod_univ_succ, List.ofFn_succ, List.prod_cons]
      simp only [Fin.cons_zero, Fin.cons_succ, mul_assoc]
    simp only [key] at hx0 ⊢
    rw [integral_const_mul]
    by_cases hc : c (e 0) x0 = 0
    · simp [hc]
    · rw [ih (fun i => e i.succ) (g * t (e 0) x0) ((integrable_const_mul_iff (Ne.isUnit hc) _).1 hx0)]

theorem prod_ite {M ι : Type} [Monoid M] (a : M) (i0 : ι) : ∀ l : List ι, l.Nodup → (l.map fun i => if i = i0 then a else 1).prod = if i0 ∈ l then a else 1 := by
  intro l
  induction l with
  | nil => simp
  | cons b l ih =>
    intro h
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.prod_cons, ih h.2]
    by_cases hb : b = i0
    · subst hb; simp [h.1]
    · have : i0 ≠ b := fun h => hb h.symm
      simp [hb, this]

end GeneralLinearForms.Proofs₂.ConvolutionIntegralFormula
