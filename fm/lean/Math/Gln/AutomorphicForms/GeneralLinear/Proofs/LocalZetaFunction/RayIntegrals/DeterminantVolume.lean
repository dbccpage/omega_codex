import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.RayIntegrals.DomainCompactOpen

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RayIntegralEvaluation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

def E1 (v : Pl k) (i0 : Fin n) : Mx n (v.adicCompletion k) := fun a b => if a = i0 ∧ b = i0 then 1 else 0

theorem det_add (i0 : Fin n) (x : Mx n (v.adicCompletion k)) (s : v.adicCompletion k) :
    (of (s • E1 v i0 + x)).det = (of x).det + s * (kap i0 x).det := by
  have e : of (s • E1 v i0 + x) = (of x).updateRow i0 (of x i0 + s • Pi.single i0 1) := by
    refine Matrix.ext fun a b => ?_
    by_cases ha : a = i0
    · subst ha
      rw [Matrix.updateRow_self]
      show s * (if a = a ∧ b = a then 1 else 0) + x a b = x a b + s * (Pi.single a 1 : Fin n → v.adicCompletion k) b
      rw [Pi.single_apply, add_comm]; simp
    · rw [Matrix.updateRow_ne ha]
      show s * (if a = i0 ∧ b = i0 then 1 else 0) + x a b = x a b
      simp [ha]
  rw [e, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
  rfl

theorem smul_E1_add_mem_Om (Bs : AdeleComponentProperties k) {t : v.adicCompletion k} {i0 : Fin n} (h0 : i0.val = 0) {x} (hx : x ∈ RayDomain v n t) {s : v.adicCompletion k}
    (hs : ‖s‖ ≤ 1) : s • E1 v i0 + x ∈ RayDomain v n t := by
  intro a b
  have := hx a b
  show if a.val = 0 then ‖s * (if a = i0 ∧ b = i0 then 1 else 0) + x a b‖ ≤ 1 else
    ‖s * (if a = i0 ∧ b = i0 then 1 else 0) + x a b - (if a = b then 1 else 0)‖ ≤ ‖t‖
  by_cases ha : a.val = 0
  · rw [if_pos ha] at this ⊢
    refine (norm_add_le_max_adic Bs _ _).trans (max_le ?_ this)
    split_ifs
    · rwa [mul_one]
    · rw [mul_zero, norm_zero]; exact zero_le_one
  · rw [if_neg ha] at this ⊢
    have : ¬ (a = i0 ∧ b = i0) := fun h => ha (h.1 ▸ h0)
    rw [if_neg this, mul_zero, zero_add]; assumption

theorem mem_Om_of_smul_E1_add_mem (Bs : AdeleComponentProperties k) {t : v.adicCompletion k} {i0 : Fin n} (h0 : i0.val = 0) {x} {s : v.adicCompletion k}
    (hs : ‖s‖ ≤ 1) (hx : s • E1 v i0 + x ∈ RayDomain v n t) : x ∈ RayDomain v n t := by
  have := smul_E1_add_mem_Om Bs h0 hx (s := -s) (by rwa [norm_neg])
  rwa [← add_assoc, neg_smul, neg_add_cancel, zero_add] at this

def RayDomainDetLe (v : Pl k) (n : ℕ) (t c : v.adicCompletion k) : Set (Mx n (v.adicCompletion k)) := {x | x ∈ RayDomain v n t ∧ ‖(of x).det‖ ≤ ‖c‖}

theorem det_cont : Continuous fun x : Mx n (v.adicCompletion k) => (of x).det :=
  Continuous.matrix_det (A := fun x : Mx n (v.adicCompletion k) => of x) continuous_id

theorem isClosed_rayDomain_det_le (t c : v.adicCompletion k) : IsClosed (RayDomainDetLe v n t c) :=
  (isClosed_rayDomain t).inter (isClosed_le (continuous_norm.comp det_cont) continuous_const)

theorem measure_SS_eq_norm_mul_measure_Om (Bs : AdeleComponentProperties k) (lcF : GodementJacquet.AdicCompletionProperMeasure) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] {t c : v.adicCompletion k}
    (ht : ‖t‖ < 1) (hc : c ≠ 0) (hc1 : ‖c‖ ≤ 1) {i0 : Fin n} (h0 : i0.val = 0) :
    muM μ n n (RayDomainDetLe v n t c) = ENNReal.ofReal ‖c‖ * muM μ n n (RayDomain v n t) := by
  have pr : ProperSpace (v.adicCompletion k) := (lcF k v).1
  have a1 : SigmaFinite μ := inferInstance
  have a4 : SigmaFinite (Measure.pi fun _ : Fin n => μ) := inferInstance
  have a5 : SigmaFinite (muM μ n n) := by unfold muM; infer_instance
  have a6 : (Measure.pi fun _ : Fin n => μ).IsAddLeftInvariant := inferInstance
  have a7 : (muM μ n n).IsAddLeftInvariant := by unfold muM; infer_instance
  set B : Set (v.adicCompletion k) := {s | ‖s‖ ≤ 1} with hB
  have mB : MeasurableSet B := (isClosed_le continuous_norm continuous_const).measurableSet
  set T : Set (v.adicCompletion k × Mx n (v.adicCompletion k)) := {p | ‖p.1‖ ≤ 1 ∧ p.1 • E1 v i0 + p.2 ∈ RayDomainDetLe v n t c} with hT
  have mT : MeasurableSet T := by
    refine IsClosed.measurableSet (IsClosed.inter (isClosed_le (continuous_norm.comp continuous_fst) continuous_const) ?_)
    exact (isClosed_rayDomain_det_le t c).preimage (by fun_prop)
  have h1 := Measure.prod_apply (μ := μ) (ν := muM μ n n) mT
  have h2 := Measure.prod_apply_symm (μ := μ) (ν := muM μ n n) mT
  have e1 : ∀ s, muM μ n n (Prod.mk s ⁻¹' T) = B.indicator (fun _ => muM μ n n (RayDomainDetLe v n t c)) s := by
    intro s
    by_cases hs : s ∈ B
    · rw [Set.indicator_of_mem hs, ← measure_preimage_add (muM μ n n) (s • E1 v i0) (RayDomainDetLe v n t c)]
      congr 1
      ext x
      exact ⟨fun h => h.2, fun h => ⟨hs, h⟩⟩
    · rw [Set.indicator_of_notMem hs]
      have : Prod.mk s ⁻¹' T = ∅ := Set.eq_empty_of_forall_notMem fun x h => hs h.1
      rw [this, measure_empty]
  have e2 : ∀ x, μ ((fun s => (s, x)) ⁻¹' T) = (RayDomain v n t).indicator (fun _ => ENNReal.ofReal ‖c‖ * μ B) x := by
    intro x
    by_cases hx : x ∈ RayDomain v n t
    · rw [Set.indicator_of_mem hx, ← ball_c lcF μ hc ((of x).det / (kap i0 x).det)]
      have hd := kap_det Bs ht h0 hx
      have hd0 : (kap i0 x).det ≠ 0 := fun h => by rw [h, norm_zero] at hd; exact zero_ne_one hd
      have hn : ∀ s : v.adicCompletion k, ‖(of (s • E1 v i0 + x)).det‖ = ‖s + (of x).det / (kap i0 x).det‖ := fun s => by
        rw [det_add, show (of x).det + s * (kap i0 x).det = (s + (of x).det / (kap i0 x).det) * (kap i0 x).det by field_simp; ring,
          norm_mul, hd, mul_one]
      congr 1
      ext s
      constructor
      · intro h; have := h.2.2; rwa [hn] at this
      · intro h
        have hs : ‖s‖ ≤ 1 := by
          have h3 := norm_add_le_max_adic Bs (s + (of x).det / (kap i0 x).det) (-((of x).det / (kap i0 x).det))
          rw [add_neg_cancel_right, norm_neg, norm_div, hd, div_one] at h3
          exact h3.trans (max_le (le_trans h hc1) (det_int Bs _ (int_of Bs ht hx)))
        exact ⟨hs, smul_E1_add_mem_Om Bs h0 hx hs, by rw [hn]; exact h⟩
    · rw [Set.indicator_of_notMem hx]
      have : (fun s => (s, x)) ⁻¹' T = ∅ := Set.eq_empty_of_forall_notMem fun s h => hx (mem_Om_of_smul_E1_add_mem Bs h0 h.1 h.2.1)
      rw [this, measure_empty]
  simp only [e1] at h1
  simp only [e2] at h2
  rw [lintegral_indicator_const mB] at h1
  rw [lintegral_indicator_const (isClosed_rayDomain t).measurableSet] at h2
  have h3 := h1.symm.trans h2
  have hv := GeneralLinearForms.Proofs₂.IwahoriCoefficientInvariance.ball_vol lcF μ
  rw [mul_right_comm] at h3
  exact (ENNReal.mul_left_inj hv.2 hv.1).1 h3

end GeneralLinearForms.Proofs₂.RayIntegralEvaluation
