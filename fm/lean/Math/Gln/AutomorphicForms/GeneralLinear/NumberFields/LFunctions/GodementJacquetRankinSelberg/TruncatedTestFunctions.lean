import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquetRankinSelberg.Lemmas

open Matrix MeasureTheory Filter
open scoped Classical Topology

noncomputable section
namespace WeightedShifting.IndependentRowsCuts
variable {F : Type} [NormedField F] {n : ℕ}

theorem ball_eventually {X : Type} [NormedAddCommGroup X] [IsUltrametricDist X] (x y : X) {ε : ℝ} (h : 0 < ε) :
    ∀ᶠ z in 𝓝 x, (‖z - y‖ ≤ ε ↔ ‖x - y‖ ≤ ε) := by
  filter_upwards [Metric.closedBall_mem_nhds x h] with z hz
  simp only [← dist_eq_norm]
  have hz' : dist z x ≤ ε := hz
  exact ⟨fun a => (IsUltrametricDist.dist_triangle_max x z y).trans (max_le (by rwa [dist_comm]) a),
    fun a => (IsUltrametricDist.dist_triangle_max z x y).trans (max_le hz' a)⟩

theorem near_ne {Φ : Mx n F → ℂ} {i : ℕ} {x y : Mx n F} {ε : ℝ} (h : near i y ε Φ x ≠ 0) :
    Φ x ≠ 0 ∧ ∀ k : Fin n, i ≤ k.val → ‖x k - y k‖ ≤ ε := by
  unfold near at h
  split_ifs at h with h'
  exacts [⟨h, h'⟩, (h rfl).elim]

theorem near_test [IsUltrametricDist F] {Φ : Mx n F → ℂ} (H : IsTest Φ) (i : ℕ) (y : Mx n F) {ε : ℝ} (h : 0 < ε) : IsTest (near i y ε Φ) := by
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_, H.2.mono fun x hx => (near_ne hx).1⟩
  filter_upwards [H.1.eventually_eq x, eventually_all.2 fun k => (continuous_apply k).continuousAt.eventually (ball_eventually (x k) (y k) h)] with z h1 h2
  simp only [near, h1, h2]

def consEquiv (X : Type) [MeasurableSpace X] (m : ℕ) : X × (Fin m → X) ≃ᵐ (Fin (m + 1) → X) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => X) 0).symm
theorem consEquiv_apply {X : Type} [MeasurableSpace X] {m : ℕ} (p : X × (Fin m → X)) : consEquiv X m p = Fin.cons p.1 p.2 := by
  simp [consEquiv, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, Fin.consEquiv]
theorem cons_split {X : Type} [MeasurableSpace X] {m : ℕ} (ν : Measure X) [SigmaFinite ν] {f : (Fin (m + 1) → X) → ℂ} (h : Integrable f (Measure.pi fun _ => ν)) :
    Integrable (fun p : X × (Fin m → X) => f (Fin.cons p.1 p.2)) (ν.prod (Measure.pi fun _ => ν)) ∧
      ∫ x, f x ∂(Measure.pi fun _ => ν) = ∫ p : X × (Fin m → X), f (Fin.cons p.1 p.2) ∂(ν.prod (Measure.pi fun _ => ν)) := by
  have e : MeasurePreserving (consEquiv X m) (ν.prod (Measure.pi fun _ => ν)) (Measure.pi fun _ => ν) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => ν) 0).symm
  simp only [← consEquiv_apply]
  exact ⟨e.integrable_comp_of_integrable h, (e.integral_comp' f).symm⟩

end WeightedShifting.IndependentRowsCuts
