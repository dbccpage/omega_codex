import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.Triangular.DeterminantNearOne

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankinSelbergTriangular
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.RankinSelbergIntegrals

theorem inf_eps (k : Type) [Field k] [NumberField k] (m : ℕ) : ∃ ε : ℝ, 0 < ε ∧
    ∀ Y : Matrix (Fin m) (Fin m) (EE k), ‖Y - 1‖ ≤ ε → ‖Y.det - 1‖ < 1 := by
  have hc : ContinuousAt (fun Y : Matrix (Fin m) (Fin m) (EE k) => Y.det) 1 :=
    (continuous_id.matrix_det).continuousAt
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 hc 1 one_pos
  refine ⟨δ / 2, by positivity, fun Y hY => ?_⟩
  have := h (x := Y) (by rw [dist_eq_norm]; linarith)
  rwa [dist_eq_norm, Matrix.det_one] at this

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.AllIdeleLogNormProperties → AdelicAnalysis.St_pow → St_tri := by
  intro hbas hcmp hln hpow k _ _ m
  obtain ⟨ε, hε, hdet⟩ := inf_eps k m
  refine ⟨ε, hε, fun r χ hr hχ => ?_⟩
  have hx : ∀ a, χ a ^ r = 1 := fun a => by
    have := congrArg (fun f : (Ad k)ˣ →* ℂ => f a) hχ; simpa using this
  refine ⟨fun x => ?_, fun S M y hM hy => ?_⟩
  · have hz := (hln k).zr'.2
    have h0 : zr k 0 = 1 := by
      have := hz 0 0; rw [add_zero] at this; simpa using this
    have hn : ∀ (n : ℕ) (t : ℝ), zr k (n * t) = zr k t ^ n := by
      intro n t; induction n with
      | zero => simp only [Nat.cast_zero, zero_mul, pow_zero]; exact h0
      | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, hz, ih, pow_succ]
    have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
    have : zr k x = zr k (x / r) ^ r := by rw [← hn]; congr 1; field_simp
    rw [this, map_pow, hx]
  · obtain ⟨hinf, hAt, hv⟩ := hy
    have hpi : pinf (GeneralLinearGroup.det y).val = ((glInfiniteComponent y).val).det := by
      simp [glInfiniteComponent, RingHom.map_det]
    have hpv : ∀ v, pv v (GeneralLinearGroup.det y).val = ((gv v y).val).det := by
      intro v; simp [gv, RingHom.map_det]
    have hall : ∀ v, pv v (GeneralLinearGroup.det y).val = 1 ∨
        ‖pv v (GeneralLinearGroup.det y).val - 1‖ < ‖(r : v.adicCompletion k)‖ ^ 2 := by
      intro v
      by_cases hvS : v ∈ S
      · right
        rw [hpv]
        refine lt_of_le_of_lt (det_sub_one_le (fun a b => (((hbas k).nrm v a).2.2 b).2) _ (norm_nonneg _) ?_ (hv v).2)
          (hM v hvS)
        exact fun a b => (((hcmp k m).ko v _).1 (hv v).1 a b).1
      · left; rw [hpv, hAt v (by simpa using hvS)]; simp
    obtain ⟨b, hb⟩ := (hpow k) r hr (GeneralLinearGroup.det y) (by rw [hpi]; exact hdet _ hinf) hall
    rw [hb, map_pow, hx]

end GeneralLinearForms.Proofs₂.RankinSelbergTriangular
