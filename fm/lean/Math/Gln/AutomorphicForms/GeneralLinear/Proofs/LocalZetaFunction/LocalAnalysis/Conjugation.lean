import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.LocalAnalysis.ConjugationMeasurePreserving
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.Stability.DeterminantBound
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.LocalAnalysis.Balls
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.InductiveStep.Truncation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalConjugationBounds
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.Proofs₂.EisensteinSectionLevel (eb eb.mul eb.mono)

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem nb {x : Mx n (v.adicCompletion k)} {R : ℝ} (R0 : 0 ≤ R) : ‖x‖ ≤ R ↔ eb (of x) R := by
  rw [pi_norm_le_iff_of_nonneg R0]
  exact forall_congr' fun a => pi_norm_le_iff_of_nonneg R0

theorem ent (g : GL (Fin n) (v.adicCompletion k)) : ∃ A : ℝ, 0 ≤ A ∧ eb g.val A :=
  ⟨‖(of.symm g.val : Mx n (v.adicCompletion k))‖, norm_nonneg _, (nb (norm_nonneg _)).1 le_rfl⟩

theorem big [ProperSpace (v.adicCompletion k)] (C : AdelicGLComponentProperties k n) (h : GL (Fin n) (v.adicCompletion k)) {t' : v.adicCompletion k} {ρ R a b : ℝ} (ht' : t' ≠ 0)
    (hc : ∀ κ ∈ PrincipalCongruenceSubgroup₉ v n t', h⁻¹ * κ * h ∈ KO v n) (a0 : 0 ≤ a) (b0 : 0 ≤ b) (ha : eb h⁻¹.val a) (hb : eb h.val b) (R0 : 0 ≤ R) (ρ0 : 0 < ρ)
    (hR : a * (ρ / ‖t'‖) * b ≤ R) : Big t' ρ {x : Mx n (v.adicCompletion k) | ‖T h x‖ ≤ R} := by
  have tp : 0 < ‖t'‖ := norm_pos_iff.2 ht'
  refine ⟨(isClosed_le (T_cont h).norm continuous_const).measurableSet, ?_, fun x hx κ hκ => ?_, fun x hx => ?_⟩
  · refine (Metric.isBounded_closedBall (x := (0 : Mx n (v.adicCompletion k))) (r := b * R * a)).subset fun x hx => ?_
    rw [mem_closedBall_zero_iff, nb (by positivity)]
    have h1 : eb (of (T h x)) R := (nb R0).1 hx
    have h2 := of_T h⁻¹ (T h x)
    rw [T_T, inv_inv] at h2
    rw [h2]
    exact eb.mul (by positivity) a0 (eb.mul b0 R0 hb h1) ha
  · have h1 : eb (of (T h x)) R := (nb R0).1 hx
    have e : of (T h (of.symm (of x * κ.val))) = of (T h x) * (h⁻¹ * κ * h).val := by
      rw [of_T, of_T]
      show h⁻¹.val * (of x * κ.val) * h.val = _
      calc h⁻¹.val * (of x * κ.val) * h.val = h⁻¹.val * of x * 1 * κ.val * h.val := by simp only [Matrix.mul_assoc, Matrix.one_mul]
        _ = h⁻¹.val * of x * (h * h⁻¹ : GL (Fin n) (v.adicCompletion k)).val * κ.val * h.val := by rw [mul_inv_cancel]; rfl
        _ = _ := by simp only [Units.val_mul, Matrix.mul_assoc]
    show ‖T h (of.symm (of x * κ.val))‖ ≤ R
    rw [nb R0, e]
    have := eb.mul R0 zero_le_one h1 (fun p q => (((C.ko v _).1 (hc κ hκ)) p q).1)
    rwa [mul_one] at this
  · show ‖T h x‖ ≤ R
    have hx' : ‖x‖ ≤ ρ / ‖t'‖ := by rw [le_div_iff₀' tp]; exact hx
    have r0 : 0 ≤ ρ / ‖t'‖ := by positivity
    rw [nb R0, of_T]
    exact (eb.mul (by positivity) b0 (eb.mul a0 r0 ha ((nb r0).1 hx')) hb).mono hR

theorem main : AdelicAnalysis.St_bas → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → St_stab → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.ZetaIntegrandIntegrable → St_conj := by
  intro bas lcF2 lin stab cmp q1 lcF zi k _ _ v n μ _ H _ j Φ χ ρ t C h hχ ht hL hC
  have : ProperSpace (v.adicCompletion k) := (lcF k v).1
  obtain ⟨ϖ, hϖ⟩ := GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_loc.unif_ex v
  obtain ⟨t', t'0, t'1, _, hcj⟩ := GeneralLinearForms.Proofs₂.GammaInductiveStep.conj_kl' (bas k) hϖ h ht
  have tp : 0 < ‖t'‖ := norm_pos_iff.2 t'0
  obtain ⟨a, a0, ha⟩ := ent h⁻¹
  obtain ⟨b, b0, hb⟩ := ent h
  have ball := GeneralLinearForms.Proofs₂.LocalFieldBalls.main bas cmp q1 lcF lcF2 lin zi
  filter_upwards [eventually_ge_atTop (max 1 (max (ρ / ‖t'‖) (a * (ρ / ‖t'‖) * b)))] with R hR e g
  have R1 : 1 ≤ R := (le_max_left _ _).trans hR
  have R2 : ρ / ‖t'‖ ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hR
  have R3 : a * (ρ / ‖t'‖) * b ≤ R := ((le_max_right _ _).trans (le_max_right _ _)).trans hR
  have b1 := ((ball k v n χ ρ t' R hχ t'1.le (by linarith)).2.1) ((div_le_iff₀' tp).1 R2)
  have b2 := big (cmp k n) h t'0 (fun κ hκ => (hcj κ hκ).1) a0 b0 ha hb (by linarith) hχ.pos R3
  have hL' : HasLevelAlong v j t' (fun g => Φ (g * j h)) := fun κ hκ g => by
    show Φ (g * j κ * j h) = Φ (g * j h)
    have e : g * j κ * j h = g * j h * j (h⁻¹ * κ * h) := by simp [map_mul, mul_assoc]
    rw [e]; exact hL _ (hcj κ hκ) _
  set β : Mx n (v.adicCompletion k) → ℂ := fun x => if Valued.v (of x).det = WithZero.exp (-e) then 1 else 0 with hβ
  have hcut : ∀ Λ : Set (Mx n (v.adicCompletion k)), restrictToDetValuation e (TruncatedTraceCharacter χ Λ) = fun x => TruncatedTraceCharacter χ Λ x * β x := fun Λ => by
    funext x; simp only [restrictToDetValuation, hβ]; split_ifs <;> simp
  have hmeas : Measurable β := by
    have hset : {x : Mx n (v.adicCompletion k) | Valued.v (of x).det = WithZero.exp (-e)} = (fun x : Mx n (v.adicCompletion k) => ‖(of x).det‖) ⁻¹' {q v ^ (-e)} := by
      ext x; exact ((bas k).nrm v _).2.1 e
    have hc : Continuous fun x : Mx n (v.adicCompletion k) => ‖(of x).det‖ := (Continuous.matrix_det continuous_id).norm
    refine Measurable.ite ?_ measurable_const measurable_const
    rw [hset]
    exact hc.measurable (measurableSet_singleton _)
  have s1 : LocalMatrixIntegral μ j (restrictToDetValuation e (TruncatedTraceCharacter χ {x | ‖x‖ ≤ R})) (fun g => Φ (g * j h)) g = LocalMatrixIntegral μ j (restrictToDetValuation e (TruncatedTraceCharacter χ {x | ‖T h x‖ ≤ R})) (fun g => Φ (g * j h)) g := by
    rw [hcut, hcut]
    refine stab k v n μ H j _ χ ρ t' _ _ C hχ t'0 t'1 hL' (fun _ => hC _) b1 b2 β ⟨1, fun x => ?_⟩ hmeas (fun x κ hκ => ?_) g
    · simp only [hβ]; split_ifs <;> simp
    · simp only [hβ]
      have : (of (of.symm (of x * κ.val))).det = (of x).det * κ.val.det := by rw [← Matrix.det_mul]; rfl
      rw [this, map_mul, GeneralLinearForms.Proofs₂.StabilityDeterminantBound.valued_det_eq_one_of_integral_unit v κ hκ.1, mul_one]
  rw [s1]
  have L := (lin _ μ _ _ (lcF2 k v μ inferInstance)).2 n n
  unfold LocalMatrixIntegral
  rw [← (T_mp μ L.2.2.1 L.2.2.2 h).integral_comp (ConjugationHomeomorph h).measurableEmbedding fun x => ex0 (fun y => Φ (g * j h * j y)) x * restrictToDetValuation e (TruncatedTraceCharacter χ {x | ‖x‖ ≤ R}) x]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  show _ = ex0 (fun y => Φ (g * j h * j y)) (T h x) * restrictToDetValuation e (TruncatedTraceCharacter χ {x | ‖x‖ ≤ R}) (T h x)
  rw [extendByZero_conjugation]
  have e1 : (fun y => Φ (g * j h * j (h⁻¹ * y * h))) = fun y => Φ (g * j y * j h) := funext fun y => by simp [map_mul, mul_assoc]
  rw [e1]
  simp only [restrictToDetValuation, TruncatedTraceCharacter, det_T, tr_T, Set.mem_setOf_eq]

end GeneralLinearForms.Proofs₂.LocalConjugationBounds
