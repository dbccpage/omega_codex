import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.LocalZetaOperator.LocalConstancy

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalZetaFiniteSum
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.Proofs₂.GodementJacquetDualZetaIntegral (ball_kl norm_matrix_le_iff_entries)
open GeneralLinearForms.Proofs₂.SupportCuttingStep (add_bd sub_bd)
open GeneralLinearForms.Proofs₂.DeepTwistGaussSums (unit_near det_near nrm_one)

variable {k : Type} [Field k] [NumberField k] {n : ℕ} {v : Pl k}

def Lam (v : Pl k) (n : ℕ) (δ : ℝ) (δ0 : 0 ≤ δ) : AddSubgroup (Mx n (v.adicCompletion k)) where
  carrier := {w | ‖w‖ ≤ δ}
  zero_mem' := by show ‖(0 : Mx n (v.adicCompletion k))‖ ≤ δ; rw [norm_zero]; exact δ0
  add_mem' := fun {a b} ha hb => by
    show ‖a + b‖ ≤ δ
    rw [norm_matrix_le_iff_entries _ _ δ0]
    exact fun i j => add_bd _ _ _ ((norm_matrix_le_iff_entries _ _ δ0).1 ha i j) ((norm_matrix_le_iff_entries _ _ δ0).1 hb i j)
  neg_mem' := fun {a} ha => by show ‖-a‖ ≤ δ; rw [norm_neg]; exact ha

def un (x : Mx n (v.adicCompletion k)) : GL (Fin n) (v.adicCompletion k) := if h : IsUnit (of x) then h.unit else 1

theorem main : AdelicAnalysis.St_bas → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.ZetaIntegrandIntegrable → TruncatedOperatorFiniteSum := by
  intro hb _ _ _ hq hlc _ k _ _ v n μ _ t e t0 Ψ hΨ
  have : ProperSpace (v.adicCompletion k) := (hlc k v).1
  have fm : IsFiniteMeasureOnCompacts (muM μ n n) := by unfold muM; infer_instance
  obtain ⟨t', t0', ht', htt⟩ := small hb hq t t0
  obtain ⟨δ₀, R, hδ₀, hR, u1, u2⟩ := GeneralLinearForms.GodementJacquet.FinitePlaceLocalConstancy.uniform_local_constancy Ψ hΨ.1 hΨ.2
  have q0 : 0 < q v := by linarith [(hq k).1 v]
  have hρ : 0 < q v ^ (-e) := zpow_pos q0 _
  have c1 : 1 ≤ max R 1 := le_max_right _ _
  have cp : 0 < max R 1 ^ n := by positivity
  have tp : 0 < ‖t'‖ := norm_pos_iff.2 t0'
  obtain ⟨δ, hδ, d1, d2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < δ₀ ∧ (q v ^ (-e))⁻¹ * max R 1 ^ n * δ ≤ ‖t'‖ := by
    refine ⟨min (δ₀ / 2) (‖t'‖ * q v ^ (-e) / max R 1 ^ n), by positivity, (min_le_left _ _).trans_lt (by linarith), ?_⟩
    calc (q v ^ (-e))⁻¹ * max R 1 ^ n * min (δ₀ / 2) (‖t'‖ * q v ^ (-e) / max R 1 ^ n) ≤ (q v ^ (-e))⁻¹ * max R 1 ^ n * (‖t'‖ * q v ^ (-e) / max R 1 ^ n) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = ‖t'‖ := by field_simp
  have h1 : ∀ x w : Mx n (v.adicCompletion k), ‖w‖ ≤ δ → Ψ (x + w) = Ψ x := fun x w hw => u1 _ _ (by rw [add_sub_cancel_left]; exact hw.trans_lt d1)
  have h2 : ∀ x, Ψ x ≠ 0 → ‖x‖ ≤ max R 1 := fun x hx => (u2 x hx).trans (le_max_left _ _)
  obtain ⟨Q, c, hQ⟩ := decomp (muM μ n n) (Lam v n δ hδ.le) δ (max R 1) hδ (fun _ => Iff.rfl)
  refine ⟨∑ p ∈ Q.filter (fun p => ‖(of p.out).det‖ = q v ^ (-e)), Finsupp.single (un p.out) (c p * Ψ p.out), fun y hy => ?_, fun H _ j Φ hΦ g => ?_⟩
  · obtain ⟨p, hp, hy'⟩ := Finset.mem_biUnion.1 (Finsupp.support_finset_sum hy)
    have := Finset.mem_singleton.1 (Finsupp.support_single_subset hy')
    have hd := (Finset.mem_filter.1 hp).2
    rw [(((hb k).nrm v _).2.1 e), this]
    unfold un
    rw [dif_pos (unit_of _ hρ hd)]
    exact hd
  · unfold LocalMatrixIntegral
    rw [hQ _ (fun x w hw => ginv (hb k) t t' t0' ht' htt e q0 Ψ _ δ c1 hδ.le d2 h1 h2 j Φ hΦ g x w hw) fun x hx => h2 x fun h0 => hx (by rw [cut_eq (hb k), h0]; simp)]
    rw [← Finsupp.sum_finset_sum_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _), Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [cut_eq (hb k)]
    split_ifs with hd
    · rw [Finsupp.sum_single_index (zero_mul _)]
      unfold ex0 un
      rw [dif_pos (unit_of _ hρ hd), dif_pos (unit_of _ hρ hd)]
      ring
    · rw [mul_zero, mul_zero]

end GeneralLinearForms.Proofs₂.LocalZetaFiniteSum
