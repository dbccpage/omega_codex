import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.Decay.AbelianUnipotent

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.EigenvectorDecay
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k] {n : ℕ} {ι : Type}

theorem nrm_le {E : Type} [NormedRing E] {A : Matrix (Fin n) (Fin n) E} {C : ℝ} (C0 : 0 ≤ C) (h : ∀ a b, ‖A a b‖ ≤ C) : ‖A‖ ≤ n * C := by
  lift C to NNReal using C0
  rw [linfty_opNorm_def]
  exact_mod_cast Finset.sup_le fun a _ => (Finset.sum_le_card_nsmul _ _ C fun b _ => h a b).trans_eq (by simp)

theorem inf_part (p : Pos n ι) (B : GL (Fin n) (EE k)) (t : Fin n → (EE k)ˣ) (s : Fin n → ℝ)
    (ht : ∀ i, (t i).val = algebraMap ℝ _ (Real.exp (s i))) (z : ι → EE k) (R e : ℝ) (R0 : 0 ≤ R) (e0 : 0 ≤ e) (hz : ∀ i, ‖z i‖ ≤ R)
    (he : ∀ i, Real.exp (s (p.c i) - s (p.r i)) ≤ e) :
    ‖((dg t * B)⁻¹ * V p z * (dg t * B)).val - 1‖ ≤ ‖B.inv‖ * (n * (e * R)) * ‖B.val‖ := by
  have e1 : (dg t * B)⁻¹ * V p z * (dg t * B) = B⁻¹ * ((dg t)⁻¹ * V p z * dg t) * B := by group
  rw [e1, diagonal_conj_abelianUnipotent, V_conj]
  have hti : ∀ i, ((t i)⁻¹ : (EE k)ˣ).val = algebraMap ℝ _ (Real.exp (-s i)) := fun i => by
    rw [← mul_one ((t i)⁻¹ : (EE k)ˣ).val, ← map_one (algebraMap ℝ (EE k)), ← Real.exp_zero, ← add_neg_cancel (s i), Real.exp_add,
      map_mul, ← ht, ← mul_assoc, Units.inv_mul, one_mul]
  refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)))
    (norm_nonneg _))
  refine nrm_le (mul_nonneg e0 R0) fun a b => ?_
  rcases E_entry (R := EE k) p a b with ⟨i, -, -, h⟩ | h
  · rw [h, hti, ht, mul_right_comm, ← map_mul, ← Real.exp_add, ← Algebra.smul_def, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul ?_ (hz i) (norm_nonneg _) e0
    rw [neg_add_eq_sub]; exact he i
  · rw [h, norm_zero]; exact mul_nonneg e0 R0

theorem fin_part (hc : St_cmp) (hb : St_bas) (Ω : Set (G k n)) (hΩ : IsCompact Ω) (M : (Ad k)ˣ) :
    ∃ Q : ℕ, Q ≠ 0 ∧ ∀ (ι : Type) (p : Pos n ι) (x : ι → Ad k), (∀ i, IsIntegralAdele₂ (x i)) → ∀ w ∈ Ω, ∀ v,
      gv v (w⁻¹ * V p (fun i => (Q : Ad k) * x i) * w) ∈ KO v n ∧
      ∀ a b, ‖((gv v (w⁻¹ * V p (fun i => (Q : Ad k) * x i) * w)).val - 1) a b‖ ≤ ‖pv v M.val‖ := by
  have hW := (hc k n).opn 1 M one_pos
  have hcont : Continuous fun q : G k n × G k n => q.1⁻¹ * q.2 * q.1 := by fun_prop
  obtain ⟨u, v, -, hv, hu, h1, huv⟩ := generalized_tube_lemma hΩ (isCompact_singleton (x := (1 : G k n)))
    ((isOpen_interior (s := {y : G k n | Near Set.univ 1 M y})).preimage hcont) (by
      rintro ⟨w, y⟩ ⟨-, hy⟩
      rw [Set.mem_singleton_iff] at hy
      show w⁻¹ * y * w ∈ interior _
      have hy' : y = 1 := hy
      rw [hy']; simpa using mem_interior_iff_mem_nhds.2 hW)
  obtain ⟨ε, M', ε0, hM', hN⟩ := (hc k n).nhd' v (hv.mem_nhds (h1 rfl))
  obtain ⟨Q, Q0, hQ⟩ := (hb k).den (M'⁻¹ : (Ad k)ˣ).val
  refine ⟨Q, Q0, fun ι p x hx w hw => ?_⟩
  set U := V p (fun i => (Q : Ad k) * x i) with hU
  have hent : ∀ v' i, ‖pv v' ((Q : Ad k) * x i)‖ ≤ ‖pv v' M'.val‖ := fun v' i => by
    have h2 := hQ v'
    have h3 : pv v' (Q : Ad k) = pv v' ((Q : Ad k) * (M'⁻¹ : (Ad k)ˣ).val) * pv v' M'.val := by
      rw [← map_mul, mul_assoc, Units.inv_mul, mul_one]
    rw [map_mul, h3, norm_mul, norm_mul]
    calc _ ≤ 1 * ‖pv v' M'.val‖ * 1 := by gcongr; exact hx i v'
      _ = _ := by ring
  have hnear : Near Set.univ ε M' ((jE (glInfiniteComponent U))⁻¹ * U) := by
    refine ⟨?_, fun v hv => absurd trivial hv, fun v' => ?_⟩
    · rw [map_mul, map_inv, ((hc k n).jE _).1, inv_mul_cancel]; simpa using ε0.le
    have e : gv v' ((jE (glInfiniteComponent U))⁻¹ * U) = V p (pv v' ∘ fun i => (Q : Ad k) * x i) := by
      rw [map_mul, map_inv, ((hc k n).jE _).2 v', inv_one, one_mul, hU]; exact V_map _ _ _
    rw [e]
    have hE : ∀ a b, ‖E p (pv v' ∘ fun i => (Q : Ad k) * x i) a b‖ ≤ ‖pv v' M'.val‖ := fun a b => by
      rcases E_entry (R := v'.adicCompletion k) p a b with ⟨i, -, -, h⟩ | h
      · rw [h]; exact hent v' i
      · rw [h, norm_zero]; exact norm_nonneg _
    have h1 : ∀ a b : Fin n, ‖(1 : Matrix (Fin n) (Fin n) (v'.adicCompletion k)) a b‖ ≤ 1 := fun a b => by
      rw [one_apply]; split_ifs <;> simp
    refine ⟨((hc k n).ko v' _).2 fun a b => ⟨?_, ?_⟩, fun a b => ?_⟩
    · show ‖(1 + E p _ : Matrix (Fin n) (Fin n) (v'.adicCompletion k)) a b‖ ≤ 1
      rw [Matrix.add_apply]
      exact ((((hb k).nrm v' _).2.2 _).2).trans (max_le (h1 a b) ((hE a b).trans (hM'.2.1 v')))
    · show ‖(1 - E p _ : Matrix (Fin n) (Fin n) (v'.adicCompletion k)) a b‖ ≤ 1
      rw [Matrix.sub_apply, sub_eq_add_neg]
      exact ((((hb k).nrm v' _).2.2 _).2).trans (max_le (h1 a b) (by rw [norm_neg]; exact (hE a b).trans (hM'.2.1 v')))
    · show ‖((1 + E p _) - 1 : Matrix (Fin n) (Fin n) (v'.adicCompletion k)) a b‖ ≤ _
      rw [add_sub_cancel_left]; exact hE a b
  have := interior_subset (huv (Set.mk_mem_prod (hu hw) (hN _ hnear)))
  intro v'
  have e : gv v' (w⁻¹ * ((jE (glInfiniteComponent U))⁻¹ * U) * w) = gv v' (w⁻¹ * U * w) := by
    simp only [map_mul, map_inv, ((hc k n).jE _).2 v', inv_one, one_mul]
  have h4 := this.2.2 v'
  rw [e] at h4
  exact h4

end GeneralLinearForms.Proofs₂.EigenvectorDecay
