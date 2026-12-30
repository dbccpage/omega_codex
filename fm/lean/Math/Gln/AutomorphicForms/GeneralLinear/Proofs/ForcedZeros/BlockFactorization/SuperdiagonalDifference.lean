import Gln.AutomorphicForms.GeneralLinear.Proofs.ForcedZeros.BlockFactorization.MirabolicDecomposition

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ForcedZeroBlockFactorization
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.WhittakerRays GeneralLinearForms.ForcedZeros

variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

theorem norm_sum_le_ultrametric₂ {v : Pl k} {ι : Type} (s : Finset ι) (f : ι → v.adicCompletion k) (C : ℝ) (hC : 0 ≤ C) (h : ∀ i ∈ s, ‖f i‖ ≤ C) : ‖∑ i ∈ s, f i‖ ≤ C :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC h

theorem norm_superdiagonal_sub_le (hc : AdelicGLComponentProperties k n) (v : Pl k) (Mt : MatApi (v.adicCompletion k) n) (h : m ≤ n) (Mb : (Ad k)ˣ)
    (x : GL (Fin m) (v.adicCompletion k)) (b η : GL (Fin n) (v.adicCompletion k)) (b' η' : GL (Fin m) (v.adicCompletion k))
    (hb1 : IsUnipotentFromRow 1 b) (hη : InPrincipalCongruenceSubgroup₂ v Mb η) (he : up h x = b * η) (hx : x = b' * η') (hb' : b'.val = sb h b.val) (hη' : η'.val = sb h η.val)
    (h00 : ∀ i : Fin n, i.val = 0 → ‖b.val i i‖ ≤ 1) : ‖sup 0 b - sup 0 b'‖ ≤ ‖pv v Mb.val‖ := by
  have hρ0 : 0 ≤ ‖pv v Mb.val‖ := norm_nonneg _
  have hηi : InPrincipalCongruenceSubgroup₂ v Mb η⁻¹ := congruenceSubgroup_inv hc hη
  have offd : ∀ l c : Fin n, l ≠ c → ‖(η⁻¹).val l c‖ ≤ ‖pv v Mb.val‖ := fun l c hlc => by
    have := hηi.2 l c
    rwa [Matrix.sub_apply, one_apply_ne hlc, sub_zero] at this
  have xint : ∀ a : Fin m, a.val + 1 = m → ∀ l, ‖x.val a l‖ ≤ 1 := fun a ha l => by
    rw [hx, Units.val_mul, mul_apply]
    refine norm_sum_le_ultrametric₂ _ _ 1 zero_le_one fun r _ => ?_
    rw [norm_mul, hb', hη']
    refine mul_le_one₀ ?_ (norm_nonneg _) ((hc.ko v η).1 hη.1 _ _).1
    simp only [sb, submatrix_apply]
    by_cases ha1 : 1 ≤ a.val
    · rw [hb1 _ _ (by simpa using ha1) (by rw [Fin.le_def]; simp; have := r.2; omega)]
      split_ifs <;> simp
    · have hr : r = a := Fin.ext (by have := r.2; omega)
      rw [hr]; exact h00 _ (by simp; omega)
  have hbe : b = up h x * η⁻¹ := by rw [he, mul_inv_cancel_right]
  have key : ∀ a c : Fin n, a.val + 1 = c.val → m ≤ c.val → ‖b.val a c‖ ≤ ‖pv v Mb.val‖ := fun a c hac hc' => by
    rw [hbe, Units.val_mul, mul_apply]
    refine norm_sum_le_ultrametric₂ _ _ _ hρ0 fun l _ => ?_
    by_cases ha : m ≤ a.val
    · rw [up_row Mt h x a l ha]
      split_ifs with e
      · rw [one_mul, ← e]; exact offd a c (fun e' => by rw [e'] at hac; omega)
      · rw [zero_mul, norm_zero]; exact hρ0
    · rw [(Mt.up m h x).2.2.2.2 a l]
      split_ifs with e1 e2
      · rw [norm_mul]
        calc _ ≤ 1 * ‖pv v Mb.val‖ := mul_le_mul (xint ⟨a, e1.1⟩ (by show a.val + 1 = m; omega) _) (offd l c fun e' => by rw [e'] at e1; omega) (norm_nonneg _) zero_le_one
          _ = _ := one_mul _
      · exact absurd ⟨by omega, by rw [← e2]; omega⟩ e1
      · rw [zero_mul, norm_zero]; exact hρ0
  have split : sup 0 b = sup 0 b' + ∑ a : Fin n, ∑ c : Fin n, if a.val + 1 = c.val ∧ m ≤ c.val then b.val a c else 0 := by
    have e1 : sup 0 b' = ∑ a : Fin n, ∑ c : Fin n, if a.val + 1 = c.val ∧ c.val < m then b.val a c else 0 := by
      rw [sum_low h (fun a : Fin n => ∑ c : Fin n, if a.val + 1 = c.val ∧ c.val < m then b.val a c else 0) fun a ha => Finset.sum_eq_zero fun c _ => if_neg (fun e => by omega)]
      unfold sup
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [sum_low h (fun c : Fin n => if (Fin.castLE h a).val + 1 = c.val ∧ c.val < m then b.val (Fin.castLE h a) c else 0) fun c hc' => if_neg (fun e => by omega)]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hc2 := c.2
      rw [hb']
      simp only [sb, submatrix_apply, Fin.val_castLE]
      by_cases hh : a.val + 1 = c.val
      · rw [if_pos ⟨Nat.zero_le _, hh⟩, if_pos ⟨hh, hc2⟩]
      · rw [if_neg (fun e => hh e.2), if_neg (fun e => hh e.1)]
    rw [e1, ← Finset.sum_add_distrib]
    unfold sup
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hh : a.val + 1 = c.val
    · by_cases hcm : c.val < m
      · rw [if_pos ⟨Nat.zero_le _, hh⟩, if_pos ⟨hh, hcm⟩, if_neg (by omega), add_zero]
      · rw [if_pos ⟨Nat.zero_le _, hh⟩, if_neg (fun e => hcm e.2), if_pos ⟨hh, by omega⟩, zero_add]
    · rw [if_neg (fun e => hh e.2), if_neg (fun e => hh e.1), if_neg (fun e => hh e.1), add_zero]
  rw [split, add_sub_cancel_left]
  refine norm_sum_le_ultrametric₂ _ _ _ hρ0 fun a _ => norm_sum_le_ultrametric₂ _ _ _ hρ0 fun c _ => ?_
  split_ifs with e
  · exact key a c e.1 e.2
  · rw [norm_zero]; exact hρ0

end GeneralLinearForms.Proofs₂.ForcedZeroBlockFactorization
