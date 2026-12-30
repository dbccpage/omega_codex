import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.UnramifiedPrincipalSeriesMap

open Complex Polynomial
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.SatakeRootMultiplicity
open GeneralLinearForms.IwahoriForms GeneralLinearForms.SatakeSystemBackground

theorem rootMultiplicity_C_mul_X_sub_C (u r t : ℂ) (hu : u ≠ 0) : rootMultiplicity t (C u * (X - C r)) = if t = r then 1 else 0 := by
  rw [rootMultiplicity_mul (mul_ne_zero (C_ne_zero.2 hu) (X_sub_C_ne_zero r)), rootMultiplicity_C, zero_add, rootMultiplicity_X_sub_C]
theorem rootMultiplicity_list_prod (t : ℂ) (f : ℂ → ℂ[X]) (l : List ℂ) : (∀ w ∈ l, f w ≠ 0) → (l.map f).prod ≠ 0 ∧ rootMultiplicity t (l.map f).prod = (l.map fun w => rootMultiplicity t (f w)).sum := by
  induction l with
  | nil => intro _; simp
  | cons w l ih =>
    intro h
    obtain ⟨h1, h2⟩ := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hw := h w List.mem_cons_self
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact ⟨mul_ne_zero hw h1, by rw [rootMultiplicity_mul (mul_ne_zero hw h1), h2]⟩
theorem sum_map_ite_eq_count (z : ℂ) (l : List ℂ) : (l.map fun w => if w = z then 1 else 0).sum = l.count z := by
  induction l with
  | nil => simp
  | cons w l ih => simp only [List.map_cons, List.sum_cons, ih, List.count_cons, beq_iff_eq]; ring

theorem main : RationalProductRootMultiplicity := by
  intro P Q α C₀ a q₀ σ hq hP hQ hC h0 H z hz
  have hq0 : (0 : ℝ) < q₀ := by linarith
  have hqc : (q₀ : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  have hα : ∀ w ∈ α, w ≠ 0 := fun w hw h => h0 (h ▸ hw)
  set fA : ℂ → ℂ[X] := fun w => C (-w) * (X - C w⁻¹) with hfA
  set fB : ℂ → ℂ[X] := fun w => C (q₀ * w) * (X - C (q₀ * w)⁻¹) with hfB
  set fD : ℂ → ℂ[X] := fun w => C (q₀ * w) * (X - C 0) with hfD
  have nA : ∀ w ∈ α, fA w ≠ 0 := fun w hw => mul_ne_zero (C_ne_zero.2 (neg_ne_zero.2 (hα w hw))) (X_sub_C_ne_zero _)
  have nB : ∀ w ∈ α, fB w ≠ 0 := fun w hw => mul_ne_zero (C_ne_zero.2 (mul_ne_zero hqc (hα w hw))) (X_sub_C_ne_zero _)
  have nD : ∀ w ∈ α, fD w ≠ 0 := fun w hw => mul_ne_zero (C_ne_zero.2 (mul_ne_zero hqc (hα w hw))) (X_sub_C_ne_zero _)
  have key : P * (α.map fA).prod * (α.map fD).prod * X ^ (-a).toNat = C C₀ * X ^ a.toNat * (α.map fB).prod * Q := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (((q₀ ^ (-(σ + 1 + n)) : ℝ)) : ℂ)) ?_ ?_
    · intro n n' h
      have h1 : q₀ ^ (-(σ + 1 + (n : ℝ))) = q₀ ^ (-(σ + 1 + (n' : ℝ))) := Complex.ofReal_injective h
      have h2 : -(σ + 1 + (n : ℝ)) = -(σ + 1 + n') :=
        le_antisymm ((Real.rpow_le_rpow_left_iff hq).1 h1.le) ((Real.rpow_le_rpow_left_iff hq).1 h1.ge)
      have : (n : ℝ) = n' := by linarith
      exact_mod_cast this
    · intro n
      have hX : (((q₀ ^ (-(σ + 1 + n)) : ℝ)) : ℂ) = (q₀ : ℂ) ^ (-(((σ + 1 + n : ℝ)) : ℂ)) := by
        rw [Complex.ofReal_cpow hq0.le]; push_cast; rfl
      have hx0 : (((q₀ ^ (-(σ + 1 + n)) : ℝ)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos hq0 _).ne'
      have h1 := H (((σ + 1 + n : ℝ)) : ℂ) (by
        rw [Complex.ofReal_re]; have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
      rw [← hX] at h1
      generalize (((q₀ ^ (-(σ + 1 + n)) : ℝ)) : ℂ) = x at h1 hx0
      show eval x _ = eval x _
      simp only [eval_mul, eval_pow, eval_X, eval_C, Polynomial.eval_list_prod, List.map_map]
      have eA : (α.map (eval x ∘ fA)) = α.map fun w => 1 - w * x := List.map_congr_left fun w hw => by
        have := hα w hw
        simp only [Function.comp, hfA, eval_mul, eval_sub, eval_X, eval_C]; field_simp; ring
      have eBD : (α.map (eval x ∘ fB)).prod = (α.map fun w => 1 - (q₀ * w * x)⁻¹).prod * (α.map (eval x ∘ fD)).prod := by
        rw [← List.prod_map_mul]
        congr 1
        refine List.map_congr_left fun w hw => ?_
        have := hα w hw
        simp only [Function.comp, hfB, hfD, eval_mul, eval_sub, eval_X, eval_C]; field_simp; ring
      have ea : x ^ a * x ^ (-a).toNat = x ^ a.toNat := by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hx0]; congr 1; omega
      rw [eA, eBD, h1, ← ea]
      ring
  have ht : z⁻¹ ≠ 0 := inv_ne_zero hz
  have rX : ∀ k : ℕ, rootMultiplicity z⁻¹ ((X : ℂ[X]) ^ k) = 0 := fun k => rootMultiplicity_eq_zero (by simp only [IsRoot, eval_pow, eval_X]; exact pow_ne_zero _ ht)
  obtain ⟨zA, rA⟩ := rootMultiplicity_list_prod z⁻¹ fA α nA
  obtain ⟨zB, rB⟩ := rootMultiplicity_list_prod z⁻¹ fB α nB
  obtain ⟨zD, rD⟩ := rootMultiplicity_list_prod z⁻¹ fD α nD
  have hXk : ∀ k : ℕ, (X : ℂ[X]) ^ k ≠ 0 := fun k => pow_ne_zero _ X_ne_zero
  have h2 := congrArg (rootMultiplicity z⁻¹) key
  rw [rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero hP zA) zD) (hXk _)), rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hP zA) zD), rootMultiplicity_mul (mul_ne_zero hP zA),
    rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero.2 hC) (hXk _)) zB) hQ), rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (C_ne_zero.2 hC) (hXk _)) zB),
    rootMultiplicity_mul (mul_ne_zero (C_ne_zero.2 hC) (hXk _)), rootMultiplicity_C, rX, rX, rA, rB, rD] at h2
  have cA : (α.map fun w => rootMultiplicity z⁻¹ (fA w)) = α.map fun w => if w = z then 1 else 0 := List.map_congr_left fun w hw => by
    rw [hfA]; simp only []; rw [rootMultiplicity_C_mul_X_sub_C _ _ _ (neg_ne_zero.2 (hα w hw))]; simp only [inv_inj, eq_comm]
  have cB : (α.map fun w => rootMultiplicity z⁻¹ (fB w)) = α.map fun w => if w = z / q₀ then 1 else 0 := List.map_congr_left fun w hw => by
    rw [hfB]; simp only []; rw [rootMultiplicity_C_mul_X_sub_C _ _ _ (mul_ne_zero hqc (hα w hw))]
    congr 1
    rw [inv_inj, eq_div_iff hqc, mul_comm w]
    exact propext eq_comm
  have cD : (α.map fun w => rootMultiplicity z⁻¹ (fD w)) = α.map fun _ => 0 := List.map_congr_left fun w hw => by
    rw [hfD]; simp only []; rw [rootMultiplicity_C_mul_X_sub_C _ _ _ (mul_ne_zero hqc (hα w hw)), if_neg ht]
  rw [cA, cB, cD, sum_map_ite_eq_count, sum_map_ite_eq_count] at h2
  simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_zero, add_zero, zero_add] at h2
  omega

end GeneralLinearForms.Proofs₂.SatakeRootMultiplicity
