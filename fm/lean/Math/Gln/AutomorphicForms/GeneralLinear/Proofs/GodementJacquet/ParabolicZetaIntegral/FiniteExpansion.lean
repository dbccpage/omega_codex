import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.ParabolicZetaIntegral.CompactIntegrability

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.ZetaParabolicFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section
variable {K : Type} [NormedField K] [MeasurableSpace K] {μ : Measure K} {Kp : ∀ n, Subgroup (GL (Fin n) K)}
  {Ts : ∀ n, Set (Mx n K → ℂ)}

theorem comp_mul_right_eq_lt_tinv_inv_transpose {n : ℕ} (Ψ : Mx n K → ℂ) (κ : GL (Fin n) K) :
    (fun x : Mx n K => Ψ (of.symm (of x * κ.val))) =
      fun x => lt ((transposeInverse₃ κ)⁻¹) (fun z : Mx n K => Ψ fun a b => z b a) (fun a b => x b a) := by
  funext x
  unfold lt
  congr 1
  funext a b
  show (of x * κ.val) a b = ((transposeInverse₃ κ)⁻¹.val * of fun a b => x b a) b a
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  show x a c * κ.val c b = (transposeInverse₃ κ).inv b c * x a c
  simp [transposeInverse₃, mul_comm]

theorem finiteDimensional_right_translates_and_mem (hL : Lc μ Kp Ts) (n : ℕ) (Ψ : Mx n K → ℂ) (hΨ : Ψ ∈ Ts n) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun κ : Kp n => fun x : Mx n K => Ψ (of.symm (of x * κ.1.val)))) ∧
    ∀ κ ∈ Kp n, (fun x : Mx n K => Ψ (of.symm (of x * κ.val))) ∈ Ts n := by
  set Ψ' : Mx n K → ℂ := fun z => Ψ fun a b => z b a
  have hΨ' : Ψ' ∈ Ts n := (hL.dec n Ψ hΨ).2.2.1
  have hmem : ∀ κ ∈ Kp n, (transposeInverse₃ κ)⁻¹ ∈ Kp n := fun κ hκ => inv_mem ((hL.cpt n).2 κ hκ).2.2
  refine ⟨?_, fun κ hκ => ?_⟩
  · set S := Submodule.span ℂ {Ψ'' | ∃ κ ∈ Kp n, Ψ'' = lt κ Ψ'}
    haveI : FiniteDimensional ℂ S := (hL.dec n Ψ' hΨ').2.2.2.2
    set Tr : (Mx n K → ℂ) →ₗ[ℂ] (Mx n K → ℂ) := LinearMap.funLeft ℂ ℂ (fun (y : Mx n K) => (fun a b => y b a : Mx n K))
    have hle : Submodule.span ℂ (Set.range fun κ : Kp n => fun x : Mx n K => Ψ (of.symm (of x * κ.1.val))) ≤ S.map Tr := by
      rw [Submodule.span_le]
      rintro _ ⟨κ, rfl⟩
      dsimp only
      rw [comp_mul_right_eq_lt_tinv_inv_transpose Ψ κ.1]
      have h1 : lt ((transposeInverse₃ κ.1)⁻¹) Ψ' ∈ S := Submodule.subset_span ⟨_, hmem κ κ.2, rfl⟩
      exact Submodule.mem_map_of_mem (f := Tr) h1
    exact Submodule.finiteDimensional_of_le hle
  · rw [comp_mul_right_eq_lt_tinv_inv_transpose]
    exact (hL.dec n _ ((hL.dec n Ψ' hΨ').2.2.2.1 _ (hmem κ hκ))).2.2.1

theorem expand {n : ℕ} {H : Type} [Group H] (j : GL (Fin n) K →* H) (Θ : H → ℂ) (Ψ : Mx n K → ℂ) (s : ℂ) (g : H)
    (κ : GL (Fin n) K) (hd : ‖κ.val.det‖ = 1) {N1 N2 : ℕ} (κs : Fin N1 → GL (Fin n) K) (c : Fin N1 → ℂ)
    (hc : ∀ h, Θ (h * j κ) = ∑ r, c r * Θ (h * j (κs r))) (κ's : Fin N2 → GL (Fin n) K) (e : Fin N2 → ℂ)
    (he : ∀ x : Mx n K, Ψ (of.symm (of x * κ.val)) = ∑ q, e q * Ψ (of.symm (of x * (κ's q).val))) (p : Mx n K) :
    zf (fun y => Θ (g * j y)) Ψ s (of.symm (of p * κ.val)) = ∑ r, ∑ q,
      zf (fun y => Θ (g * j (y * κs r))) (fun x => Ψ (of.symm (of x * (κ's q).val))) s p * (c r * e q) := by
  have hdet : ‖(of (of.symm (of p * κ.val))).det‖ = ‖(of p).det‖ := by
    rw [Equiv.apply_symm_apply, Matrix.det_mul, norm_mul, hd, mul_one]
  by_cases hp : IsUnit (of p)
  · have hx : IsUnit (of (of.symm (of p * κ.val))) := by
      rw [Equiv.apply_symm_apply]; exact (hp.unit * κ).isUnit
    have hX : hx.unit = hp.unit * κ := Units.ext (by simp)
    unfold zf ex0
    simp only [dif_pos hp, dif_pos hx, hX, hdet, map_mul, ← mul_assoc]
    rw [hc, he, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  · have hx : ¬ IsUnit (of (of.symm (of p * κ.val))) := by
      rw [Equiv.apply_symm_apply, isUnit_iff_isUnit_det, Matrix.det_mul, IsUnit.mul_iff, ← isUnit_iff_isUnit_det]
      exact fun h => hp h.1
    unfold zf ex0
    simp [dif_neg hp]

end
end GeneralLinearForms.GodementJacquet.ZetaParabolicFormula
