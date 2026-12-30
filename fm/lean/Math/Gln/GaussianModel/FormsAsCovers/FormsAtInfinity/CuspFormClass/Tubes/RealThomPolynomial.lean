import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Tubes.ThomPolynomialDivisors

namespace FormsAsCovers.Infinity.True.Tubes

open Newton Thom Finset Filter Topology
open FormsAsCovers.Infinity.Norm (Fn cx)
open MvPolynomial (X)

variable {n : ℕ} {x : Point n} {P : Type} {Y : Tests.Space P} {F : Norm.Setup Y} {A : Norm.Atlas n F.toFibre}

theorem IsChart.hasForm {k} (chart : IsChart x k) (gen : Generic x) (u : Slot n → F.Tame) (r : ∀ a, A.Reads x (u a) (k a)) (c : ℂ) :
    Near.Arch.HasForm A x (n - 1) (c.re • thomPoly (slots fun a => X (u a).1)) (c • thomForm x) := by
  have hx : x ∈ dom n := ⟨gen.1, gen.2.2⟩
  have p := gen.rho_pos; have h := chart.hessian gen
  unfold thomForm
  generalize (2⁻¹ : ℂ) = t at h
  have neg {j Θ w} (h : Near.Arch.HasForm A x j Θ w) : Near.Arch.HasForm A x j (-Θ) (-w) := by
    induction h with
    | zero => simpa using .zero
    | term c u k r => simpa using Near.Arch.HasForm.term (-c) u k r
    | add _ _ a b => simpa only [neg_add] using a.add b
  let H (d : ℕ) (Θ : Tests.Poly P) (B : FormOperator n) := ∀ j Θ' (W : Forms n), Near.Arch.HasForm A x j Θ' (W x) → Near.Arch.HasForm A x (j + d) (Θ * Θ') (t ^ d • B W x)
  have g := graded_nat (H := H) (fun _ _ _ _ _ => by simpa using .zero) (by simp [H])
    (fun a b j _ W w => by simpa [sub_eq_add_neg, add_mul] using (a j _ W w).add (neg (b j _ W w)))
    fun {d e _ _ _ B} a b j _ W w => by simpa [add_assoc, add_comm d, mul_assoc, pow_add, mul_smul, smul_comm (t ^ d)] using a _ _ (t ^ e • B W) (b j _ W w)
  have l : 1 * scale (sInf {M | 1 * scale M < Thom.rho x}) < Thom.rho x := Nat.sInf_mem (s := {M | 1 * scale M < Thom.rho x}) (exists_scale 1 p)
  have one (a j Θ w) (h : Near.Arch.HasForm A x j Θ w) : Near.Arch.HasForm A x (j + 1) (X (u a).1 * Θ) (hessOp (cx (k a)) x w) := by
    induction h with
    | zero => simpa using .zero
    | term c v l s =>
      simpa [Fin.prod_univ_succ, Norm.hessProd_succ, ← hessOp_apply] using
        Near.Arch.HasForm.term c (Fin.cons (u a) v) (Fin.cons (k a) l) (Fin.cases (r a) s)
    | add _ _ a b => simpa only [mul_add, map_add] using a.add b
  have := g.thomPoly (u := slots fun a => X (u a).1) (v := fun a => hat (mul (shrink (sInf {M | 1 * scale M < Thom.rho x}) (smoothSlotCoef a))))
    fun a => .inr ⟨1, rfl, fun j Θ W w => by
      have e := ((isForm_hat (shrink (sInf {M | 1 * scale M < Thom.rho x}) (smoothSlotCoef a))).times (algebraMap ℂ _ t)).apply hx (slots (fun a => hessOp (cx (k a)) x) a)
        (fun b w => by unfold slots; split_ifs <;> simp [hessOp_wedge]) (by
          rw [Module.End.mul_apply, mul_apply, hat_slot hx ((one_mul _).ge.trans_lt l), Coef.algebraMap_apply, ← h]
          unfold slots; split_ifs <;> simp [hessOp_apply, Norm.hessian_eq (Norm.smooth _)]) W
      rw [Module.End.mul_apply, mul_apply, Coef.algebraMap_apply] at e
      rw [pow_one, e]; unfold slots; split_ifs
      exacts [add_mul _ _ Θ ▸ (one _ j Θ _ w).add (one _ j Θ _ w), one a j Θ _ w]⟩
  obtain ⟨a, b⟩ | ⟨d, e, q⟩ := this
  · simpa only [a, polyForm, stable, polyAt, b, LinearMap.zero_apply, Forms.zero_apply, smul_zero] using .zero
  obtain rfl := Nat.cast_injective e
  simpa only [zero_add, mul_smul_comm, mul_one, polyForm, stable, polyAt, map_smul, Forms.smul_apply, smul_comm c] using q 0 (c.re • 1) (c • oneForm)
    (by simpa [oneForm_apply hx, Norm.hessProd_zero] using Near.Arch.HasForm.term (A := A) (x := x) c Fin.elim0 Fin.elim0 (·.elim0))

theorem hasForm_imaginary (mem : x ∈ A.Ω) : Near.Arch.HasForm A x (n - 1) 0 (Complex.I • thomForm x) := by
  obtain ⟨k, chart⟩ := Generic.exists_chart (A.ne mem)
  choose f e using fun a => Near.Arch.exists_coord mem (k a)
  have zero {ε : ℝ} (p : 0 < ε) : F.Over A.At x ε fun _ _ => 0 := Norm.Atlas.over_zero p.le fun _ _ _ => rfl
  simpa using chart.hasForm (A := A) (A.ne mem) (fun a => ⟨_, (f a).2.one⟩) (fun a ε p => by
    constructor <;> exact over_congr (zero p) ((e a).mono fun y h p l => by simp [h p l])) Complex.I

end FormsAsCovers.Infinity.True.Tubes
