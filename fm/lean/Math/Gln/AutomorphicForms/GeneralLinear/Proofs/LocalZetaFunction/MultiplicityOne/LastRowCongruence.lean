import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.MultiplicityOne.LastRowMatrices

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MultiplicityOneLocalData
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction

variable {k : Type} [Field k] [NumberField k] {n : ℕ} {v : Pl k}

def LastRowCongruentOne (t : v.adicCompletion k) (x : GL (Fin n) (v.adicCompletion k)) : Prop := ∀ i, ‖lastRow₄ x i - lastRow₄ 1 i‖ ≤ ‖t‖

theorem lastRowCongruent_one (t : v.adicCompletion k) : LastRowCongruentOne t (1 : GL (Fin n) (v.adicCompletion k)) := fun i => by simp

theorem Pc_mul_left_iff_of_Uni (M : MatApi (v.adicCompletion k) n) (hn : 0 < n) (t : v.adicCompletion k) {y : GL (Fin n) (v.adicCompletion k)} (hy : Uni y) (x) :
    LastRowCongruentOne t (y * x) ↔ LastRowCongruentOne t x := by
  have : lastRow₄ (y * x) = lastRow₄ x := by
    rw [M.lrow, ((M.z0 y).2.2.2.2.2.1 hn).1 (fun a b _ hb => hy a b hb), ← M.lrow, one_mul]
  unfold LastRowCongruentOne; rw [this]

theorem norm_vecMul_le_of_ultrametric {K : Type} [NormedField K] [IsUltrametricDist K] {ι : Type} [Fintype ι] (w : ι → K) (m : Matrix ι ι K) (i : ι) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ a, ‖w a‖ * ‖m a i‖ ≤ c) : ‖(w ᵥ* m) i‖ ≤ c := by
  simp only [vecMul, dotProduct]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hc fun a _ => by rw [norm_mul]; exact h a

theorem l1 : ∀ (n : ℕ) (a : Fin n), ‖(lastRow₄ 1 : Fin n → v.adicCompletion k) a‖ ≤ 1
  | 0, a => a.elim0
  | l + 1, a => by rw [GeneralLinearForms.Proofs₂.BumpFunctionInduction.e1, Pi.single_apply]; split_ifs <;> simp

theorem Pc_mul_right_of_mem_Kl (B : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) (M : MatApi (v.adicCompletion k) n) {t : v.adicCompletion k}
    {m : GL (Fin n) (v.adicCompletion k)} (hm : m ∈ PrincipalCongruenceSubgroup₉ v n t) {x} (hx : LastRowCongruentOne t x) : LastRowCongruentOne t (x * m) := by
  have : IsUltrametricDist (v.adicCompletion k) :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm (um B v)
  intro i
  have e : lastRow₄ (x * m) - lastRow₄ 1 = (lastRow₄ x - lastRow₄ 1) ᵥ* m.val + lastRow₄ 1 ᵥ* (m.val - 1) := by
    rw [M.lrow, sub_vecMul, vecMul_sub, vecMul_one]; abel
  have e' := congrFun e i
  rw [Pi.sub_apply] at e'
  rw [e', Pi.add_apply]
  refine (um B v _ _).trans (max_le ?_ ?_)
  · refine norm_vecMul_le_of_ultrametric _ _ _ (norm_nonneg _) fun a => ?_
    calc _ ≤ ‖t‖ * 1 := mul_le_mul (hx a) (((C.ko v m).1 hm.1 a i).1) (norm_nonneg _) (norm_nonneg _)
      _ = _ := mul_one _
  · refine norm_vecMul_le_of_ultrametric _ _ _ (norm_nonneg _) fun a => ?_
    calc _ ≤ 1 * ‖t‖ := mul_le_mul (l1 n a) (hm.2 a i) (norm_nonneg _) zero_le_one
      _ = _ := one_mul _

theorem norm_eq_one_of_diagonal_mul_eq_unipotent_mul (C : AdelicGLComponentProperties k n) (hm : St_mat) (τ : Fin n → (v.adicCompletion k)ˣ) {κ κ' b : GL (Fin n) (v.adicCompletion k)} (hκ : κ ∈ KO v n) (hκ' : κ' ∈ KO v n)
    (hb : Uni b) (h : dg τ * κ = b * κ') (i : Fin n) : ‖(τ i).val‖ = 1 := by
  have e : b⁻¹ * dg τ = κ' * κ⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, mul_assoc, h, inv_mul_cancel_left]
  have hk := (C.ko v (b⁻¹ * dg τ)).1 (e ▸ mul_mem hκ' (inv_mem hκ)) i i
  have h1 : (b⁻¹ * dg τ).val i i = (τ i).val := by
    rw [Units.val_mul]
    show ((b⁻¹).val * diagonal fun i => ((τ i).val)) i i = _
    rw [Matrix.mul_diagonal, GeneralLinearForms.Proofs₂.TorusLaurentExpansion.uni_inv hm hb i i le_rfl, if_pos rfl, one_mul]
  have h2 : (b⁻¹ * dg τ).inv i i = ((τ i)⁻¹).val := by
    show ((b⁻¹ * dg τ)⁻¹).val i i = _
    rw [_root_.mul_inv_rev, inv_inv, Units.val_mul]
    show ((diagonal fun i => (((τ i)⁻¹ : (v.adicCompletion k)ˣ) : v.adicCompletion k)) * b.val) i i = _
    rw [Matrix.diagonal_mul, hb i i le_rfl, if_pos rfl, mul_one]
  rw [h1, h2] at hk
  have := hk.2
  rw [Units.val_inv_eq_inv_val, norm_inv] at this
  have pos : 0 < ‖(τ i).val‖ := norm_pos_iff.2 (τ i).ne_zero
  exact le_antisymm hk.1 ((inv_le_one₀ pos).1 this)

end GeneralLinearForms.Proofs₂.MultiplicityOneLocalData
