import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LanglandsClassification.MultiplicativeOperatorFamilies
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LanglandsClassification.Exponents
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.AdmissibleRepresentations.IwahoriFactorisation

open NumberField Filter Complex RamanujanSelberg Matrix
open scoped Classical TensorProduct

noncomputable section
namespace GeneralLinearForms.LocalBijection.CasselmanCriteria
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (lastRow₄ AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)
open GeneralLinearForms.Pairs (Place)
open JacquetExponents

variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n k : ℕ} (L : Place v) {c : ℂ}
def op (π : Adm v n) (e : Level v) (l : Fin n → ℤ) : Module.End ℂ (π.fixed e) := π.toFixed e ∘ₗ π.ρ (diagPow L.ϖ l) ∘ₗ (π.fixed e).subtype
theorem coe_op (π : Adm v n) (e : Level v) (l) (x : π.fixed e) : (op L π e l x : π.V) = π.avg e (π.ρ (diagPow L.ϖ l) x) := rfl
theorem mult_op [AdeleTopologyProperties K] (π : Adm v n) (e : Level v) : Mult (op L π e) :=
  ⟨LinearMap.ext fun x => Subtype.ext (by simpa [coe_op, diagPow_zero] using π.avg_of_fixed e x.2), fun l l' a b => LinearMap.ext fun x => Subtype.ext (by
    simpa only [coe_op, Module.End.mul_apply, π.avg_apply] using ((s_operators L).any n π e x l l' x.2 a b).2)⟩
theorem diagPow_const (ϖ : (kv v)ˣ) (j : ℤ) : diagPow ϖ (fun _ : Fin n => j) = blockScalarDiagonal n (ϖ ^ j) := (Pairs.scalarUnit_eq_diagonal_const _).symm
theorem op_const (π : Irr v n) (e : Level v) (j : ℤ) : op L π.toAdm e (fun _ => j) = π.central (L.ϖ ^ j) • 1 :=
  LinearMap.ext fun x => Subtype.ext (by simp [coe_op, diagPow_const, π.scalarMatrix_action_eq_central_smul, π.avg_of_fixed e x.2])
variable {L}
theorem exponent_of_op {π : Adm v n} {e : Level v} {w : ℂ} (hk : k ≤ n) (hw : w ≠ 0) (hc : c ≠ 0) (h : (w • op L π e (step n k 1)).HasEigenvalue c) : π.Exponent L k (half v n k * (w⁻¹ * c)) := by
  obtain ⟨x, a⟩ := h.exists_hasEigenvector
  refine ⟨hk, e, x, mul_ne_zero half_ne_zero (mul_ne_zero (inv_ne_zero hw) hc), fun z => a.2 (Subtype.ext z), ?_⟩
  have : w • π.avg e (π.ρ (diagPow L.ϖ (step n k 1)) x) = c • x := congrArg Subtype.val a.apply_eq_smul
  rw [π.T_eq, mul_smul, mul_smul, ← this, inv_smul_smul₀ hw, diagPow_step, zpow_one]
theorem central_zpow (π : Irr v n) (z : (kv v)ˣ) (j : ℤ) : π.central (z ^ j) = π.central z ^ j := by
  rw [← π.central.coe_toHomUnits, map_zpow, Units.val_zpow_eq_zpow_val, π.central.coe_toHomUnits]
theorem norm_central {π : Irr v n} (h : π.Pure L 0) (j : ℤ) : ‖π.central (L.ϖ ^ j)‖ = 1 := by
  rw [central_zpow, norm_zpow, norm_eq_order (v := v) (π.central_ne_zero _), (h n _ ((exponent_top π).2 rfl)).2 rfl]; simp
theorem exists_coeff {π : Irr v n} (h : π.Exponent L k c) : ∃ f ∈ coeffs π.ρ, ∀ (i : ℤ) (j : ℕ), f (diagPow L.ϖ ((fun _ => i) + step n k j)) = π.central (L.ϖ ^ i) * (c / half v n k) ^ j := by
  obtain ⟨-, e, x, a⟩ := h
  obtain ⟨l, b, d⟩ := π.exists_functional e a.fixed a.2.1
  have (j : ℕ) : π.avg e (π.ρ (blockScalarDiagonal k L.ϖ ^ j) x) = (c / half v n k) ^ j • x := by
    induction j with
    | zero => simpa using π.avg_of_fixed e a.fixed
    | succ j ih => rw [← fixed_step L _ e a.fixed, ih, map_smul, map_smul, pow_succ, mul_smul, div_eq_inv_mul c, mul_smul, ← a.2.2, π.T_eq, inv_smul_smul₀ half_ne_zero]
  refine ⟨_, π.mem_coeffs.2 ⟨e, x, l, a.fixed, d, rfl⟩, fun i j => ?_⟩
  rw [Adm.coef, diagPow_add, diagPow_const, diagPow_step, zpow_natCast, rep_mul, π.scalarMatrix_action_eq_central_smul, map_smul, ← π.apply_avg e l fun κ z => d κ z _, this, map_smul, b]; simp

variable [AdeleTopologyProperties K] {π : Irr v (n + 1)} {r : ℝ} (h : π.Pure L 0) (hr : ∀ k c, 0 < k → k ≤ n → π.Exponent L k c → r < order v c)
include h hr
theorem bound {Λ : Module.Dual ℂ π.V} {e : Level v} (x : π.V) (hΛ : Fixed π.ρ.dual (e.grp _ ∩ {u | Uni u}) Λ) :
    ∃ C, ∀ l, Antitone l → ‖Λ (π.ρ (diagPow L.ϖ l) x)‖ ≤ C * q v ^ (-r * (l 0 - l (Fin.last n)) - twoRhoPairing l / 2) := by
  obtain ⟨d, a, b⟩ := π.exists_level_le e (Set.finite_singleton x)
  let w (l : Fin (n + 1) → ℤ) : ℝ := q v ^ (r * (l 0 - l (Fin.last n)) + twoRhoPairing l / 2)
  have hw l : 0 < w l := Real.rpow_pos_of_pos q_pos _
  have wc j : w (fun _ => j) = 1 := by simp [w, twoRho_const]
  have m := mult_op L π.toAdm d
  have : Mult fun l => (w l : ℂ) • op L π.toAdm d l := ⟨by simp [m.1, show w 0 = 1 from wc 0], fun l l' i j => by
    simp only [m.2 l l' i j, smul_mul_smul_comm, ← ofReal_mul, w, ← Real.rpow_add q_pos, twoRho_add₃, Pi.add_apply]
    congr 3; push_cast; ring⟩
  refine (this.bounded (fun j => ⟨_, (norm_central h j).le, by simp [wc, op_const]⟩) (fun i c z => ?_) (Λ ∘ₗ Submodule.subtype _) ⟨x, b x rfl⟩).imp fun C z l hl => ?_
  · by_cases hc : c = 0
    · simp [hc]
    have hi : i.val + 1 ≤ n + 1 := by omega
    have y := exponent_of_op hi (ofReal_ne_zero.2 (hw _).ne') hc z
    have t := (lt_order y.2.choose_spec.choose_spec.1).1 (hr _ _ i.val.succ_pos i.2 y)
    have e : w (step (n + 1) (i.val + 1) 1) = ‖half v (n + 1) (i.val + 1)‖ * q v ^ r := by
      simp only [w, norm_half hi, twoRho_step hi, ← Real.rpow_add q_pos, step]
      congr 1; simp [Nat.lt_succ_iff, i.2.not_ge, add_comm]
    have := norm_pos_iff.2 (half_ne_zero (v := v) (n := n + 1) (k := i.val + 1))
    have := Real.rpow_pos_of_pos (q_pos (v := v)) r
    rw [norm_mul, norm_mul, norm_inv, norm_real, Real.norm_of_nonneg (hw _).le, e, Real.rpow_neg q_pos.le] at t
    field_simp at t
    exact t
  · have c : IsCompact ((d.sub (n + 1) ⊓ uniGrp : Subgroup _) : Set (GLv v (n + 1))) := d.compact_inf isClosed_uni
    have : Λ (π.avg d (π.ρ (diagPow L.ϖ l) x)) = Λ (π.ρ (diagPow L.ϖ l) x) :=
      (congrArg Λ ((π.avg_apply ..).trans (((s_operators L).any _ π.toAdm d x l l (b x rfl) hl hl).1.trans (mean_apply π.smooth c _).symm))).trans
        (apply_mean π.smooth c Λ fun κ i => (fixed_dual (C := e.sub _ ⊓ uniGrp)).1 hΛ κ ⟨Level.mono a i.1, i.2⟩ _)
    have z := z l hl
    rw [LinearMap.smul_apply, map_smul, norm_smul, norm_real, Real.norm_of_nonneg (hw _).le, ← le_div_iff₀' (hw _), div_eq_mul_inv, ← Real.rpow_neg q_pos.le] at z
    exact this ▸ z.trans_eq (by congr 2; ring)
theorem coeff_bound {ϖ} (hϖ : Unif v ϖ) {f} (hf : f ∈ coeffs π.ρ) : ∃ C ≥ 0, ∀ l, Antitone l → ‖f (diagPow ϖ l)‖ ≤ C * q v ^ (-r * (l 0 - l (Fin.last n)) - twoRhoPairing l / 2) := by
  obtain ⟨e, x, Λ, -, a, rfl⟩ := π.mem_coeffs.1 hf
  choose C b using fun y => bound h hr (Λ := Λ) (e := e) y (((fixed_dual (C := e.sub _)).2 a).mono Set.inter_subset_left)
  obtain ⟨D, d⟩ := ((π.smooth.finite_orbit Pairs.isCompact_integralGL₇ x).image C).bddAbove
  refine ⟨max D 0, le_max_right _ _, fun l hl => ?_⟩
  have : diagPow (ϖ / L.ϖ) l ∈ KO v (n + 1) := Pairs.Cell.diagonal_mem_KO fun i => by
    rw [div_zpow, Units.val_div_eq_div_val, norm_div, norm_unif_zpow hϖ, norm_unif_zpow L.unif, div_self (zpow_pos q_pos _).ne']
  rw [show diagPow ϖ l = diagPow L.ϖ l * diagPow (ϖ / L.ϖ) l by simp only [diagPow, Pairs.diag_mul_diag₂]; congr; ext1; simp [div_zpow], Adm.coef, rep_mul]
  exact (b _ l hl).trans (mul_le_mul_of_nonneg_right (le_max_of_le_left (d ⟨_, ⟨_, this, rfl⟩, rfl⟩)) (Real.rpow_pos_of_pos q_pos _).le)

end GeneralLinearForms.LocalBijection.CasselmanCriteria
