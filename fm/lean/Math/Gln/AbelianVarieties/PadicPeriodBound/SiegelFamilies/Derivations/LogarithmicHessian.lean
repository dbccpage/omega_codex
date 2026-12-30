import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Derivations.AnalyticDerivations
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Assembly.FamilyStatements

open Complex Matrix Filter Topology
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.Q
variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {τ : Fin n → ℂ}

theorem psi_tr (i x) : Φ.Ψ i x τ = Tr (Φ.η τ *ᵥ x) ((1 / 2 : ℂ) • Φ.P τ *ᵥ x) (Φ.P τ *ᵥ x) (Φ.θ i τ) := rfl
theorem der_exp {f : (Fin g → ℂ) → ℂ} (e : Ent f) (a k) : deriv (fun t : ℂ => exp (t * a) * f (0 + t • Pi.single k 1)) 0 = a * f 0 + pd k f 0 := by
  have := (((hasDerivAt_id' (0 : ℂ)).mul_const a).cexp.fun_mul (line e k 0)).deriv
  rw [this]; simp
theorem analyticOnNhd_of_regular (h : LG.Std Φ K₀ l) (c : Φ.Reg) : AnalyticOnNhd ℂ c.1 Φ.T := fun z hz =>
  (regularSubring_le_analyticSubring h.fam (reg_mem h c) z hz).congr (extendZero_eventuallyEq_of_eq h.fam.dom.1 (fun _ => rfl) hz)
theorem reg_D (hB : BrgRow) (h : LG.Std Φ K₀ l) (c : Φ.Reg) (ν) : ∃ c' ∈ Φ.Reg, ∀ z ∈ Φ.T, partialDerivAt ν (fun ξ => c.1 (Φ.sec z ξ)) 0 = c' z := by
  obtain ⟨c', a, b⟩ := (hB K₀ n g Φ h.fam.b_dvd.2.1 _).1 (coordDeriv_single_mem_regular h ν (reg_mem h c))
  exact ⟨c', a, fun z hz => (coordDeriv_single_restrict h.fam ν c.1 ⟨z, hz⟩).symm.trans (b ⟨z, hz⟩)⟩

variable (h : Φ.Fam l) (hτ : τ ∈ Φ.T)
include h hτ
theorem y_D (ν μ) : partialDerivAt ν (fun ξ => Φ.y (Φ.sec τ ξ) μ) 0 = if ν = μ then 1 else 0 := by
  have := congrFun (coordDeriv_single_coordinate h ν μ) ⟨τ, hτ⟩
  rw [← coordDeriv_single_restrict h ν (fun τ => Φ.y τ μ) ⟨τ, hτ⟩]
  refine this.trans ?_
  split_ifs <;> rfl
theorem psi_ent (i x) : Ent (Φ.Ψ i x τ) := Ent.tr (function_is_analytic h hτ i) _ _ _
theorem psi_z (i x k t) : Φ.Ψ i (x + dir Φ τ (zi k) t) τ = exp (t * ((Φ.η τ *ᵥ x) k / 2)) • fun z => Φ.Ψ i x τ (z + t • Pi.single k 1) := by
  have a : Φ.P τ *ᵥ dir Φ τ (zi k) t = t • Pi.single k 1 := funext fun r => by
    rw [P_eq, per_dir h hτ]; simp [Pi.single_apply]
  have b : Φ.η τ *ᵥ dir Φ τ (zi k) t = 0 := funext fun r => by
    rw [η_eq, per_dir h hτ, Pi.smul_apply, Pi.single_eq_of_ne' (zw k r)]; simp
  funext z
  simp only [Raw.Ψ, mulVec_add, a, b, add_zero, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← exp_add]
  congr 2
  · simp only [dotProduct_add, smul_add, dotProduct_smul, dotProduct_single, smul_eq_mul]; ring
  · abel
theorem dz0 (i x k) : deriv (fun t => Φ.Ψ i (x + dir Φ τ (zi k) t) τ 0) 0 = (Φ.η τ *ᵥ x) k / 2 * Φ.Ψ i x τ 0 + pd k (Φ.Ψ i x τ) 0 := by
  simp only [psi_z h hτ]
  exact der_exp (psi_ent h hτ i x) ..
theorem dz1 (i x k m) : deriv (fun t => pd m (Φ.Ψ i (x + dir Φ τ (zi k) t) τ) 0) 0 =
    (Φ.η τ *ᵥ x) k / 2 * pd m (Φ.Ψ i x τ) 0 + pd k (pd m (Φ.Ψ i x τ)) 0 := by
  simp only [psi_z h hτ, partialDeriv_const_smul]
  rw [← der_exp ((psi_ent h hτ i x).pd m)]
  simp only [pd, Pi.smul_apply, smul_eq_mul, fderiv_comp_add_right]
theorem dw0 (i x k) : deriv (fun t => Φ.Ψ i (x + dir Φ τ (wi k) t) τ 0) 0 = -(Φ.Ψ i x τ 0 * ((Φ.P τ *ᵥ x) k / 2)) := by
  have a : ∀ t, Φ.η τ *ᵥ dir Φ τ (wi k) t = t • Pi.single k 1 := fun t => funext fun r => by
    rw [η_eq, per_dir h hτ]; simp [Pi.single_apply]
  have b : ∀ t, Φ.P τ *ᵥ dir Φ τ (wi k) t = 0 := fun t => funext fun r => by
    rw [P_eq, per_dir h hτ, Pi.smul_apply, Pi.single_eq_of_ne (zw r k)]; simp
  have e : ∀ t, Φ.Ψ i (x + dir Φ τ (wi k) t) τ 0 = exp (t * -((Φ.P τ *ᵥ x) k / 2)) * Φ.Ψ i x τ 0 := fun t => by
    simp only [Raw.Ψ, mulVec_add, a, b, add_zero, ← mul_assoc, ← exp_add]
    congr 2
    simp only [add_dotProduct, smul_dotProduct, dotProduct_smul, single_dotProduct, smul_eq_mul]; ring
  simp only [e]
  rw [(((hasDerivAt_id' (0 : ℂ)).mul_const _).cexp.mul_const _).deriv]
  simp [mul_comm]
omit hτ
theorem exists_wronskian_eq_sum_mul (k i j) : ∃ c : Φ.ι × Φ.ι → Φ.Reg, ∀ y ∈ Φ.T, ∀ x, pd k (Φ.Ψ i x y) 0 * Φ.Ψ j x y 0 - Φ.Ψ i x y 0 * pd k (Φ.Ψ j x y) 0 =
    ∑ p, (c p).1 y * (Φ.Ψ p.1 x y 0 * Φ.Ψ p.2 x y 0) := by
  obtain ⟨c, e⟩ := h.wr k i j
  refine ⟨c, fun y hy x => ?_⟩
  simp only [psi_tr, partialDeriv_translate (function_is_analytic h hy _), Tr]
  generalize exp _ = a
  simp only [mul_mul_mul_comm a _ a, mul_left_comm _ (a * a), ← Finset.mul_sum, ← e y hy]
  ring
theorem psi_hs (k m i) : ∃ c : Φ.ι × Φ.ι → Φ.Reg, ∀ y ∈ Φ.T, ∀ x, Φ.Ψ i x y 0 * pd k (pd m (Φ.Ψ i x y)) 0 - pd k (Φ.Ψ i x y) 0 * pd m (Φ.Ψ i x y) 0 =
    ∑ p, (c p).1 y * (Φ.Ψ p.1 x y 0 * Φ.Ψ p.2 x y 0) := by
  obtain ⟨c, e⟩ := h.hs k m i
  refine ⟨c, fun y hy x => ?_⟩
  have b := function_is_analytic h hy i
  simp only [psi_tr, partialDeriv_translate b]
  rw [partialDeriv_translate fun z => (Ent.pd b m z).fun_sub (analyticAt_const.fun_mul (b z))]
  simp only [Tr, partialDeriv_sub_const_mul₄ (Ent.pd b m) b]
  generalize exp _ = a
  simp only [mul_mul_mul_comm a _ a, mul_left_comm _ (a * a), ← Finset.mul_sum, ← e y hy]
  ring

end MumfordTateTateForms.LG.LevelRing.Q
