import Gln.AbelianVarieties.MumfordTate.TateForms.Curves.Sheets.Defs

noncomputable section
namespace MumfordTateTateForms.LU
open MumfordTateTateForms.LG

theorem coeff_inverse_mem_and_norm_le_pow_degree {n p : ℕ} [Fact p.Prime] (k : IntermediateField ℚ_[p] ℂ_[p]) {G : Type} [Fintype G]
    [DecidableEq G] (Mc N B : Matrix G G (PadicPowerSeries n p)) (R : ℝ) (hR : 1 ≤ R)
    (hMc : ∀ a σ β, MvPowerSeries.coeff β (Mc a σ) ∈ k ∧
      ‖MvPowerSeries.coeff β (Mc a σ)‖ ≤ R ^ (β.degree + 1))
    (hN0 : ∀ a σ, MvPowerSeries.constantCoeff (N a σ) = 0)
    (hN : ∀ a σ β, MvPowerSeries.coeff β (N a σ) ∈ k ∧ ‖MvPowerSeries.coeff β (N a σ)‖ ≤ R)
    (hB : B = Mc + N * B) (d : ℕ) :
    ∀ (β : Fin n →₀ ℕ), β.degree = d → ∀ a σ, MvPowerSeries.coeff β (B a σ) ∈ k ∧
      ‖MvPowerSeries.coeff β (B a σ)‖ ≤ R ^ (β.degree + 1) := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro β hβ a σ
  have hpos : (0 : ℝ) ≤ R ^ (β.degree + 1) := pow_nonneg (by linarith) _
  have e : MvPowerSeries.coeff β (B a σ) = MvPowerSeries.coeff β (Mc a σ) +
      ∑ c, ∑ x ∈ Finset.HasAntidiagonal.antidiagonal β,
        MvPowerSeries.coeff x.1 (N a c) * MvPowerSeries.coeff x.2 (B c σ) := by
    conv_lhs => rw [hB]
    rw [Matrix.add_apply, map_add, Matrix.mul_apply, map_sum]
    simp only [MvPowerSeries.coeff_mul]
  have hterm : ∀ c, ∀ x ∈ Finset.HasAntidiagonal.antidiagonal β,
      MvPowerSeries.coeff x.1 (N a c) * MvPowerSeries.coeff x.2 (B c σ) ∈ k ∧
      ‖MvPowerSeries.coeff x.1 (N a c) * MvPowerSeries.coeff x.2 (B c σ)‖ ≤ R ^ (β.degree + 1) := by
    intro c x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases h0 : x.1 = 0
    · rw [h0, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hN0, zero_mul]
      exact ⟨zero_mem _, by rw [norm_zero]; exact hpos⟩
    · have hdeg : x.1.degree + x.2.degree = β.degree := by rw [← hx, map_add]
      have h1 : x.1.degree ≠ 0 := fun h => h0 ((Finsupp.degree_eq_zero_iff _).mp h)
      have ih2 := ih x.2.degree (by omega) x.2 rfl c σ
      refine ⟨mul_mem (hN a c x.1).1 ih2.1, ?_⟩
      rw [norm_mul]
      calc ‖MvPowerSeries.coeff x.1 (N a c)‖ * ‖MvPowerSeries.coeff x.2 (B c σ)‖
          ≤ R * R ^ (x.2.degree + 1) := mul_le_mul (hN a c x.1).2 ih2.2 (norm_nonneg _) (by linarith)
        _ = R ^ (x.2.degree + 2) := by ring
        _ ≤ R ^ (β.degree + 1) := pow_le_pow_right₀ hR (by omega)
  rw [e]
  refine ⟨add_mem (hMc a σ β).1 (sum_mem fun c _ => sum_mem fun x hx => (hterm c x hx).1), ?_⟩
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hMc a σ β).2 ?_)
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hpos fun c _ => ?_
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hpos fun x hx => (hterm c x hx).2

theorem sheetInverseFirstPart_holds : SheetInverseFirstPart := by
  intro n p hp k G _ _ b M R hR hb hMb hMR
  have hb0k : ∀ a σ, b.map MvPowerSeries.constantCoeff a σ ∈ k := fun a σ => by
    have h := (hb a σ 0).1
    rwa [MvPowerSeries.coeff_zero_eq_constantCoeff_apply] at h
  have hb0M : b.map MvPowerSeries.constantCoeff * M = 1 := mul_eq_one_comm.mp hMb
  let c : Matrix G G k := Matrix.of fun a σ => ⟨_, hb0k a σ⟩
  have hc : (algebraMap k ℂ_[p]).mapMatrix c = b.map MvPowerSeries.constantCoeff := by
    ext a σ; rfl
  have hdet : c.det ≠ 0 := by
    intro h
    have h1 : (algebraMap k ℂ_[p]) c.det = (b.map MvPowerSeries.constantCoeff).det := by
      rw [RingHom.map_det, hc]
    have h2 : M.det * (b.map MvPowerSeries.constantCoeff).det = 1 := by
      rw [← Matrix.det_mul, hMb, Matrix.det_one]
    rw [← h1, h, map_zero, mul_zero] at h2
    exact zero_ne_one h2
  have hM2 : (algebraMap k ℂ_[p]).mapMatrix c⁻¹ = M := by
    have e1 : (algebraMap k ℂ_[p]).mapMatrix c⁻¹ * b.map MvPowerSeries.constantCoeff = 1 := by
      rw [← hc, ← map_mul, Matrix.nonsing_inv_mul (A := c) (Ne.isUnit hdet), map_one]
    calc _ = (algebraMap k ℂ_[p]).mapMatrix c⁻¹ * (b.map MvPowerSeries.constantCoeff * M) := by
          rw [hb0M, mul_one]
      _ = M := by rw [← mul_assoc, e1, one_mul]
  have hMk : ∀ a σ, M a σ ∈ k := fun a σ => by
    rw [← hM2]; exact (c⁻¹ a σ).2
  have hdetb : IsUnit b.det := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, RingHom.map_det]
    exact Matrix.isUnit_det_of_left_inverse hMb
  obtain ⟨Mc, hMcdef⟩ : ∃ Mc : Matrix G G (PadicPowerSeries n p), Mc = Matrix.of fun a σ => MvPowerSeries.C (M a σ) :=
    ⟨_, rfl⟩
  obtain ⟨N, hNdef⟩ : ∃ N : Matrix G G (PadicPowerSeries n p), N = 1 - Mc * b := ⟨_, rfl⟩
  have hMcb : ∀ a σ β, MvPowerSeries.coeff β (Mc a σ) ∈ k ∧
      ‖MvPowerSeries.coeff β (Mc a σ)‖ ≤ R ^ (β.degree + 1) := by
    intro a σ β
    rw [hMcdef, Matrix.of_apply, MvPowerSeries.coeff_C]
    split_ifs
    · exact ⟨hMk a σ, (hMR a σ).trans (le_self_pow₀ hR (by omega))⟩
    · exact ⟨zero_mem _, by rw [norm_zero]; exact pow_nonneg (by linarith) _⟩
  have hN0 : ∀ a σ, MvPowerSeries.constantCoeff (N a σ) = 0 := by
    have hMc : (MvPowerSeries.constantCoeff : PadicPowerSeries n p →+* ℂ_[p]).mapMatrix Mc = M := by
      ext a σ; simp [hMcdef]
    have hmat : (MvPowerSeries.constantCoeff : PadicPowerSeries n p →+* ℂ_[p]).mapMatrix N = 0 := by
      rw [hNdef, map_sub, map_one, map_mul, hMc]
      exact sub_eq_zero.mpr hMb.symm
    intro a σ
    exact congrFun (congrFun hmat a) σ
  have hN : ∀ a σ β, MvPowerSeries.coeff β (N a σ) ∈ k ∧ ‖MvPowerSeries.coeff β (N a σ)‖ ≤ R := by
    intro a σ β
    have e : MvPowerSeries.coeff β (N a σ) = MvPowerSeries.coeff β ((1 : Matrix G G (PadicPowerSeries n p)) a σ) -
        ∑ d, M a d * MvPowerSeries.coeff β (b d σ) := by
      rw [hNdef, Matrix.sub_apply, map_sub, Matrix.mul_apply, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [hMcdef, Matrix.of_apply, MvPowerSeries.coeff_C_mul]
    have h1 : MvPowerSeries.coeff β ((1 : Matrix G G (PadicPowerSeries n p)) a σ) ∈ k ∧
        ‖MvPowerSeries.coeff β ((1 : Matrix G G (PadicPowerSeries n p)) a σ)‖ ≤ 1 := by
      rw [Matrix.one_apply]
      split_ifs
      · rw [MvPowerSeries.coeff_one]; split_ifs <;> simp
      · simp
    rw [e]
    refine ⟨sub_mem h1.1 (sum_mem fun d _ => mul_mem (hMk a d) (hb d σ β).1), ?_⟩
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h1.2.trans hR) ?_)
    rw [norm_neg]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by linarith) fun d _ => ?_
    rw [norm_mul]
    calc ‖M a d‖ * ‖MvPowerSeries.coeff β (b d σ)‖ ≤ R * 1 :=
          mul_le_mul (hMR a d) (hb d σ β).2 (norm_nonneg _) (by linarith)
      _ = R := mul_one R
  have hrec : b⁻¹ = Mc + N * b⁻¹ := by
    rw [hNdef, sub_mul, one_mul, mul_assoc, Matrix.mul_nonsing_inv (A := b) hdetb, mul_one]
    abel
  exact ⟨b⁻¹, Matrix.nonsing_inv_mul (A := b) hdetb, fun a σ β =>
    coeff_inverse_mem_and_norm_le_pow_degree k Mc N b⁻¹ R hR hMcb hN0 hN hrec _ β rfl a σ⟩

end MumfordTateTateForms.LU
