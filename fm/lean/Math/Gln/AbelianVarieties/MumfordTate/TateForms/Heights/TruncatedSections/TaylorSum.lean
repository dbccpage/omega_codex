import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.TruncatedSections.Quotients

open MvPolynomial
noncomputable section
namespace MumfordTateTateForms.LU.S
open MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw

variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} {p : ℕ} [Fact p.Prime]

theorem exists_coeff_series_bound_and_mem (hH : TruncatedSeriesHeightBound) [Fact l.Prime] (hfam : Φ.Fam l) (hle : K₀ ≤ K) (hfin : FiniteDimensional ℚ K)
    (he : ee (1 / (16 * l)) ∈ K) {io : ℂ →+* ℂ_[p]} {k : ℕ} (Δ : Dat Φ K io k) :
    ∃ C : ℕ, (∀ s β, ‖io (MvPowerSeries.coeff β (Φ.ser Δ.z (fl Φ Δ.v s)))‖ ≤ ((β.degree : ℝ) + 2) ^ C) ∧
      ∀ s β, MvPowerSeries.coeff β (Φ.ser Δ.z (fl Φ Δ.v s)) ∈ K := by
  obtain ⟨hz, hK, ⟨hg, -⟩, -⟩ := Δ.pt
  obtain ⟨C, hC, hT⟩ := hH K₀ n g l Φ K hfam hle hfin he p k io Δ.z Δ.v hz hK hg Δ.eq.2.2
  refine ⟨C, hC, fun s β => ?_⟩
  obtain ⟨T, hT1, -⟩ := hT (β.degree + 1)
  have := hT1 s β
  rw [if_pos (Nat.lt_succ_self _)] at this
  rw [← this]; exact SetLike.coe_mem _

theorem exists_value_eq_sum_padicClosureField_coeff (h : Std Φ K l) (hS : SpanStmt) {io : ℂ →+* ℂ_[p]} {k : ℕ} (Δ : Dat Φ K io k)
    (hc : ∀ s β, MvPowerSeries.coeff β (Φ.ser Δ.z (fl Φ Δ.v s)) ∈ K) :
    ∃ (c : Fin (Module.finrank (Φ.Kx io K Δ.z Δ.x) Δ.U) → ℂ_[p])
      (b : Fin (Module.finrank (Φ.Kx io K Δ.z Δ.x) Δ.U) → (Fin (2 * k) → Fin (g + g)) → RegK Φ K),
      (∀ i, c i ∈ padicClosureField p io K) ∧ ∀ t, Φ.val io Δ.z Δ.x (fl Φ Δ.v t) = ∑ i, c i * Δ.φ (b i t) := by
  obtain ⟨hz, hK, ⟨hg, hn, ⟨hx, -⟩, -⟩, -⟩ := Δ.pt
  have hR : ∀ y ∈ Δ.φ.range, y ∈ padicClosureField p io K := by rintro _ ⟨f, rfl⟩; exact (map_mem_padicClosureField_and_norm_le_one h Δ f).1
  have hy : ∀ i, Φ.y Δ.z i ∈ K := fun i => by rw [← Δ.eq.2.1 i]; exact SetLike.coe_mem _
  obtain ⟨c, b, hcb, hyb⟩ := hS ℂ_[p] (Fin (2 * k) → Fin (g + g)) (Φ.Kx io K Δ.z Δ.x) (padicClosureField p io K) Δ.φ.range Δ.U
    (fun s => Φ.val io Δ.z Δ.x (fl Φ Δ.v s)) (mem_padicClosureField_and_exists_mul_mem_range h Δ) hR (fun s => val_mem_padicClosureField io (hc s) hx hy) Δ.mem
  choose bb hbb using fun i s => RingHom.mem_range.1 ((hcb i).2 s)
  refine ⟨c, bb, fun i => (hcb i).1, fun t => ?_⟩
  have := congrFun hyb t
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
  rw [this]; simp [hbb]

theorem tsum_taylor_eq_inv_factorial_mul_sum (h : Std Φ K l) {io : ℂ →+* ℂ_[p]} {k : ℕ} (Δ : Dat Φ K io k) (C : ℕ)
    (hC : ∀ s β, ‖io (MvPowerSeries.coeff β (Φ.ser Δ.z (fl Φ Δ.v s)))‖ ≤ ((β.degree : ℝ) + 2) ^ C)
    {m : ℕ} (w : Fin m → RegK Φ K) (β : Fin n →₀ ℕ) (s : Fin (2 * k) → Fin (g + g))
    (Q : (Fin (2 * k) → Fin (g + g)) → MvPolynomial (Fin m) ℤ)
    (hQ : ∀ τ : Φ.T, dy Φ β (fun τ => fl Φ Δ.v s τ) τ = ∑ t, (aeval w (Q t) : RegK Φ K).1 τ * fl Φ Δ.v t τ) :
    ∑' γ : Fin n →₀ ℕ, (∏ i, ((γ + β) i).choose (β i) : ℕ) * io (MvPowerSeries.coeff (γ + β) (Φ.ser Δ.z (fl Φ Δ.v s))) *
        ∏ i, (Δ.x i - io (Φ.y Δ.z i)) ^ γ i =
      ((∏ i, (β i).factorial : ℕ) : ℂ_[p])⁻¹ * ∑ t, Δ.φ (aeval w (Q t)) * Φ.val io Δ.z Δ.x (fl Φ Δ.v t) := by
  obtain ⟨hz, hK, ⟨hg, hn, -⟩, -⟩ := Δ.pt
  have h0 : ((∏ i, (β i).factorial : ℕ) : ℂ_[p]) ≠ 0 := by
    exact_mod_cast Finset.prod_ne_zero_iff.2 fun i _ => Nat.factorial_ne_zero _
  rw [eq_inv_mul_iff_mul_eq₀ h0, ← val_iteratedDerivative_eq_tsum h.fam io hz Δ.x (flatSection_mem_analytic h.fam Δ.v s) β]
  have e : dy Φ β (fun τ : Φ.T => fl Φ Δ.v s τ) = ∑ t, (aeval w (Q t) : RegK Φ K).1 * fun τ : Φ.T => fl Φ Δ.v t τ := by
    funext τ; rw [hQ τ]; simp [Finset.sum_apply]
  rw [e, val_ext_sum_mul h.fam io hz hn _ _ (fun t => regularSubring_le_analyticSubring h.fam (aeval w (Q t)).2) (fun t => flatSection_mem_analytic h.fam Δ.v t)
    (fun t => polynomialGrowth_of_mem_integralSeries (reg_ser h io ⟨Δ.z, hz⟩ hg (aeval w (Q t)).2)) (fun t => ?_)]
  · refine Finset.sum_congr rfl fun t _ => ?_
    have e1 : Φ.val io Δ.z Δ.x (ext Φ (aeval w (Q t) : RegK Φ K).1) = Δ.φ (aeval w (Q t)) := (Δ.eq.1 _).symm
    have e2 : Φ.val io Δ.z Δ.x (ext Φ fun τ : Φ.T => fl Φ Δ.v t τ) = Φ.val io Δ.z Δ.x (fl Φ Δ.v t) :=
      val_res h.fam io hz Δ.x _
    rw [e1, e2]
  · refine ⟨1, C, fun d => ?_⟩
    rw [ser_res h.fam _ hz, MvPowerSeries.coeff_map, one_mul]; exact hC t d

end MumfordTateTateForms.LU.S
