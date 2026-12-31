import Gln.AutomorphicForms.GeneralLinear.RankinSelbergFunctionalEquation.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.Preparation.AdaptedModulusLemmas
import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.WhittakerFunctions.UnramifiedCharacter
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.WhittakerGrowth.ProductBounds

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Nat

noncomputable section
namespace GeneralLinearForms.Proofs₂.IdeleOfInteger
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.Proofs₂.WhittakerBasePoint GeneralLinearForms.Proofs₂.RankinSelbergAdaptedModulus

variable {k : Type} [Field k] [NumberField k]

theorem c_le (hb : AdeleComponentProperties k) (v : Pl k) (j : ℕ) : ‖(j : v.adicCompletion k)‖ ≤ 1 := by
  have := integral_natCast_adele hb j v; rwa [map_natCast] at this

theorem c_pos (v : Pl k) {j : ℕ} (hj : j ≠ 0) : 0 < ‖(j : v.adicCompletion k)‖ := by
  rw [norm_pos_iff, ← map_natCast (algebraMap k (v.adicCompletion k))]
  exact (map_ne_zero _).2 (Nat.cast_ne_zero.2 hj)

theorem c_dvd (hb : AdeleComponentProperties k) (v : Pl k) {i j : ℕ} (h : i ∣ j) : ‖(j : v.adicCompletion k)‖ ≤ ‖(i : v.adicCompletion k)‖ := by
  obtain ⟨t, rfl⟩ := h
  rw [Nat.cast_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (c_le hb v t)

theorem key (hb : AdeleComponentProperties k) (v : Pl k) (n K₁ N : ℕ) (d : ℝ) (hd : ‖(K₁ : v.adicCompletion k)‖ * d ≤ 1)
    (h : ‖((2 * (n ! * K₁) ^ 2 * N : ℕ) : v.adicCompletion k)‖ < 1) :
    ‖((2 * (n ! * K₁) ^ 2 * N : ℕ) : v.adicCompletion k)‖ * d < ‖((n ! : ℕ) : v.adicCompletion k)‖ := by
  have e1 : 2 * (n ! * K₁) ^ 2 * N = (2 * (n ! * K₁) * N) * (n ! * K₁) := by ring
  have hQ : ‖((2 * (n ! * K₁) * N : ℕ) : v.adicCompletion k)‖ < 1 := by
    by_contra hc
    have h1 : ‖((2 * (n ! * K₁) * N : ℕ) : v.adicCompletion k)‖ ≤ ‖((n ! * K₁ : ℕ) : v.adicCompletion k)‖ :=
      c_dvd hb v ⟨2 * N, by ring⟩
    rw [e1, Nat.cast_mul, norm_mul] at h
    push Not at hc
    nlinarith
  have hp := c_pos v (Nat.factorial_ne_zero n)
  rw [e1, Nat.cast_mul, Nat.cast_mul (n !), norm_mul, norm_mul]
  calc _ = ‖((2 * (n ! * K₁) * N : ℕ) : v.adicCompletion k)‖ * ‖((n ! : ℕ) : v.adicCompletion k)‖ * (‖(K₁ : v.adicCompletion k)‖ * d) := by ring
    _ ≤ ‖((2 * (n ! * K₁) * N : ℕ) : v.adicCompletion k)‖ * ‖((n ! : ℕ) : v.adicCompletion k)‖ :=
      mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hd
    _ < _ := mul_lt_of_lt_one_left hp hQ

theorem mkM (hl : IdeleLogNormProperties k) (m : ℕ) (hm : m ≠ 0) : ∃ M : (Ad k)ˣ, pinf M.val = 1 ∧ (∀ v, pv v M.val = (m : v.adicCompletion k)) ∧
    ln M = -(Module.finrank ℚ k * Real.log m) := by
  have hm0 : (m : k) ≠ 0 := Nat.cast_ne_zero.2 hm
  have hmR : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hd : (Module.finrank ℚ k : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := k)).ne'
  set K : (Ad k)ˣ := Units.map (algebraMap k (Ad k)).toMonoidHom (Units.mk0 _ hm0) with hKd
  have hK : K.val = (m : Ad k) := by simp [hKd]
  have hlK : ln K = 0 := hl.rat _
  set x : ℝ := -(Module.finrank ℚ k * Real.log m) with hx
  obtain ⟨z1, z2, z3⟩ := hl.zr x
  have hex : Real.exp (x / Module.finrank ℚ k) = (m : ℝ)⁻¹ := by
    rw [hx, neg_div, mul_div_cancel_left₀ _ hd, Real.exp_neg, Real.exp_log hmR]
  refine ⟨K * zr k x, ?_, fun v => ?_, by rw [hl.mul, hlK, z1, zero_add]⟩
  · rw [Units.val_mul, map_mul, z2, hK, map_natCast, hex, ← map_natCast (algebraMap ℝ (EE k)) m, ← map_mul,
      mul_inv_cancel₀ hmR.ne', map_one]
  · rw [Units.val_mul, map_mul, z3, mul_one, hK, map_natCast]

theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_q3 → ConverseTheoremPreliminaries.St_base → RankinSelbergIntegrals.ExtensionEmbeddingPropertiesHold → LevelFunctionalEquation.St_set := by
  intro _ hq3 hB _ k _ _ n
  have hb := hB.bas k
  have hl := hB.ln k
  obtain ⟨D₀, hD₀⟩ := hB.dif k
  obtain ⟨K₁, hK₁, hDi⟩ := hb.den D₀.val
  have hKD : ∀ D, IsDif D → ∀ v : Pl k, ‖(K₁ : v.adicCompletion k)‖ * ‖pv v D.val‖ ≤ 1 := fun D hD v => by
    have := hDi v
    rw [map_mul, map_natCast, norm_mul] at this
    exact (mul_le_mul_of_nonneg_left (GeneralLinearForms.Proofs₂.UnramifiedAdditiveCharacterProof.dif_le hb v hD hD₀) (norm_nonneg _)).trans this
  have hK0 : (n ! * K₁) ^ 2 ≠ 0 := pow_ne_zero _ (mul_ne_zero (Nat.factorial_ne_zero n) hK₁)
  refine ⟨(n ! * K₁) ^ 2, hK0, fun N hN => ?_⟩
  have hP0 : 2 * (n ! * K₁) ^ 2 * N ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hK0) hN
  have hP2 : 2 ≤ 2 * (n ! * K₁) ^ 2 * N := by
    have := Nat.pos_of_ne_zero (mul_ne_zero hK0 hN)
    rw [mul_assoc]; omega
  obtain ⟨S, hS, -⟩ := hq3 k ((2 * (n ! * K₁) ^ 2 * N : ℕ) : 𝓞 k) (Nat.cast_ne_zero.2 hP0)
  obtain ⟨M, hM1, hMv, hMl⟩ := mkM hl _ hP0
  have hlt : ∀ v, v ∈ S ↔ ‖((2 * (n ! * K₁) ^ 2 * N : ℕ) : v.adicCompletion k)‖ < 1 := fun v => by
    rw [hS, ← GeneralLinearForms.Proofs₂.WhittakerLevelInvariance.mem_iff hB.bas, map_natCast]
  have hoff : ∀ v ∉ S, ‖((2 * (n ! * K₁) ^ 2 * N : ℕ) : v.adicCompletion k)‖ = 1 := fun v hv =>
    le_antisymm (c_le hb v _) (not_lt.1 fun h => hv ((hlt v).2 h))
  have hmd : IsModulus₂ (S : Set (Pl k)) M := ⟨hM1, fun v => by rw [hMv]; exact c_le hb v _, fun v hv => by
    rw [hMv]; exact hoff v (by simpa using hv)⟩
  have hlog : 0 < Real.log ((2 * (n ! * K₁) ^ 2 * N : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast hP2)
  have hdp : (0 : ℝ) < Module.finrank ℚ k := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := k))
  have hne : S.Nonempty := by
    by_contra h
    have h1 := hl.fin M S hM1 (fun v hv => hmd.2.2 v (by simpa using hv))
    rw [Finset.not_nonempty_iff_eq_empty.1 h, Finset.sum_empty, hMl] at h1
    nlinarith [mul_pos hdp hlog]
  refine ⟨S, M, ⟨hP2, hS⟩, ⟨hne, hmd, fun D hD v hv => ?_⟩, ⟨one_ne_zero, fun D hD u hu => ?_⟩, fun D hD u hu i hi hin => ?_,
    fun v _ => hMv v, by rw [hMl, neg_neg]⟩
  · rw [hMv]
    exact (key hb v n K₁ N _ (hKD D hD v) ((hlt v).1 hv)).trans_le (c_le hb v _)
  · rw [map_one, map_one, norm_one]
    have h1 : (1 : ℝ) ≤ ‖(K₁ : u.adicCompletion k)‖ := by
      rw [← hoff u (by simpa using hu)]
      exact c_dvd hb u ⟨2 * n ! ^ 2 * K₁ * N, by ring⟩
    have h2 := hKD D hD u
    have h3 := hD.2.1 u
    rw [localComponent_unit_inv, norm_inv] at h3
    have h4 : 0 < ‖pv u D.val‖ := norm_pos_iff.2 (localComponent_unit_ne_zero u D)
    have h5 : 1 ≤ ‖pv u D.val‖ := by
      rwa [inv_le_one₀ h4] at h3
    nlinarith
  · rw [hMv]
    exact (key hb u n K₁ N _ (hKD D hD u) ((hlt u).1 hu)).trans_le (c_dvd hb u (Nat.dvd_factorial hi hin))

end GeneralLinearForms.Proofs₂.IdeleOfInteger
