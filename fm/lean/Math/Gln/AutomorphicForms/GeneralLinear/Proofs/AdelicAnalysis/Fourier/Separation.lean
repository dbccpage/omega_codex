import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Fourier.TraceDual

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdelicFourierSeparation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis

theorem main : St_bas → St_sa → St_psi → St_dif → St_sep := by
  intro hB hS hP hD k _ _ x hx
  have B := hB k
  obtain ⟨padd, -, pcont, ptriv, pitg⟩ := hP k
  obtain ⟨D, -, -, hDv⟩ := hD k
  have p0 : psi (0 : Ad k) = 1 := by simpa using ptriv 0
  obtain ⟨ξ0, hξ0, -⟩ := (hS k).1 x
  obtain ⟨x1, hx1d⟩ : ∃ x1, x1 = algebraMap k (Ad k) ξ0 + x := ⟨_, rfl⟩
  have hx1i : IsIntegralAdele₂ x1 := by rw [hx1d]; exact hξ0.2
  have hx1 : ∀ ξ : k, psi (algebraMap k _ ξ * x1) = 1 := fun ξ => by
    rw [hx1d, mul_add, padd, ← map_mul, ptriv, hx, one_mul]
  have mulItg : ∀ a b : Ad k, IsIntegralAdele₂ a → IsIntegralAdele₂ b → IsIntegralAdele₂ (a * b) := fun a b ha hb v => by
    rw [map_mul, norm_mul]; exact mul_le_one₀ (ha v) (norm_nonneg _) (hb v)
  have oItg : ∀ o : 𝓞 k, IsIntegralAdele₂ (algebraMap k (Ad k) (o : k)) := fun o => (B.alg o).2.2.mpr ⟨o, rfl⟩
  obtain ⟨η, hη⟩ := dual (y := pinf x1)
    (fun o => exists_trace_eq_int_of_archAddChar_eq_one (by rw [← (B.alg o).1, ← pitg _ (oItg o), ptriv]))
    (fun o => exists_trace_eq_int_of_archAddChar_eq_one (by rw [← (B.alg o).1, ← map_mul, ← pitg _ (mulItg _ _ (oItg o) hx1i), hx1]))
  obtain ⟨x2, hx2d⟩ : ∃ x2, x2 = x1 - algebraMap k (Ad k) η := ⟨_, rfl⟩
  have hx2 : ∀ ξ : k, psi (algebraMap k _ ξ * x2) = 1 := fun ξ => by
    have e : algebraMap k (Ad k) ξ * x2 + algebraMap k _ (ξ * η) = algebraMap k _ ξ * x1 := by
      rw [map_mul, hx2d]; ring
    have h := congrArg psi e
    rw [padd, ptriv, mul_one, hx1] at h; exact h
  have hp2 : pinf x2 = 0 := by rw [hx2d, map_sub, (B.alg η).1, hη, sub_self]
  have hall : ∀ a : Ad k, psi (a * x2) = 1 := by
    intro a
    refine ((hS k).2.2.2.2.1).induction_on (p := fun a => psi (a * x2) = 1) a
      (isClosed_eq (pcont.comp (continuous_mul_const x2)) continuous_const) ?_
    rintro ⟨ξ, t⟩
    have h0 : infiniteInclusion t * x2 = 0 := B.ext _ _ (by rw [map_mul, hp2, mul_zero, map_zero])
      (fun v => by rw [map_mul, (B.infiniteEmbeddingComponents t).2 v, zero_mul, map_zero])
    show psi ((algebraMap k (Ad k) ξ + infiniteInclusion t) * x2) = 1
    rw [add_mul, padd, hx2, h0, p0, mul_one]
  have hev : ∀ (v : Pl k) (c : v.adicCompletion k), ev v c * x2 = ev v (c * pv v x2) := fun v c =>
    B.ext _ _ (by rw [map_mul, (B.ev v c).1, zero_mul, (B.ev v _).1]) (fun w => by
      by_cases hw : w = v
      · subst hw; rw [map_mul, (B.ev w c).2.1, (B.ev w _).2.1]
      · rw [map_mul, (B.ev v c).2.2 w hw, zero_mul, (B.ev v _).2.2 w hw])
  have hloc : ∀ v : Pl k, pv v x2 = 0 := by
    intro v
    by_contra hz
    obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer k
    have e := v.valuedAdicCompletion_eq_valuation' π
    have hne : (π : v.adicCompletion k) ≠ 0 := by
      intro h; rw [h, map_zero, hπ] at e; exact WithZero.exp_ne_zero e.symm
    have hlt : ‖(π : v.adicCompletion k)‖ < 1 := by
      have h1 := ((B.nrm v (1 : v.adicCompletion k)).2.2 (π : v.adicCompletion k)).1
      rw [norm_one] at h1
      by_contra hc; push Not at hc
      have h2 := h1.mp hc
      rw [e, hπ, map_one, ← WithZero.exp_zero, WithZero.exp_le_exp] at h2
      omega
    have hY : ¬ ‖(π : v.adicCompletion k)⁻¹‖ ≤ 1 := by
      rw [norm_inv]; exact not_le.mpr (one_lt_inv_iff₀.mpr ⟨norm_pos_iff.mpr hne, hlt⟩)
    apply hY
    refine (hDv v _).mp fun t _ => ?_
    have h3 := hall (D.val * ev v ((π : v.adicCompletion k)⁻¹ * t * (pv v x2)⁻¹))
    rwa [show D.val * ev v ((π : v.adicCompletion k)⁻¹ * t * (pv v x2)⁻¹) * x2 =
      D.val * (ev v ((π : v.adicCompletion k)⁻¹ * t * (pv v x2)⁻¹) * x2) from mul_assoc _ _ _, hev,
      inv_mul_cancel_right₀ hz] at h3
  have hx20 : x2 = 0 := B.ext _ _ (by rw [hp2, map_zero]) (fun v => by rw [hloc, map_zero])
  refine ⟨η - ξ0, ?_⟩
  rw [hx2d, hx1d] at hx20
  rw [map_sub]
  linear_combination -hx20

end GeneralLinearForms.Proofs₂.AdelicFourierSeparation
