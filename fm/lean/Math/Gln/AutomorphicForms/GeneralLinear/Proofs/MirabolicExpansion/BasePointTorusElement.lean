import Gln.AutomorphicForms.GeneralLinear.MirabolicExpansion.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerBasePoint
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion

variable {k : Type} [Field k] [NumberField k]

theorem localComponent_unit_mul_inv (v : Pl k) (u : (Ad k)ˣ) : pv v u.val * pv v (u⁻¹).val = 1 := by
  rw [← map_mul, Units.mul_inv, map_one]

theorem localComponent_unit_ne_zero (v : Pl k) (u : (Ad k)ˣ) : pv v u.val ≠ 0 :=
  left_ne_zero_of_mul_eq_one (localComponent_unit_mul_inv v u)

theorem localComponent_unit_inv (v : Pl k) (u : (Ad k)ˣ) : pv v (u⁻¹).val = (pv v u.val)⁻¹ :=
  (inv_eq_of_mul_eq_one_right (localComponent_unit_mul_inv v u)).symm

theorem one_of_mul (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (ha1 : a ≤ 1) (hb1 : b ≤ 1) (h : a * b = 1) : a = 1 := by
  nlinarith

theorem ev_norm (hb : AdeleComponentProperties k) (u : (Ad k)ˣ) : ∀ᶠ v in cofinite, ‖pv v u.val‖ = 1 := by
  filter_upwards [hb.ae u.val, hb.ae (u⁻¹).val] with v h1 h2
  exact one_of_mul _ _ (norm_nonneg _) (norm_nonneg _) h1 h2 (by rw [← norm_mul, localComponent_unit_mul_inv, norm_one])

theorem mkU (hb : AdeleComponentProperties k) (f : ∀ v : Pl k, v.adicCompletion k) (hf : ∀ v, f v ≠ 0)
    (h1 : ∀ᶠ v in cofinite, ‖f v‖ = 1) : ∃ u : (Ad k)ˣ, pinf u.val = 1 ∧ ∀ v, pv v u.val = f v := by
  obtain ⟨x, hx0, hx⟩ := hb.ex 1 f (h1.mono fun v h => h.le)
  obtain ⟨y, hy0, hy⟩ := hb.ex 1 (fun v => (f v)⁻¹) (h1.mono fun v h => by rw [norm_inv, h, inv_one])
  have e1 : x * y = 1 := hb.ext _ _ (by rw [map_mul, hx0, hy0, map_one, mul_one]) fun v => by
    simp only [map_mul, hx, hy, map_one]
    exact mul_inv_cancel₀ (hf v)
  have e2 : y * x = 1 := by rw [mul_comm, e1]
  exact ⟨⟨x, y, e1, e2⟩, hx0, hx⟩

theorem key {K : Type} [Field K] (a d : K) (m : ℕ) (ha : a ≠ 0) (hd : d ≠ 0) :
    a * ((d * a⁻¹) ^ (m + 1) * ((d * a⁻¹) ^ m)⁻¹) = d := by
  have hr : d * a⁻¹ ≠ 0 := mul_ne_zero hd (inv_ne_zero ha)
  rw [pow_succ, mul_comm ((d * a⁻¹) ^ m), mul_inv_cancel_right₀ (pow_ne_zero _ hr), mul_comm d, ← mul_assoc,
    mul_inv_cancel₀ ha, one_mul]

theorem part1 (hb : AdeleComponentProperties k) (n : ℕ) (c : k) (D : (Ad k)ˣ) (S : Set (Pl k)) (hc : c ≠ 0) :
    ∃ t : Fin n → (Ad k)ˣ, (∀ i, i.val + 1 = n → t i = 1) ∧ ∀ S' ⊇ S,
    (∀ v ∈ S', v ∉ S → ‖pv v D.val‖ = ‖pv v (algebraMap k (Ad k) c)‖) → Base c D S' t := by
  obtain ⟨C, hCv⟩ : ∃ C : (Ad k)ˣ, C.val = algebraMap k (Ad k) c :=
    ⟨Units.map (algebraMap k (Ad k)).toMonoidHom (Units.mk0 c hc), rfl⟩
  have hev : ∀ᶠ v in cofinite, ¬ (v ∉ S ∧ ‖pv v D.val‖ ≠ ‖pv v C.val‖) := by
    filter_upwards [ev_norm hb D, ev_norm hb C] with v h1 h2
    exact fun h => h.2 (h1.trans h2.symm)
  have hr : ∀ v : Pl k, pv v D.val * (pv v C.val)⁻¹ ≠ 0 := fun v =>
    mul_ne_zero (localComponent_unit_ne_zero v D) (inv_ne_zero (localComponent_unit_ne_zero v C))
  have hu : ∀ i : Fin n, ∃ u : (Ad k)ˣ, pinf u.val = 1 ∧ ∀ v, pv v u.val =
      if (v ∉ S ∧ ‖pv v D.val‖ ≠ ‖pv v C.val‖) then (pv v D.val * (pv v C.val)⁻¹) ^ (n - 1 - i.val) else 1 := by
    intro i
    refine mkU hb _ (fun v => ?_) (hev.mono fun v h => ?_)
    · split_ifs
      · exact pow_ne_zero _ (hr v)
      · exact one_ne_zero
    · rw [if_neg h, norm_one]
  choose t ht0 ht using hu
  refine ⟨t, fun i hi => ?_, fun S' hS' hH => fun i => ⟨ht0 i, fun v hv => ?_, fun hi v hv => ?_⟩⟩
  · apply Units.ext
    apply hb.ext
    · rw [ht0, Units.val_one, map_one]
    · intro v
      rw [ht, Units.val_one, map_one]
      have : n - 1 - i.val = 0 := by omega
      rw [this, pow_zero, ite_self]
  · rw [ht, if_neg]
    rintro ⟨h1, h2⟩
    exact h2 (by rw [hCv]; exact hH v hv h1)
  · rw [rt, dif_pos hi, ← hCv, Units.val_mul, map_mul, map_mul, localComponent_unit_inv, ht, ht]
    by_cases hB : (v ∉ S ∧ ‖pv v D.val‖ ≠ ‖pv v C.val‖)
    · rw [if_pos hB, if_pos hB, show n - 1 - i.val = (n - 1 - (i.val + 1)) + 1 by omega]
      exact congrArg _ (key _ _ _ (localComponent_unit_ne_zero v C) (localComponent_unit_ne_zero v D))
    · have e : ‖pv v D.val‖ = ‖pv v C.val‖ := by
        by_contra h
        exact hB ⟨fun hs => hv (hS' hs), h⟩
      rw [if_neg hB, if_neg hB, inv_one, mul_one, mul_one, e]

end GeneralLinearForms.Proofs₂.WhittakerBasePoint
