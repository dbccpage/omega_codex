import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.TestFunctions.LastRowMatrix

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TestFunctionSupport
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals

section six
variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem val_le (hb : St_bas) {v : Pl k} (x : v.adicCompletion k) (h : ‖x‖ ≤ 1) : Valued.v x ≤ 1 := by
  have := ((((hb k).nrm v x).2.2 1).1)
  rw [norm_one, map_one] at this
  exact this.1 h

theorem val_eq (hb : St_bas) {v : Pl k} (x : v.adicCompletion k) (h : ‖x‖ = 1) : Valued.v x = 1 := by
  refine le_antisymm (val_le hb x h.le) ?_
  have := ((((hb k).nrm v 1).2.2 x).1)
  rw [norm_one, map_one] at this
  exact this.1 h.ge

theorem localPart_lastRow_apply (hm : St_mat) (v : Pl k) (x : G k m) (b : Fin m) : pv v (lastRow₄ x b) = lastRow₄ (gv v x) b :=
  (congrFun (((hm (Ad k) m).map _ (pv v)).2.2.2 x).1 b).symm

theorem infinitePart_lastRow_apply (hm : St_mat) (x : G k m) (b : Fin m) : pinf (lastRow₄ x b) = lastRow₄ (glInfiniteComponent x) b :=
  (congrFun (((hm (Ad k) m).map _ pinf).2.2.2 x).1 b).symm

theorem pv_lastRow_one (hm : St_mat) (v : Pl k) (b : Fin m) :
    pv v (lastRow₄ (1 : G k m) b) = lastRow₄ (1 : GL (Fin m) (v.adicCompletion k)) b := by
  rw [localPart_lastRow_apply hm, map_one]

theorem kappa (hb : St_bas) (hc : St_cmp) (hm : St_mat) (hm0 : 0 < m) {S : Set (Pl k)} {M' : (Ad k)ˣ}
    (hM1 : ∀ v ∈ S, ‖pv v M'.val‖ < 1) (hM2 : ∀ v, ‖pv v M'.val‖ ≤ 1) {g : G k m} (hg : IsTrivialOff S g)
    (hcut : cut M' (lastRow₄ g)) :
    ∃ κ : G k m, Near S 0 M' κ ∧ IsUnipotentFromRow (m - 1) ((jE (glInfiniteComponent (g * κ⁻¹)))⁻¹ * (g * κ⁻¹)) := by
  have hy : ∀ v b, ‖lastRow₄ (gv v g) b - lastRow₄ (1 : GL (Fin m) (v.adicCompletion k)) b‖ ≤ ‖pv v M'.val‖ := by
    intro v b
    have h1 := hcut b v
    rw [map_mul, map_sub, norm_mul, localPart_lastRow_apply hm, pv_lastRow_one hm] at h1
    have hu : ‖pv v (M'⁻¹).val‖ * ‖pv v M'.val‖ = 1 := by
      rw [← norm_mul, ← map_mul, Units.inv_mul, map_one, norm_one]
    have hpos : 0 < ‖pv v M'.val‖ := by
      rcases (norm_nonneg (pv v M'.val)).lt_or_eq with h | h
      · exact h
      · rw [← h, mul_zero] at hu; exact absurd hu zero_ne_one
    rw [eq_inv_of_mul_eq_one_left hu] at h1
    rwa [inv_mul_le_iff₀ hpos, mul_one] at h1
  have he : ∀ (v : Pl k) (b : Fin m), lastRow₄ (1 : GL (Fin m) (v.adicCompletion k)) b =
      (1 : Matrix (Fin m) (Fin m) (v.adicCompletion k)) ⟨m - 1, by omega⟩ b := by
    intro v b; rw [lastRow_eq_val_last_index hm0]; rfl
  have hyl : ∀ v ∈ S, ‖lastRow₄ (gv v g) ⟨m - 1, by omega⟩ - 1‖ < 1 := by
    intro v hv
    have := (hy v ⟨m - 1, by omega⟩).trans_lt (hM1 v hv)
    rwa [he, Matrix.one_apply_eq] at this
  have hyn : ∀ v ∈ S, ‖lastRow₄ (gv v g) ⟨m - 1, by omega⟩‖ = 1 := by
    intro v hv
    have e : lastRow₄ (gv v g) ⟨m - 1, by omega⟩ = 1 + (lastRow₄ (gv v g) ⟨m - 1, by omega⟩ - 1) := by ring
    rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact (hyl v hv).ne'), norm_one]
    exact max_eq_left (hyl v hv).le
  have hyS : ∀ v ∈ S, (LastRowReplacedIdentity hm0 (lastRow₄ (gv v g))).det ≠ 0 := by
    intro v hv h0
    rw [Am_det] at h0
    have := hyn v hv
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  let f : ∀ v : Pl k, GL (Fin m) (v.adicCompletion k) := fun v =>
    if hv : v ∈ S then GeneralLinearGroup.mkOfDetNeZero _ (hyS v hv) else 1
  have hfS : ∀ v (hv : v ∈ S), (f v).val = LastRowReplacedIdentity hm0 (lastRow₄ (gv v g)) := by
    intro v hv; simp [f, hv]
  have hfn : ∀ v ∉ S, f v = 1 := by
    intro v hv; simp [f, hv]
  have hyb : ∀ v b, ‖lastRow₄ (gv v g) b‖ ≤ 1 := by
    intro v b
    have e : lastRow₄ (gv v g) b = (lastRow₄ (gv v g) b - lastRow₄ (1 : GL (Fin m) (v.adicCompletion k)) b) +
        lastRow₄ (1 : GL (Fin m) (v.adicCompletion k)) b := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((hy v b).trans (hM2 v)) ?_)
    rw [he, Matrix.one_apply]
    split_ifs <;> simp
  have hfK : ∀ v, f v ∈ KO v m := by
    intro v
    by_cases hv : v ∈ S
    · apply MaximalCompactMembership₂.mem_maximalCompact_of_valued_entry_le_one v
      · intro a b
        apply val_le hb
        rw [hfS v hv]
        by_cases ha : a = ⟨m - 1, by omega⟩
        · subst ha; rw [Am_row]; exact hyb v b
        · simp only [LastRowReplacedIdentity, Matrix.updateRow_ne ha, Matrix.one_apply]
          split_ifs <;> simp
      · apply val_eq hb
        rw [hfS v hv, Am_det]
        exact hyn v hv
    · rw [hfn v hv]; exact one_mem _
  obtain ⟨κ, hκ1, hκ2⟩ := (hc k m).ex 1 f (Filter.Eventually.of_forall hfK)
  refine ⟨κ, ⟨?_, fun v hv => by rw [hκ2, hfn v hv], fun v => ⟨by rw [hκ2]; exact hfK v, fun a b => ?_⟩⟩, ?_⟩
  · rw [hκ1]; simp
  · rw [hκ2]
    by_cases hv : v ∈ S
    · rw [hfS v hv, Am_sub]
      split_ifs with ha
      · have := hy v b
        rwa [he, ← ha] at this
      · simp
    · rw [hfn v hv]; simp
  · apply (((hm (Ad k) m).z0 _).2.2.2.2.2.1 hm0).2
    funext b
    apply (hb k).ext
    · rw [infinitePart_lastRow_apply hm, infinitePart_lastRow_apply hm, map_mul, map_inv, ((hc k m).jE _).1, inv_mul_cancel, map_one]
    · intro v
      rw [localPart_lastRow_apply hm, localPart_lastRow_apply hm, map_mul, map_inv, ((hc k m).jE _).2 v, inv_one, one_mul, map_mul, map_inv, hκ2,
        map_one]
      by_cases hv : v ∈ S
      · have e1 : lastRow₄ (gv v g) = lastRow₄ (f v) := by
          rw [lastRow_eq_val_last_index hm0 (f v), hfS v hv, Am_row]
        rw [(hm _ m).lrow, e1, ← (hm _ m).lrow, mul_inv_cancel]
      · rw [hg v hv, hfn v hv, inv_one, mul_one]

end six

end GeneralLinearForms.Proofs₂.TestFunctionSupport
