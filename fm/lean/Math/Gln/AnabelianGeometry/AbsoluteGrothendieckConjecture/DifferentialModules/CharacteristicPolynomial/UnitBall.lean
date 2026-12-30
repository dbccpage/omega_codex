import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.CharacteristicPolynomial.Basic

namespace AbsoluteGrothendieck.DifferentialModuleFamily
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] {μ0 : ℝ} {r : ℕ}

def pointValuationRing₂ (y : Point CC μ0 r) : ValuationSubring y.Ψ where
  toSubring := AbsoluteGrothendieck.ultrametricUnitBallSubring y.Ψ
  mem_or_inv_mem' x := by
    rcases le_or_gt ‖x‖ 1 with h | h
    · exact Or.inl h
    · right
      change ‖x⁻¹‖ ≤ 1
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ h.le

theorem mem_pointValuationRing_iff (y : Point CC μ0 r) {x : y.Ψ} : x ∈ pointValuationRing₂ y ↔ ‖x‖ ≤ 1 := Iff.rfl

theorem pointValuationRing_smul_def (y : Point CC μ0 r) (a : pointValuationRing₂ y) (v : Fin r → y.Ψ) : a • v = a.1 • v := rfl

theorem eq_sum_equivFun_smul_basis (y : Point CC μ0 r) (W : Submodule y.Ψ (Fin r → y.Ψ)) {d : ℕ}
    (e : Module.Basis (Fin d) y.Ψ W) (w : Fin r → y.Ψ) (hw : w ∈ W) :
    w = ∑ i, e.equivFun ⟨w, hw⟩ i • (e i : Fin r → y.Ψ) := by
  have h := congrArg Subtype.val (e.sum_equivFun ⟨w, hw⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul] at h
  exact h.symm

theorem mem_span_basis_of_norm_small (y : Point CC μ0 r) (W : Submodule y.Ψ (Fin r → y.Ψ)) {d : ℕ}
    (e : Module.Basis (Fin d) y.Ψ W) : ∃ c : ℝ, 0 < c ∧ ∀ w ∈ W, ‖w‖ ≤ c →
      w ∈ Submodule.span (pointValuationRing₂ y) (Set.range fun i => (e i : Fin r → y.Ψ)) := by
  haveI : FiniteDimensional y.Ψ W := Module.Finite.of_basis e
  set f := LinearMap.toContinuousLinearMap (e.equivFun : W →ₗ[y.Ψ] (Fin d → y.Ψ)) with hf
  refine ⟨(‖f‖ + 1)⁻¹, by positivity, fun w hw hwc => ?_⟩
  have hco : ∀ i, ‖e.equivFun ⟨w, hw⟩ i‖ ≤ 1 := by
    intro i
    have h1 : ‖e.equivFun ⟨w, hw⟩ i‖ ≤ ‖f ⟨w, hw⟩‖ := norm_le_pi_norm (f ⟨w, hw⟩) i
    have h2 : ‖f ⟨w, hw⟩‖ ≤ ‖f‖ * ‖w‖ := f.le_opNorm ⟨w, hw⟩
    have h3 : ‖f‖ * ‖w‖ ≤ ‖f‖ * (‖f‖ + 1)⁻¹ := mul_le_mul_of_nonneg_left hwc (norm_nonneg _)
    have h4 : ‖f‖ * (‖f‖ + 1)⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ (by positivity)]; linarith
    linarith
  rw [eq_sum_equivFun_smul_basis y W e w hw]
  refine Submodule.sum_mem _ fun i _ => ?_
  have : e.equivFun ⟨w, hw⟩ i • (e i : Fin r → y.Ψ) =
      (⟨e.equivFun ⟨w, hw⟩ i, hco i⟩ : pointValuationRing₂ y) • (e i : Fin r → y.Ψ) := rfl
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem free_of_finite_pointValuationRing (y : Point CC μ0 r) (LL : Submodule (pointValuationRing₂ y) (Fin r → y.Ψ))
    [Module.Finite (pointValuationRing₂ y) LL] : Module.Free (pointValuationRing₂ y) LL := by
  have htors : Submodule.torsion (pointValuationRing₂ y) LL = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_torsion_iff] at hx
    obtain ⟨a, ha⟩ := hx
    rw [Submodule.mem_bot]
    have ha0 : (a : pointValuationRing₂ y) ≠ 0 := nonZeroDivisors.ne_zero a.2
    have ha0' : (a : pointValuationRing₂ y).1 ≠ 0 := fun h => ha0 (Subtype.ext h)
    have h2 : (a : pointValuationRing₂ y).1 • (x : Fin r → y.Ψ) = 0 := congrArg Subtype.val ha
    exact Subtype.ext ((smul_eq_zero.mp h2).resolve_left ha0')
  haveI : Module.Flat (pointValuationRing₂ y) LL := (Module.Flat.flat_iff_torsion_eq_bot_of_isBezout).mpr htors
  exact Module.free_of_flat_of_isLocalRing

end
end AbsoluteGrothendieck.DifferentialModuleFamily
