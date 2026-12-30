import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.Freeness.WedgeMap
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.Wedge
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.Nonpersistence.FieldDescent

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.OneCuspConstantClasses
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.Top AbsoluteGrothendieck.ConstantClassPlane.Free AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel Matrix
noncomputable section

theorem mem_span_image_of_coeff_eq_zero {K K' : Type} [Field K] [Field K'] (φ : K →+* K') {R : ℕ} (m : ℕ) (P : Submodule K (Fin R → PowerSeries K))
    (w : Fin R → PowerSeries K') (hw : w ∈ Submodule.span K' (mapSeriesVector φ '' (P : Set (Fin R → PowerSeries K))))
    (h0 : ∀ r, PowerSeries.coeff m (w r) = 0) :
    w ∈ Submodule.span K' (mapSeriesVector φ '' {v | v ∈ P ∧ ∀ r, PowerSeries.coeff m (v r) = 0}) := by
  classical
  letI := φ.toAlgebra
  obtain ⟨n, c, g, rfl⟩ := Submodule.mem_span_set'.mp hw
  choose v hv hv' using fun i => (g i).2
  let b := Module.Basis.ofVectorSpace K K'
  let S := Finset.univ.biUnion fun i => (b.repr (c i)).support
  have hc : ∀ i, c i = ∑ a ∈ S, φ (b.repr (c i) a) * b a := fun i => by
    conv_lhs => rw [← b.linearCombination_repr (c i)]
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _
      (Finset.subset_biUnion_of_mem (fun i => (b.repr (c i)).support) (Finset.mem_univ i)) _ (by simp)]
    rfl
  have hs : ∑ i, c i • (g i : Fin R → PowerSeries K') = ∑ a ∈ S, b a • mapSeriesVector φ (∑ i, b.repr (c i) a • v i) := by
    simp only [Φ_comb, Finset.smul_sum, smul_smul, hv']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_smul]
    conv_lhs => rw [hc i]
    simp only [mul_comm]
  rw [hs] at h0 ⊢
  refine Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,
    ⟨Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hv i), fun r => ?_⟩, rfl⟩)
  refine linearIndependent_iff'.mp b.linearIndependent S
    (fun a => PowerSeries.coeff m ((∑ i, b.repr (c i) a • v i) r)) ?_ a ha
  rw [← h0 r, Finset.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Pi.smul_apply, PowerSeries.smul_eq_C_mul, PowerSeries.coeff_C_mul, mul_comm, mapSeriesVector, PowerSeries.coeff_map]
  rfl

variable {p : ℕ} [Fact p.Prime] {h R : ℕ}

theorem ce_memKerY (D : ConstantClassModuloVectorData p h R) (w : Fin (R * R) → PowerSeries D.K) :
    w ∈ D.WedgeVanishingKernel ↔ w ∈ D.Kx ∧ ∀ r, PowerSeries.coeff 1 (w r) = 0 := by
  refine ⟨fun hw => ?_, fun hw => Submodule.subset_span hw⟩
  induction hw using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact ⟨zero_mem _, fun r => by simp⟩
  | add x y _ _ hx hy => exact ⟨add_mem hx.1 hy.1, fun r => by simp [hx.2 r, hy.2 r]⟩
  | smul a x _ hx => exact ⟨Submodule.smul_mem _ _ hx.1, fun r => by simp [hx.2 r]⟩

theorem coeff_zero_cu0 (D : ConstantClassModuloVectorData p h R) (r : Fin R) : PowerSeries.coeff 0 (D.cu0 r) = 0 := by
  rw [ConstantClassModuloVectorData.cu0, D.classVectorEqSum, map_sum, map_sum]
  simp only [map_mul, restrictYZero_planeConst, PB.br, restrictYZero_planeExp, PowerSeries.coeff_C_mul, coeff_expSeries_eq_pow_div_factorial₂, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
  rw [← map_sum, ← map_sum, D.nn_0, map_zero, map_zero]

theorem exists_coeff_one_cu0_ne_zero (D : ConstantClassModuloVectorData p h R) : ∃ r, PowerSeries.coeff 1 (D.cu0 r) ≠ 0 := by
  classical
  by_contra h0
  push Not at h0
  have hβ : ∀ s : Finset (Fin h → ℤ_[p]), ∀ c : (Fin h → ℤ_[p]) → ℤ_[p],
      D.β (∑ a ∈ s, c a • a) = ∑ a ∈ s, D.io (GaussFieldAbelConverse.zc p (c a)) * D.β a := by
    intro s c
    induction s using Finset.induction_on with
    | empty => simpa using fr_β0 D.toPB
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, D.lp_βa, ih, (D.β_smul _ _).1]
  refine D.omegaLinearIndependent.ne_zero ⟨0, D.h_pos⟩ (funext fun r => ?_)
  have h1 := h0 r
  rw [ConstantClassModuloVectorData.cu0, D.classVectorEqSum, map_sum, map_sum] at h1
  simp only [map_mul, restrictYZero_planeConst, PB.br, restrictYZero_planeExp, PowerSeries.coeff_C_mul, coeff_expSeries_eq_pow_div_factorial₂, pow_one,
    Nat.factorial_one, Nat.cast_one, div_one] at h1
  have h2 := congrFun (D.β_inj ((hβ _ _).trans (h1.trans (fr_β0 D.toPB).symm))) ⟨0, D.h_pos⟩
  simpa [Finset.sum_apply] using h2

variable {K : Type} [Field K] {c v : Fin R → PowerSeries K}

theorem coeff_one_wedge_entry (h0 : ∀ r, PowerSeries.coeff 0 (c r) = 0) (i j : Fin R) :
    PowerSeries.coeff 1 (v i * c j - v j * c i) =
      PowerSeries.coeff 0 (v i) * PowerSeries.coeff 1 (c j) - PowerSeries.coeff 0 (v j) * PowerSeries.coeff 1 (c i) := by
  simp only [map_sub, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, Finset.sum_cons, Finset.Nat.antidiagonal_zero,
    Finset.map_singleton, Finset.sum_singleton, Function.Embedding.coe_prodMap, Prod.map_fst, Prod.map_snd,
    Function.Embedding.refl_apply, h0, mul_zero, add_zero, zero_add]

theorem exists_X_smul_mem_span_constantCoeff_eq (h0 : ∀ r, PowerSeries.coeff 0 (c r) = 0) {j : Fin R} (h1 : PowerSeries.coeff 1 (c j) ≠ 0)
    (hv : ∀ q, PowerSeries.coeff 1 (wg c v q) = 0) : ∃ u : Fin R → PowerSeries K,
      (PowerSeries.X : PowerSeries K) • u ∈ Submodule.span (PowerSeries K) {c} ∧
      ∀ r, PowerSeries.constantCoeff (v r) = PowerSeries.constantCoeff (u r) := by
  have h2 : ∀ r, ∃ u, c r = PowerSeries.X * u := fun r =>
    PowerSeries.X_dvd_iff.mpr (by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, h0])
  choose u hu using h2
  refine ⟨(PowerSeries.C (PowerSeries.coeff 0 (v j) / PowerSeries.coeff 1 (c j)) : PowerSeries K) • u, ?_, fun r => ?_⟩
  · rw [smul_comm, show (PowerSeries.X : PowerSeries K) • u = c from funext fun r => (hu r).symm]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · have h3 := hv (finProdFinEquiv (r, j))
    rw [wedge_finProdFinEquiv₂, coeff_one_wedge_entry h0, hu r, PowerSeries.coeff_succ_X_mul] at h3
    rw [Pi.smul_apply, smul_eq_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_C_mul, div_mul_eq_mul_div, eq_div_iff h1]
    exact sub_eq_zero.mp h3

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.OneCuspConstantClasses
