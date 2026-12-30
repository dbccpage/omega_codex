import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.Statements
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

namespace AbcNumberFields.Torelli.Abel.ChartCoefficient

open Complex MeasureTheory Set Filter Metric
open scoped Topology ComplexConjugate ContDiff

noncomputable def baseCoeff (S : Surf) (p q : ℤ) (a : S.C → ℂ) (P : S.C) : ℂ :=
  S.rd p q a (S.base P) (chartAt ℂ (S.base P) P)

theorem dens_mul (S : Surf) (a b : S.C → ℂ) (P : S.C) :
    S.dens (fun Q => a Q * b Q) P = baseCoeff S 1 0 a P * baseCoeff S 0 1 b P := by
  simp only [Surf.dens, baseCoeff, Surf.rd, Surf.pull, zpow_one, zpow_zero]
  ring

theorem baseCoeff_conj (S : Surf) (a : S.C → ℂ) (P : S.C) :
    baseCoeff S 0 1 (fun Q => conj (a Q)) P = conj (baseCoeff S 1 0 a P) := by
  simp only [baseCoeff, Surf.rd, Surf.pull, zpow_one, zpow_zero, map_mul, mul_one]

private theorem mem_source_base (S : Surf) (P : S.C) : P ∈ (chartAt ℂ (S.base P)).source :=
  (Surf.base_spec (S := S)).2 (S.base P) |>.2 (subset_closure (by simp))

theorem baseCoeff_eq (S : Surf) (a : S.C → ℂ) (P : S.C) :
    S.jac (S.loc (S.base P)) (chartAt ℂ (S.base P) P) ≠ 0 ∧
      baseCoeff S 1 0 a P = a P * S.jac (S.loc (S.base P)) (chartAt ℂ (S.base P) P) := by
  have hP := mem_source_base S P
  refine ⟨(Surf.param_loc (S := S) (S.base P)).jac_ne ((chartAt ℂ (S.base P)).map_source hP), ?_⟩
  simp only [baseCoeff, Surf.rd, Surf.pull, zpow_one, zpow_zero, mul_one]
  rw [show S.loc (S.base P) (chartAt ℂ (S.base P) P) = P from (chartAt ℂ (S.base P)).left_inv hP]

private theorem continuousAt_piece (S : Surf) {p q : ℤ} {a : S.C → ℂ} (h : ∀ P, S.SurfaceContDiffAt 0 p q a P)
    (Q P : S.C) (hP : P ∈ (chartAt ℂ Q).source) :
    ContinuousAt (fun R => S.rd p q a Q (chartAt ℂ Q R)) P := by
  have hz : chartAt ℂ Q P ∈ (chartAt ℂ Q).target := (chartAt ℂ Q).map_source hP
  have h1 := ((Surf.param_loc (S := S) Q).surfaceContDiffAt_iff_contDiffAt_pull (a := a) (p := p) (q := q) (n := 0) hz).1
  have e : S.loc Q (chartAt ℂ Q P) = P := (chartAt ℂ Q).left_inv hP
  rw [e] at h1
  have h2 : ContinuousAt (S.rd p q a Q) (chartAt ℂ Q P) := (h1 (h P)).continuousAt
  exact h2.comp ((chartAt ℂ Q).continuousAt hP)

theorem aestronglyMeasurable_baseCoeff {S : Surf} {p q : ℤ} {a : S.C → ℂ}
    (h : ∀ P, S.SurfaceContDiffAt 0 p q a P) : AEStronglyMeasurable (baseCoeff S p q a) S.area := by
  have hfin : (range S.base).Finite := (Surf.base_spec (S := S)).1
  have : Finite (range S.base) := hfin.to_subtype
  have hU : (⋃ Q : range S.base, S.base ⁻¹' {(Q : S.C)}) = univ := by
    ext P; simp only [mem_iUnion, mem_preimage, mem_singleton_iff, mem_univ, iff_true]
    exact ⟨⟨S.base P, mem_range_self P⟩, rfl⟩
  rw [← Measure.restrict_univ (μ := S.area), ← hU, aestronglyMeasurable_iUnion_iff]
  rintro ⟨Q, -⟩
  have hs : MeasurableSet (S.base ⁻¹' {Q}) := ((Surf.base_spec (S := S)).2 Q).1
  have hsub : S.base ⁻¹' {Q} ⊆ (chartAt ℂ Q).source :=
    subset_closure.trans ((Surf.base_spec (S := S)).2 Q).2
  have hc : ContinuousOn (fun R => S.rd p q a Q (chartAt ℂ Q R)) (S.base ⁻¹' {Q}) :=
    fun P hP => (continuousAt_piece S h Q P (hsub hP)).continuousWithinAt
  refine (hc.aestronglyMeasurable hs).congr ?_
  refine (ae_restrict_iff' hs).2 (Eventually.of_forall fun P hP => ?_)
  simp only [mem_preimage, mem_singleton_iff] at hP
  simp only [baseCoeff, hP]

private theorem norm_sq_baseCoeff (S : Surf) (a : S.C → ℂ) (P : S.C) :
    ‖baseCoeff S 1 0 a P‖ ^ 2 = ‖S.dens (fun Q => a Q * conj (a Q)) P‖ := by
  rw [dens_mul, baseCoeff_conj, norm_mul, Complex.norm_conj, sq]

theorem bounded_baseCoeff_one_zero {S : Surf} {a : S.C → ℂ} (h : ∀ P, S.SurfaceContDiffAt 0 1 0 a P) :
    ∃ A, ∀ P, ‖baseCoeff S 1 0 a P‖ ≤ A := by
  have hc : ∀ P, S.SurfaceContDiffAt 0 1 1 (fun Q => a Q * conj (a Q)) P := fun P => by
    simpa using (h P).mul (h P).conj
  obtain ⟨A, hA⟩ := Surf.dens_bdd hc
  refine ⟨A + 1, fun P => ?_⟩
  have h1 := norm_sq_baseCoeff S a P
  have h2 := hA P
  nlinarith [norm_nonneg (baseCoeff S 1 0 a P), sq_nonneg (‖baseCoeff S 1 0 a P‖ - 1)]

theorem bounded_baseCoeff_zero_one {S : Surf} {b : S.C → ℂ} (h : ∀ P, S.SurfaceContDiffAt 0 0 1 b P) :
    ∃ A, ∀ P, ‖baseCoeff S 0 1 b P‖ ≤ A := by
  obtain ⟨A, hA⟩ := bounded_baseCoeff_one_zero (a := fun Q => conj (b Q)) fun P => (h P).conj
  refine ⟨A, fun P => ?_⟩
  have e := baseCoeff_conj S (fun Q => conj (b Q)) P
  simp only [Complex.conj_conj] at e
  rw [e, Complex.norm_conj]
  exact hA P

end AbcNumberFields.Torelli.Abel.ChartCoefficient
