import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.KoszulLine.FibreEigenvectors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.KoszulLine.TorsionTranslation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.Statements

namespace AbsoluteGrothendieck.OpenSubgroupModule.KoszulLine
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.TransportRankOne.Res AbsoluteGrothendieck.TransportRankOne.Fl MvPowerSeries
open AbsoluteGrothendieck.L0 (shift dZ)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m : ℕ} (M : Dat p)
  {io : ℂ_[p] →+* CC} {β : Fin (m + 1) → (Fin M.h → ℤ_[p]) → CC} {w : Fin (m + 1) → ℤ} {ζ : Fin M.h → ℂ_[p]}

theorem k1_T_mem (i j : Fin M.R) : M.T i j ∈ polydiscFunctionSubring p M.h := fun r hr => M.T_hol r hr i j

theorem k1_pair (hζ : IsPrimePowerTorsionPoint p ζ) {ι : Type} [Fintype ι] {a b : ι → padicComplexPowerSeries p M.h} (ha : ∀ i, a i ∈ polydiscFunctionSubring p M.h)
    (hb : ∀ i, b i ∈ polydiscFunctionSubring p M.h) : onL io β (shift p ζ (∑ i, a i * b i)) =
      ∑ i, onL io β (shift p ζ (a i)) * onL io β (shift p ζ (b i)) := by
  rw [k1_sh_sum hζ fun i => mul_mem (ha i) (hb i), onL_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [k1_sh_mul hζ (ha i) (hb i), onL_mul]

theorem k1_sh_zero : onL io β (shift p ζ 0) = 0 := by
  rw [← map_zero (C : ℂ_[p] →+* padicComplexPowerSeries p M.h), torsionShift_C, map_zero, onL_zero]

theorem torsionLeaf_sum_sen_mul_d_eq_euler (hT : M.Tan io β w) (hζ : IsPrimePowerTorsionPoint p ζ) (r : Fin M.R) :
    ∑ l, (M.lfF (shift p ζ) io β w).T l r * (M.lfF (shift p ζ) io β w).d l =
      WeightedEulerOperator w ((M.lfF (shift p ζ) io β w).d r) := by
  have h := congrArg (fun g => onL io β (shift p ζ g)) (M.d_th r)
  rw [k1_pair M hζ (fun l => k1_T_mem M l r) (fun l => baseChange_mem_convergentSeries _), (shift_senDerivation_comm hζ _ (baseChange_mem_convergentSeries _)).2,
    leafRestriction_discEuler_of_tangent M hT] at h
  exact h

theorem torsionLeaf_sum_relation_mul_d_eq_zero (hζ : IsPrimePowerTorsionPoint p ζ) (k : Fin M.f) :
    ∑ r, (M.lfF (shift p ζ) io β w).ρ k r * (M.lfF (shift p ζ) io β w).d r = 0 := by
  have h := congrArg (fun g => onL io β (shift p ζ (zA p g))) (M.d_ρ k)
  simp only [dZ, map_sum, map_mul, map_zero] at h
  rw [k1_pair M hζ (fun l => baseChange_mem_convergentSeries _) (fun l => baseChange_mem_convergentSeries _), k1_sh_zero] at h
  exact h

theorem torsionLeaf_exists_row_relation_eq_ite_d (hζ : IsPrimePowerTorsionPoint p ζ) (r : Fin M.R) (k : Fin M.f) : ∃ u : Fin M.R → PS m CC, ∀ l,
    ∑ i, u i * (M.lfF (shift p ζ) io β w).ρ l i = if l = k then (M.lfF (shift p ζ) io β w).d r else 0 := by
  obtain ⟨u, hu⟩ := M.ρ_uni r k
  refine ⟨fun i => onL io β (shift p ζ (zA p (u i))), fun l => ?_⟩
  have h := congrArg (fun g => onL io β (shift p ζ (zA p g))) (hu l)
  simp only [map_sum, map_mul] at h
  rw [k1_pair M hζ (fun l => baseChange_mem_convergentSeries _) (fun l => baseChange_mem_convergentSeries _)] at h
  split_ifs at h ⊢
  · exact h
  · rw [map_zero, k1_sh_zero] at h
    exact h

theorem torsionLeaf_relation_eigenvector (hT : M.Tan io β w) (hζ : IsPrimePowerTorsionPoint p ζ) (k : Fin M.f) : ∃ μ : PS m CC, constantCoeff μ = 1 ∧
    ∀ r, WeightedEulerOperator w ((M.lfF (shift p ζ) io β w).ρ k r) +
      ∑ l, (M.lfF (shift p ζ) io β w).T r l * (M.lfF (shift p ζ) io β w).ρ k l =
        μ * (M.lfF (shift p ζ) io β w).ρ k r := by
  obtain ⟨a, ha⟩ := M.ρ_th k
  refine ⟨onL io β (1 + ∑ j, C (a j) * logOneAddX₂ p j), ?_, fun r => ?_⟩
  · simp [onL_constantCoeff, AbsoluteGrothendieck.W71.Sn.constantCoeff_log_coordinate]
  have h := congrArg (fun g => onL io β (shift p ζ g)) (ha r)
  simp only [Matrix.mulVec, dotProduct] at h
  rw [k1_sh_add hζ (shift_senDerivation_comm hζ _ (baseChange_mem_convergentSeries _)).1 (sum_mem fun l _ => mul_mem (k1_T_mem M r l) (baseChange_mem_convergentSeries _)),
    onL_add, k1_pair M hζ (fun l => k1_T_mem M r l) (fun l => baseChange_mem_convergentSeries _), (shift_senDerivation_comm hζ _ (baseChange_mem_convergentSeries _)).2,
    leafRestriction_discEuler_of_tangent M hT, k1_sh_mul hζ (add_mem (one_mem _) (shift_sum_log_of_torsion hζ a).1) (baseChange_mem_convergentSeries _),
    k1_sh_add hζ (one_mem _) (shift_sum_log_of_torsion hζ a).1, (shift_sum_log_of_torsion hζ a).2, ← map_one (C : ℂ_[p] →+* padicComplexPowerSeries p M.h),
    torsionShift_C, map_one, onL_mul] at h
  exact h

theorem k1_d_eq (hT : M.Tan io β w) (hζ : IsPrimePowerTorsionPoint p ζ) (r : Fin M.R) : (M.lfF (shift p ζ) io β w).d r =
    C (io (k1_chi ζ (M.δ r))) * (ex fun i => β i (M.δ r)) - 1 := by
  show onL io β (shift p ζ _) = _
  rw [k1_sh_d hζ, onL_sub, onL_mul, onL_C, tan_th M hT, onL_one]

theorem k1_d_unit (hT : M.Tan io β w) (hζ : IsPrimePowerTorsionPoint p ζ) (h1 : ζ ≠ 1) :
    ∃ r, constantCoeff ((M.lfF (shift p ζ) io β w).d r) ≠ 0 := by
  obtain ⟨r, hr⟩ := k1_chi_ne hζ h1 M.δ_span
  refine ⟨r, fun h => hr (io.injective ?_)⟩
  rw [k1_d_eq M hT hζ, map_sub, map_mul, constantCoeff_C, constantCoeff_expSeries₃, mul_one, map_one, sub_eq_zero] at h
  rw [h, map_one]

theorem k1_beta_ne (hT : M.Tan io β w) (i : Fin (m + 1)) : ∃ r, β i (M.δ r) ≠ 0 := by
  by_contra hc
  push Not at hc
  refine (hT.2.2 i).1 (funext fun a => ?_)
  obtain ⟨c, rfl⟩ := M.δ_span a
  have h : ∀ r, io (GaussFieldAbelConverse.zc p (c r)) * β i (M.δ r) = 0 := fun r => by rw [hc, mul_zero]
  rw [(hT.2.2 i).2.1, Pi.zero_apply, ← Finset.sum_eq_zero (s := Finset.univ) fun r _ => h r]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [(hT.2.2 i).2.1 (M.δ r), Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => mul_assoc _ _ _

theorem k1_d_ne (hT : M.Tan io β w) (hζ : IsPrimePowerTorsionPoint p ζ) : ∃ r, (M.lfF (shift p ζ) io β w).d r ≠ 0 := by
  have := charZero_leafField io
  obtain ⟨r, hr⟩ := k1_beta_ne M hT 0
  refine ⟨r, fun h => hr ?_⟩
  rw [k1_d_eq M hT hζ, sub_eq_zero] at h
  have h0 := congrArg constantCoeff h
  rw [map_mul, constantCoeff_C, constantCoeff_expSeries₃, mul_one, map_one] at h0
  rw [h0, map_one, one_mul] at h
  exact congrFun (eq_zero_of_expSeries_eq_one h) 0

end
end AbsoluteGrothendieck.OpenSubgroupModule.KoszulLine
