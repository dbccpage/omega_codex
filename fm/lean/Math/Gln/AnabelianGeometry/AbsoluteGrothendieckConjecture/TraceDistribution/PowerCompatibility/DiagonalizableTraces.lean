import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.PowerCompatibility.Statements

namespace AbsoluteGrothendieck.SecondMomentModules
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem apply_mem_eigenspace_of_commute {M : Type} [AddCommGroup M] [Module ℚ_[p] M] {D Y : Module.End ℚ_[p] M}
    (h : Commute D Y) (μ : ℚ_[p]) :
    ∀ v ∈ Module.End.eigenspace D μ, Y v ∈ Module.End.eigenspace D μ := by
  intro v hv
  rw [Module.End.mem_eigenspace_iff] at hv ⊢
  rw [← Module.End.mul_apply, h.eq, Module.End.mul_apply, hv, map_smul]

theorem restrict_pow_eq_pow_restrict {M : Type} [AddCommGroup M] [Module ℚ_[p] M] (X : Module.End ℚ_[p] M)
    (q : Submodule ℚ_[p] M) (h : ∀ v ∈ q, X v ∈ q) (k : ℕ) (hk : ∀ v ∈ q, (X ^ k) v ∈ q) :
    (X ^ k).restrict hk = (X.restrict h) ^ k := by
  have key : ∀ (k : ℕ) (v : q), (((X.restrict h) ^ k) v : M) = (X ^ k) v := by
    intro k
    induction k with
    | zero => intro v; simp
    | succ k ih =>
      intro v
      rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply,
        LinearMap.coe_restrict_apply, ih]
  ext v
  rw [LinearMap.coe_restrict_apply, key]

theorem iSup_eigenspace_eq_top_of_padicInt {M : Type} [AddCommGroup M] [Module ℚ_[p] M] (D : Module.End ℚ_[p] M)
    (hD : (⨆ w : ℤ_[p], Module.End.eigenspace D (w : ℚ_[p])) = ⊤) :
    (⨆ μ : ℚ_[p], Module.End.eigenspace D μ) = ⊤ :=
  eq_top_iff.mpr (hD ▸ iSup_le fun w => le_iSup (fun μ => Module.End.eigenspace D μ) (w : ℚ_[p]))

theorem trace_quadratic_mul_eq_sum_eigenspace {M : Type} [AddCommGroup M] [Module ℚ_[p] M] [FiniteDimensional ℚ_[p] M]
    (D : Module.End ℚ_[p] M) (hD : (⨆ μ : ℚ_[p], Module.End.eigenspace D μ) = ⊤) (m : ℚ_[p]) :
    ∃ S : Finset ℚ_[p], (∀ μ ∈ S, Module.End.eigenspace D μ ≠ ⊥) ∧
      ∀ (Y : Module.End ℚ_[p] M) (hY : Commute D Y),
      LinearMap.trace ℚ_[p] M (D * (D - m • 1) * Y) =
        ∑ μ ∈ S, μ * (μ - m) * LinearMap.trace ℚ_[p] _ (Y.restrict (apply_mem_eigenspace_of_commute p hY μ)) := by
  classical
  have hind := Module.End.eigenspaces_iSupIndep D
  have hint := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind hD
  have hfin : {μ | Module.End.eigenspace D μ ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep hind
  refine ⟨hfin.toFinset, fun μ hμ => hfin.mem_toFinset.mp hμ, fun Y hY => ?_⟩
  have hcomm : Commute D (D * (D - m • 1) * Y) :=
    ((Commute.refl D).mul_right ((Commute.refl D).sub_right
      ((Commute.one_right D).smul_right m))).mul_right hY
  rw [LinearMap.trace_eq_sum_trace_restrict' hint hfin (fun μ => apply_mem_eigenspace_of_commute p hcomm μ)]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have hres : (D * (D - m • 1) * Y).restrict (apply_mem_eigenspace_of_commute p hcomm μ) =
      (μ * (μ - m)) • Y.restrict (apply_mem_eigenspace_of_commute p hY μ) := by
    ext v
    have hw : D (Y v) = μ • Y v := Module.End.mem_eigenspace_iff.mp (apply_mem_eigenspace_of_commute p hY μ _ v.2)
    rw [LinearMap.smul_apply, Submodule.coe_smul, LinearMap.coe_restrict_apply,
      LinearMap.coe_restrict_apply, Module.End.mul_apply, Module.End.mul_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, Module.End.one_apply, map_sub, map_smul, hw, map_smul, hw, smul_smul,
      smul_smul, ← sub_smul, mul_sub, mul_comm m μ]
  rw [hres, LinearMap.map_smul, smul_eq_mul]

theorem traceDiagonalizableCommutingPow_of_tracePowCoprime (firstDescentImplication : TracePowCoprimeEqTrace p) : traceDiagonalizableCommutingPow p := by
  intro M _ _ _ D X m n b hD hX hXn hb
  obtain ⟨S, -, hS⟩ := trace_quadratic_mul_eq_sum_eigenspace p D (iSup_eigenspace_eq_top_of_padicInt p D hD) m
  rw [hS _ (hX.pow_right b), hS _ hX]
  refine Finset.sum_congr rfl fun μ _ => ?_
  congr 1
  rw [restrict_pow_eq_pow_restrict p X _ (apply_mem_eigenspace_of_commute p hX μ) b]
  refine firstDescentImplication _ _ n b ?_ hb
  rw [← restrict_pow_eq_pow_restrict p X _ (apply_mem_eigenspace_of_commute p hX μ) (p ^ n) (apply_mem_eigenspace_of_commute p (hX.pow_right _) μ)]
  ext v
  simp [hXn]

end
end AbsoluteGrothendieck.SecondMomentModules
