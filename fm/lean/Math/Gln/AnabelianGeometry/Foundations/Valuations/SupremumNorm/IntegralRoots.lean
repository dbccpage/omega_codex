import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.SupremumNorm.CoefficientBound
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueFieldLifts.Part02
noncomputable section
open Classical Polynomial IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)

theorem aeval_mem_valuationRing_of_norm_coeff_le_one (i : Fin M.n) (q : Polynomial Ω) (hq : ∀ μ, ‖b.j (q.coeff μ)‖ ≤ 1) :
    aeval M.t q ∈ M.V i := by
  rw [aeval_def, eval₂_eq_sum_range]
  refine sum_mem (fun μ _ => mul_mem ?_ (pow_mem (coordinate_mem_valuationRing M i) _))
  exact (algebraMap_mem_valuationRing_iff M i).2 ((b.ok.2.2.1 _).2 (hq μ))

theorem root_mem_valuationRing_of_monic_coeff_mem (i : Fin M.n) (χ : Polynomial F) (hm : χ.Monic)
    (hc : ∀ k < χ.natDegree, χ.coeff k ∈ M.V i) {g : F} (hg : χ.eval g = 0) : g ∈ M.V i := by
  by_contra hgV
  have h1 : 1 < (M.V i).valuation g :=
    lt_of_not_ge (fun h => hgV (((M.V i).valuation_le_one_iff _).1 h))
  have hg0 : (M.V i).valuation g ≠ 0 := ne_of_gt (lt_trans zero_lt_one h1)
  rw [eval_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, one_mul] at hg
  have hlt : (M.V i).valuation (∑ k ∈ Finset.range χ.natDegree, χ.coeff k * g ^ k) <
      (M.V i).valuation (g ^ χ.natDegree) := by
    apply (M.V i).valuation.map_sum_lt (by rw [map_pow]; exact pow_ne_zero _ hg0)
    intro k hk
    rw [map_mul, map_pow, map_pow]
    have hk' := Finset.mem_range.1 hk
    calc (M.V i).valuation (χ.coeff k) * (M.V i).valuation g ^ k ≤ (M.V i).valuation g ^ k :=
          mul_le_of_le_one_left' (((M.V i).valuation_le_one_iff _).2 (hc k hk'))
      _ < (M.V i).valuation g ^ χ.natDegree := pow_lt_pow_right₀ h1 hk'
  have := Valuation.map_add_eq_of_lt_left _ hlt
  rw [add_comm, hg, map_zero, map_pow] at this
  exact pow_ne_zero _ hg0 this.symm

theorem ev_mem_valuationRing_of_norm_val_le_one (x : F) (P : Polynomial (Polynomial Ω)) (hX : IsIntegralGenerator M x P)
    (G : Polynomial (Polynomial Ω))
    (hpt : ∀ c ξ, IsIntegralPlanePoint b P c ξ → ‖b.j (EvalAtPoint G c ξ)‖ ≤ 1) (i : Fin M.n) :
    EvalAtGenerators M x G ∈ M.V i := by
  obtain ⟨c, ξ, hpt0, -, hbd, -⟩ := supremumNorm_attained_one_holds l Ω κ F b M x P hX G
  set χ := (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hX.1).basis (AdjoinRoot.mk P G)).charpoly
    with hχ
  have hle : ‖b.j (EvalAtPoint G c ξ)‖ ≤ 1 := hpt c ξ hpt0
  have hcoef : ∀ k < χ.natDegree, ∀ μ, ‖b.j ((χ.coeff k).coeff μ)‖ ≤ 1 :=
    fun k hk μ => (hbd k hk μ).trans (pow_le_one₀ (norm_nonneg _) hle)
  have hm : χ.Monic := Matrix.charpoly_monic _
  have hCH : aeval (AdjoinRoot.mk P G) χ = 0 := by
    apply Algebra.leftMulMatrix_injective (AdjoinRoot.powerBasis' hX.1).basis
    rw [← Polynomial.aeval_algHom_apply, map_zero]
    exact Matrix.aeval_self_charpoly _
  set θ := AdjoinRoot.lift (aeval M.t : Polynomial Ω →ₐ[Ω] F).toRingHom x hX.2.2.1 with hθ
  have hθG : θ (AdjoinRoot.mk P G) = EvalAtGenerators M x G := AdjoinRoot.lift_mk _ _
  have hcomp : θ.comp (algebraMap (Polynomial Ω) (AdjoinRoot P)) =
      (aeval M.t : Polynomial Ω →ₐ[Ω] F).toRingHom := by
    ext q
    · simp [hθ, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of]
    · simp [hθ, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of]
  have h0 := congrArg θ hCH
  rw [aeval_def, Polynomial.hom_eval₂, map_zero, hθG, hcomp] at h0
  refine root_mem_valuationRing_of_monic_coeff_mem M i (χ.map (aeval M.t : Polynomial Ω →ₐ[Ω] F).toRingHom) (hm.map _)
    (fun k hk => ?_) (by rw [eval_map]; exact h0)
  rw [hm.natDegree_map] at hk
  rw [coeff_map]
  exact aeval_mem_valuationRing_of_norm_coeff_le_one M i _ (hcoef k hk)

end
end PadicSections.G.LocalCurveModels
