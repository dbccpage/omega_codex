import Gln.ForMathlib.NumberTheory.Nagell.Cone

open NumberField NumberField.mixedEmbedding NumberField.Units NumberField.Units.dirichletUnitTheorem
  NumberField.InfinitePlace Module

open Science.Nagell (tent tent_eq_zero hasSum_prod_tent)
open private repr_logEmbedding norm_le_of_logMap_le from
  ForMathlib.NumberTheory.Nagell.Cone

namespace Science.HeckeL

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical in
private theorem contDiffAt_normAtPlace {k : ℕ} (w : InfinitePlace K) {x : mixedSpace K} (hx : normAtPlace w x ≠ 0) :
    ContDiffAt ℝ k (fun y : mixedSpace K => normAtPlace w y) x := by
  rcases w.isReal_or_isComplex with hw | hw
  · simp_rw [normAtPlace_apply_of_isReal hw] at hx ⊢
    exact ContDiffAt.norm ℝ (f := fun y : mixedSpace K => y.1 ⟨w, hw⟩) (by fun_prop) (norm_ne_zero_iff.1 hx)
  · simp_rw [normAtPlace_apply_of_isComplex hw] at hx ⊢
    exact ContDiffAt.norm ℝ (f := fun y : mixedSpace K => y.2 ⟨w, hw⟩) (by fun_prop) (norm_ne_zero_iff.1 hx)

open scoped Classical in
theorem contDiffAt_mixedNorm {k : ℕ} {x : mixedSpace K} (hx : mixedEmbedding.norm x ≠ 0) :
    ContDiffAt ℝ k (fun y : mixedSpace K => mixedEmbedding.norm y) x := by
  simp_rw [mixedEmbedding.norm_apply]
  exact contDiffAt_prod fun w _ => (contDiffAt_normAtPlace w (mixedEmbedding.norm_ne_zero_iff.1 hx w)).pow _

open scoped Classical in
private theorem contDiffAt_logMap {k : ℕ} {x : mixedSpace K} (hx : mixedEmbedding.norm x ≠ 0) :
    ContDiffAt ℝ k (fun y : mixedSpace K => logMap y) x := by
  refine contDiffAt_pi.2 fun w => ?_
  simp_rw [logMap_apply]
  have h := mixedEmbedding.norm_ne_zero_iff.1 hx w.1
  exact contDiffAt_const.mul (((contDiffAt_normAtPlace w.1 h).log h).sub
    (((contDiffAt_mixedNorm hx).log hx).mul contDiffAt_const))

open scoped Classical in
private theorem exists_log_partition (K : Type*) [Field K] [NumberField K] :
    ∃ (Φ : logSpace K → ℝ) (M : ℝ), (∀ y, 0 ≤ Φ y) ∧ (∀ k : ℕ, ContDiff ℝ k Φ) ∧
      (∀ y, Φ y ≠ 0 → ‖y‖ ≤ M) ∧
      ∀ y, HasSum (fun u : (𝓞 K)ˣ => Φ (logEmbedding K (Additive.ofMul u) + y)) 1 := by
  let B := (basisUnitLattice K).ofZLatticeBasis ℝ (unitLattice K)
  let _ : Fintype (torsion K) := Fintype.ofFinite _
  have hT : (Fintype.card (torsion K) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine ⟨fun y => (∏ i, tent (B.repr y i)) / Fintype.card (torsion K), ∑ i, ‖B i‖, fun y => ?_,
    fun k => ?_, fun y hy => ?_, fun y => ?_⟩
  · exact div_nonneg (Finset.prod_nonneg fun i _ => tent_nonneg _) (Nat.cast_nonneg _)
  · refine ContDiff.div_const (contDiff_prod fun i _ => (contDiff_tent k).comp ?_) _
    exact (LinearMap.toContinuousLinearMap (B.coord i)).contDiff
  · have h2 := Finset.prod_ne_zero_iff.1 (div_ne_zero_iff.1 hy).1
    rw [← B.sum_repr y]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    have h4 : ¬ (B.repr y i ≤ -1 ∨ 1 ≤ B.repr y i) := fun h => h2 i hi (tent_eq_zero h)
    push Not at h4
    rw [_root_.norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.2 ⟨h4.1.le, h4.2.le⟩)
  · have hb : Function.Bijective fun a : torsion K × (Fin (rank K) → ℤ) =>
        (a.1 : (𝓞 K)ˣ) * ∏ i, fundSystem K i ^ a.2 i := by
      rw [Function.bijective_iff_existsUnique]
      intro u
      simpa only [eq_comm] using exist_unique_eq_mul_prod K u
    rw [← (Equiv.ofBijective _ hb).hasSum_iff]
    have := (hasSum_prod_tent (T := torsion K) fun i => B.repr y i).div_const
      (Fintype.card (torsion K))
    rw [div_self hT] at this
    refine (congrArg (HasSum · (1 : ℝ)) (funext fun a => ?_)).mp this
    simp only [Function.comp_apply, Equiv.ofBijective_apply, map_add, Finsupp.add_apply, B,
      repr_logEmbedding]

private theorem hasSum_subgroup {G : Type*} [CommGroup G] (U : Subgroup G) [Fintype (G ⧸ U)] {f : G → ℝ}
    {a : ℝ} (h : HasSum f a) : HasSum (fun u : U => ∑ c : G ⧸ U, f (u * c.out)) a := by
  have hb : Function.Bijective fun p : U × (G ⧸ U) => (p.1 : G) * p.2.out := by
    constructor
    · rintro ⟨u, c⟩ ⟨u', c'⟩ e
      have e1 : c = c' := by
        have := congrArg (QuotientGroup.mk (s := U)) e
        simpa [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).2 u.2,
          (QuotientGroup.eq_one_iff _).2 u'.2] using this
      subst e1
      simpa using e
    · intro g
      obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul U g
      exact ⟨(u⁻¹, g), by simp [hu, mul_comm g]⟩
  rw [← (Equiv.ofBijective _ hb).hasSum_iff] at h
  exact h.prod_fiberwise fun u => hasSum_fintype _

open scoped Classical in
theorem exists_partition (U : Subgroup (𝓞 K)ˣ) [U.FiniteIndex] :
    ∃ (ψ : mixedSpace K → ℝ) (R : ℝ), (∀ x, 0 ≤ ψ x) ∧
      (∀ (c : ℝ) (x : mixedSpace K), c ≠ 0 → mixedEmbedding.norm x ≠ 0 → ψ (c • x) = ψ x) ∧
      (∀ x : mixedSpace K, mixedEmbedding.norm x ≠ 0 → HasSum (fun u : U => ψ (u.1 • x)) 1) ∧
      (∀ (k : ℕ) (x : mixedSpace K), mixedEmbedding.norm x ≠ 0 → ContDiffAt ℝ k ψ x) ∧
      ∀ x : mixedSpace K, mixedEmbedding.norm x ≠ 0 → mixedEmbedding.norm x ≤ 1 → ψ x ≠ 0 →
        ‖x‖ ≤ R := by
  obtain ⟨Φ, M, h0, h1, h2, h3⟩ := exists_log_partition K
  let _ : Fintype ((𝓞 K)ˣ ⧸ U) := Fintype.ofFinite _
  let l : (𝓞 K)ˣ ⧸ U → logSpace K := fun c => logEmbedding K (Additive.ofMul c.out)
  refine ⟨fun x => ∑ c, Φ (l c + logMap x), _, fun x => Finset.sum_nonneg fun _ _ => h0 _,
    fun c x hc hx => by simp only [logMap_real_smul hx hc], fun x hx => ?_, fun k x hx => ?_,
    fun x hx hx1 hψ => norm_le_of_logMap_le (M := M + ∑ c, ‖l c‖) hx hx1 ?_⟩
  · refine (congrArg (HasSum · (1 : ℝ)) (funext fun u => ?_)).mp (hasSum_subgroup U (h3 (logMap x)))
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [logMap_unit_smul _ hx, ofMul_mul, map_add, ← add_assoc, add_comm (l c)]
  · exact ContDiffAt.sum fun c _ =>
      (h1 k).contDiffAt.comp x (contDiffAt_const.add (contDiffAt_logMap hx))
  · obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hψ
    have h4 := norm_sub_le (l c + logMap x) (l c)
    rw [add_sub_cancel_left] at h4
    exact h4.trans (add_le_add (h2 _ hc)
      (Finset.single_le_sum (f := fun c => ‖l c‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ c)))

end Science.HeckeL
