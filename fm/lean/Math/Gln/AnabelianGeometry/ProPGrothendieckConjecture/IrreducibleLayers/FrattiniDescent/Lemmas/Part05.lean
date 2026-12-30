import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.TraceDeterminantStatements

noncomputable section
namespace ProPGrothendieck.IR

private theorem continuous_and_cocycle_of_mem {V R : Type} [Group V] [TopologicalSpace V] [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    (ψ : V →* R) (c : V → R) (hc : c ∈ ContinuousTwistedCocycles ψ) : Continuous c ∧ ∀ u v, c (u * v) = c u + ψ u * c v := by
  induction hc using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact ⟨continuous_const, by simp⟩
  | add x y _ _ hx hy => exact ⟨hx.1.add hy.1, fun u v => by simp only [Pi.add_apply, hx.2, hy.2]; ring⟩
  | smul a x _ hx => exact ⟨continuous_const.mul hx.1, fun u v => by simp only [Pi.smul_apply, smul_eq_mul, hx.2]; ring⟩

theorem sh_holds : AbelianQuotientLayerCocycles := by
  intro V R _ _ _ _ _ _ U _ I _ χ ψ m hU _ _ hi hk hs c hc
  classical
  obtain ⟨hcc, hcm⟩ := continuous_and_cocycle_of_mem _ c hc
  have : DiscreteTopology (V ⧸ U) := QuotientGroup.discreteTopology hU
  have : Finite (V ⧸ U) := Nat.finite_of_card_ne_zero hi
  have : Fintype (V ⧸ U) := Fintype.ofFinite _
  have hr : ∀ y : V, y * ((y : V ⧸ U).out)⁻¹ ∈ U := fun y => by
    rw [← QuotientGroup.eq_one_iff]; simp
  let C : V → R := fun y => c ⟨_, hr y⟩
  have hC : Continuous C := by
    refine hcc.comp (Continuous.subtype_mk (continuous_id.mul (Continuous.inv ?_)) _)
    exact (continuous_of_discreteTopology (f := fun q : V ⧸ U => q.out)).comp QuotientGroup.continuous_mk
  have hCu : ∀ (u : U) (y : V), C (u * y) = c u + χ u * C y := fun u y => by
    have h1 : ((u * y : V) : V ⧸ U) = y := by
      rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).2 u.2, one_mul]
    have := hcm u ⟨_, hr y⟩
    refine Eq.trans ?_ this
    simp only [C]
    congr 1
    ext
    simp only [h1, Subgroup.coe_mul, mul_assoc]
  let F : (V →* R) → V → V → R := fun θ y t => θ t⁻¹ * (C (t * y) - C t)
  have hF : ∀ θ : V →* R, (∀ u ∈ U, θ u = χ u) → ∀ y s t : V, (s : V ⧸ U) = t → F θ y s = F θ y t := fun θ h y s t hst => by
    have hu : s * t⁻¹ ∈ U := by rw [← QuotientGroup.eq_one_iff]; simp [hst]
    have e1 := hCu ⟨_, hu⟩ (t * y)
    have e2 := hCu ⟨_, hu⟩ t
    have e3 : θ s⁻¹ * χ (s * t⁻¹) = θ t⁻¹ := by rw [← h _ hu, ← map_mul]; simp
    simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] at e1 e2
    simp only [F]
    rw [e1, e2, ← e3]; ring
  have hθ : ∀ i, ∀ u ∈ U, (χ * ψ i) u = χ u := fun i u hu => by
    have : ψ i u = 1 := hk i hu
    simp [this]
  refine ⟨fun i y => (m⁻¹ : Rˣ) * ∑ q : V ⧸ U, F (χ * ψ i) y q.out, fun i => Submodule.subset_span ⟨?_, fun x y => ?_⟩, - C 1, fun y => ?_⟩
  · refine continuous_const.mul (continuous_finsetSum _ fun q _ => continuous_const.mul ?_)
    exact (hC.comp (continuous_const.mul continuous_id)).sub continuous_const
  · have e : ∑ q : V ⧸ U, F (χ * ψ i) y q.out = ∑ q : V ⧸ U, F (χ * ψ i) y (q.out * x) := by
      rw [← Equiv.sum_comp (Equiv.mulRight (x : V ⧸ U))]
      exact Finset.sum_congr rfl fun q _ => hF _ (hθ i) _ _ _ (by simp)
    beta_reduce
    rw [e, mul_left_comm ((χ * ψ i) x), ← mul_add]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    have e3 : (χ * ψ i) x * (χ * ψ i) (q.out * x)⁻¹ = (χ * ψ i) q.out⁻¹ := by rw [← map_mul]; simp
    simp only [F]
    rw [← e3, mul_assoc q.out]; ring
  · rw [← Finset.mul_sum, Finset.sum_comm, Finset.sum_eq_single (1 : V ⧸ U)]
    · have e : ∀ i, F (χ * ψ i) y (1 : V ⧸ U).out = ψ i 1 * (C (y * 1) - C 1) := fun i => by
        rw [hF _ (hθ i) _ _ 1 (by simp)]; simp [F]
      simp only [e]
      rw [← Finset.sum_mul, (hs 1).1 U.one_mem, hCu, Units.inv_mul_cancel_left]; ring
    · intro q _ hq
      have hq' : q.out⁻¹ ∉ U := by
        rw [← QuotientGroup.eq_one_iff]; simpa using hq
      have := (hs _).2 hq'
      simp only [F, MonoidHom.mul_apply]
      rw [← Finset.sum_mul, ← Finset.mul_sum, this]; ring
    · simp

end ProPGrothendieck.IR
