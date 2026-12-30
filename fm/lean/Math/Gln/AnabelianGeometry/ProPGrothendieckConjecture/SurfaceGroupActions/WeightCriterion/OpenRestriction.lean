import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.OpenSubgroupLift

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open scoped Pointwise Matrix
theorem homActionMatrixExists_of_systemsCocyclesSecondHomology : SystemsCocyclesSecondHomology → HomActionMatrixExists := by
  intro hy p _ Y Z W O h x hx
  obtain ⟨-, y2, y3, y4⟩ := (hy p Y O).2 h x hx
  have xO : ∀ i, x i ∈ O := fun i => by obtain ⟨-, z, hz, -⟩ := hx; rw [hz]; exact (z i).2
  obtain ⟨U, hU, hK⟩ := exists_openSubgroup_comap_eq Z O hx.1
  obtain ⟨T, fT, sT, hT⟩ := exists_finite_map_eq_fixing W U
  have jO : ∀ q, Z.j q ∈ U ↔ q ∈ O := fun q => by rw [← hU]; rfl
  have kO : ∀ e ∈ U, ∀ q ∈ O, Z.κ e⁻¹ q ∈ O := fun e he q hq => by
    rw [← jO, (Z.inn _ _).1]
    exact mul_mem (mul_mem (inv_mem he) ((jO q).2 hq)) (inv_mem (inv_mem he))
  have z0 : NodalCurveWithGroup.IsCharacterCocyclePair O 1 (0 : Y.Q → ℂ_[p]) := ⟨continuousOn_const, continuousOn_const, rfl, by simp⟩
  have du : ∀ k, ∃ l : Y.Q → ℂ_[p], NodalCurveWithGroup.IsCharacterCocyclePair O 1 l ∧ ∀ i, l (x i) = if i = k then 1 else 0 := fun k => by
    obtain ⟨ψ, c, h1, h2, h3⟩ := (y2 1 0 (by simp) fun i => if i = k then 1 else 0).1 (by simp [sy])
    have := (y3 _ _ _ _ h1 z0 h2).1
    exact ⟨c, ⟨continuousOn_const, h1.2.1, rfl, fun a ha b hb => ⟨by simp, by rw [(h1.2.2.2 a ha b hb).2, this ha]⟩⟩, congrFun h3⟩
  choose d hd hd' using du
  have cj : ∀ l : Y.Q → ℂ_[p], NodalCurveWithGroup.IsCharacterCocyclePair O 1 l → ∀ q ∈ O, ∀ u ∈ O, l (Z.κ (Z.j q)⁻¹ u) = l u := fun l hl q hq u hu => by
    have h1 := (hl.2.2.2 q hq (q⁻¹ * u * q) (mul_mem (mul_mem (inv_mem hq) hu) hq)).2
    rw [mul_assoc, mul_inv_cancel_left, (hl.2.2.2 u hu q hq).2, ← mul_assoc] at h1
    rw [← map_inv, kappa_j_eq_mulAut_conj, MulAut.conj_apply, inv_inv]
    simp only [Pi.one_apply] at h1
    linear_combination -h1
  have ex : ∀ s : W.X.Au, ∃ M : Matrix (Ix h) (Ix h) ℤ_[p], ∀ e ∈ U, W.π e = s → ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair O 1 l → ∀ i, l (Z.κ e⁻¹ (x i)) = ∑ k, zC p (M i k) * l (x k) := fun s => by
    by_cases hs : ∃ e ∈ U, W.π e = s
    · obtain ⟨a, ha, rfl⟩ := hs
      choose M hM using fun i => y4 _ (kO a ha _ (xO i))
      refine ⟨M, fun e he h1 l hl i => ?_⟩
      have h2 : a⁻¹ * e ∈ W.π.ker := by simp [MonoidHom.mem_ker, h1]
      rw [W.rng.2.1] at h2
      obtain ⟨q, hq⟩ := h2
      rw [← hM i l hl, ← cj l hl q ((jO q).1 (hq ▸ mul_mem (inv_mem ha) he)) _ (kO a ha _ (xO i)), hq, ← MulAut.mul_apply, ← map_mul]
      simp
    · exact ⟨0, fun e he h1 => (hs ⟨e, he, h1⟩).elim⟩
  choose M hM using ex
  have ev : ∀ e ∈ U, ∀ i k, zC p (M (W.π e) i k) = d k (Z.κ e⁻¹ (x i)) := fun e he i k => by
    rw [hM _ e he rfl _ (hd k)]; simp [hd']
  have one : ∀ e ∈ U, Z.κ e = 1 → M (W.π e) = 1 := fun e he h1 => by
    ext i k : 2
    apply isometry_zC.injective
    rw [ev e he, map_inv, h1, inv_one, MulAut.one_apply, hd', Matrix.one_apply]
    split_ifs <;> simp
  have lf : ∀ s ∈ W.X.PointwiseFixingSubgroup T, ∃ e ∈ U, W.π e = s := fun s hs => by rw [← hT] at hs; exact hs
  refine ⟨U, T, fun s => Matrix.reindexAlgEquiv ℤ_[p] ℤ_[p] finSumFinEquiv (M s), ⟨fT, ?_, fun s hs t ht => ?_, fun ε hε => ?_⟩, sT, hT, hU, fun V hV s hs hv => ?_,
    fun e he l hl i => by simpa using hM _ e he rfl l hl i⟩
  · beta_reduce
    rw [← map_one W.π, one 1 (one_mem U) (map_one _), map_one]
  · obtain ⟨a, ha, rfl⟩ := lf s hs
    obtain ⟨b, hb, rfl⟩ := lf t ht
    beta_reduce
    rw [← map_mul, ← map_mul]
    congr 1
    ext i k : 2
    apply isometry_zC.injective
    have hl : NodalCurveWithGroup.IsCharacterCocyclePair O 1 fun u => d k (Z.κ b⁻¹ u) := ⟨continuousOn_const, (hd k).2.1.comp ((continuous_kappa_uncurry Z).comp (Continuous.prodMk_right _)).continuousOn (kO b hb), rfl,
      fun u hu v hv => ⟨by simp, by simpa only [map_mul, Pi.one_apply] using ((hd k).2.2.2 _ (kO b hb u hu) _ (kO b hb v hv)).2⟩⟩
    rw [ev _ (mul_mem ha hb), mul_inv_rev, map_mul, MulAut.mul_apply, hM _ a ha rfl _ hl, Matrix.mul_apply, map_sum]
    simp only [map_mul, ev b hb]
  · have hC : IsClosed (⋃ i, ⋃ k, (U : Set Z.E) ∩ (fun e => ‖d k (Z.κ e⁻¹ (x i)) - d k (x i)‖) ⁻¹' Set.Ici ε) :=
      isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun k => ContinuousOn.preimage_isClosed_of_isClosed
        (((hd k).2.1.comp ((continuous_kappa_uncurry Z).comp (continuous_inv.prodMk continuous_const)).continuousOn fun e he => kO e he _ (xO i)).sub continuousOn_const).norm U.isClosed isClosed_Ici
    obtain ⟨T', f', h'⟩ := exists_finite_notMem_fx_of_j_notMem W hC fun q hq => by
      simp only [Set.mem_iUnion] at hq
      obtain ⟨i, k, h1, h2⟩ := hq
      have h3 : ε ≤ ‖d k (Z.κ (Z.j q)⁻¹ (x i)) - d k (x i)‖ := h2
      rw [cj _ (hd k) q ((jO q).1 h1) _ (xO i), sub_self, norm_zero] at h3
      exact absurd hε (not_lt.2 h3)
    refine ⟨T ∪ T', fT.union f', fun s hs i k => ?_⟩
    rw [Fx_union_eq_inf] at hs
    obtain ⟨e, he, rfl⟩ := lf s hs.1
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨k, rfl⟩ := finSumFinEquiv.surjective k
    by_contra hn
    refine h' e (Set.mem_iUnion₂.2 ⟨i, k, he, ?_⟩) hs.2
    refine (not_le.1 hn).le.trans_eq ?_
    beta_reduce
    rw [← norm_zC₂, ← ev e he, hd', Matrix.sub_apply, Matrix.one_apply]
    by_cases hi : i = k <;> simp [hi]
  · obtain ⟨e, rfl, h1⟩ := W.unr V hV s hs hv
    refine ⟨hT ▸ ⟨e, hK h1, rfl⟩, ?_⟩
    beta_reduce
    rw [one e (hK h1) h1, map_one]
end ProPGrothendieck.SurfaceActionWeightCriterion
