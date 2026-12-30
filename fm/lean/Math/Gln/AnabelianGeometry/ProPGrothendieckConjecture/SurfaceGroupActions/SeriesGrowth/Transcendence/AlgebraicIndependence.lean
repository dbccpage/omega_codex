import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SeriesGrowth.Transcendence.RowTransfer

noncomputable section
namespace ProPGrothendieck.SeriesGrowthTranscendence
open PowerSeries Filter
theorem sm_tg_jt_of_mp_algebraMap (hM : ParametrisedCurveBaseChange) {k D : Type} [Field k] [Field D] [Algebra k D] {h : ℕ} (c : AffineCurveWithVectorField k h) (z α : _ → D)
    (hs : (c.mp (algebraMap k D)).IsSmoothCurvePoint z) (ht : (c.mp (algebraMap k D)).IsTangentHyperplane z α) :
    c.IsSmoothCurvePoint z ∧ c.IsTangentHyperplane z α ∧ (c.mp (algebraMap k D)).jt z 0 = c.jt z 0 := by
  obtain ⟨h1, h2, h3, -⟩ := hM k D D D h c (algebraMap k D) (RingHom.id D) z fun _ => rfl
  have h4 : ∀ n, (c.mp (algebraMap k D)).jt z n = c.jt z n := h1
  exact ⟨h3.1 hs, ⟨h2.1 ht.1, h4 0 ▸ ht.2.1, h4 1 ▸ ht.2.2⟩, h4 0⟩
theorem eval_eq_zero_of_forall_eval_jt_eq_zero (hD : DoubleZeroExcludesGoodForm) (hM : ParametrisedCurveBaseChange) {p h s : ℕ} {k D : Type} [Field k] [NormedField D] [IsUltrametricDist D] [CharZero D] [Algebra Ab D] [Algebra k D]
    (hp : p.Prime) (hn : ‖(p : D)‖ = (p : ℝ)⁻¹) {Ψ} {c : Fin s → AffineCurveWithVectorField D h} {N} (hL : CurvesCarryingRows p Ψ c N) {α y : Ix h → D} {b : ℝ} (h1 : ‖α‖ ≤ 1) (hb : HasDoubleZeroRow p α y Ψ b)
    (hc : ∀ v, ∃ c₀ : AffineCurveWithVectorField k h, c₀.mp (algebraMap k D) = c v) (hN : ∀ n ∈ N, ∀ i, n i ∈ Set.range (algebraMap k D))
    (H : ¬ AreParallel α y ∧ (∀ n : Ix h → k, n ≠ 0 → sy (fun i => algebraMap k D (n i)) α ≠ 0) ∧
      ∀ (c' : AffineCurveWithVectorField k h) (z' : _ → D), c'.IsSmoothCurvePoint z' → c'.IsTangentHyperplane z' α → AreParallel y (c'.jt z' 0))
    {f : MvPolynomial (Ix h) D} {d : ℕ} (hf : f.IsHomogeneous d) (h0 : ∀ v (z : _ → D), (c v).LiesOnAffineCurve z → MvPolynomial.eval ((c v).jt z 0) f = 0) :
    MvPolynomial.eval y f = 0 := by
  have hα : α ≠ 0 := by
    rintro rfl
    exact H.1 fun i j => by simp
  have h2 : ∃ v z, (c v).IsTangentHyperplane z α := by
    by_contra h3
    push Not at h3
    obtain ⟨n, b', B, hG⟩ := hL.gd α h1 hα (fun n hn' => by
      choose m hm using hN n hn'
      have h4 : n = fun i => algebraMap k D (m i) := funext fun i => (hm i).symm
      rw [h4]
      refine H.2.1 m ?_
      rintro rfl
      refine hL.ne ?_
      convert hn' using 1
      rw [h4]; funext i; simp) h3
    exact H.1 (hD p h D hp hn α y Ψ b n b' B h1 hα hL.dim hb hG)
  obtain ⟨v, z, hz⟩ := h2
  have h5 := (hL.ok v).1 z hz.1
  have h6 := h0 v z hz.1
  obtain ⟨c₀, h7⟩ := hc v
  generalize c v = c₁ at z hz h5 h6 h7
  subst h7
  obtain ⟨h8, h9, h10⟩ := sm_tg_jt_of_mp_algebraMap hM c₀ z α h5 hz
  have h11 := H.2.2 c₀ z h8 h9
  rw [h10] at h6
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h8.2.1
  have hj' : c₀.jt z 0 j ≠ 0 := hj
  have h12 : y = fun i => y j / c₀.jt z 0 j * c₀.jt z 0 i := by
    funext i
    field_simp
    exact h11 i j
  rw [h12, eval_mul_of_isHomogeneous₃ hf, h6, mul_zero]
theorem exists_pos_norm_sum_mul_le_one {C ι : Type} [NormedField C] [Fintype ι] {s : ℕ} (β : Fin s → ι → C) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u : Fin s → C, ‖u‖ ≤ ε → ‖(fun i => ∑ l, u l * β l i)‖ ≤ 1 := by
  have h0 : 0 ≤ ∑ l, ‖β l‖ := by positivity
  refine ⟨(1 + ∑ l, ‖β l‖)⁻¹, by positivity, fun u hu => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_⟩
  calc _ ≤ ∑ l, (1 + ∑ l, ‖β l‖)⁻¹ * ‖β l‖ := norm_sum_le_of_le _ fun l _ => by
        rw [norm_mul]
        exact mul_le_mul ((norm_le_pi_norm u l).trans hu) (norm_le_pi_norm (β l) i) (norm_nonneg _) (by positivity)
    _ ≤ 1 := by
        rw [← Finset.mul_sum, inv_mul_le_iff₀ (by positivity)]
        linarith
theorem algebraicIndependent_comp_transfer {L K E D : Type} [Field L] [Field K] [Field E] [Field D] [Algebra L E] [Algebra L D] (σ : L →+* K) (κ : K →+* E) (g : K →+* D)
    (h1 : ∀ x, κ (σ x) = algebraMap L E x) (h2 : ∀ x, g (σ x) = algebraMap L D x) {s : ℕ} (u : Fin s → K) (H : AlgebraicIndependent L (κ ∘ u)) :
    AlgebraicIndependent L (g ∘ u) := by
  let _ := σ.toAlgebra
  let κ' : K →ₐ[L] E := { κ with commutes' := h1 }
  let g' : K →ₐ[L] D := { g with commutes' := h2 }
  exact (AlgebraicIndependent.of_comp κ' H).map' (f := g') g.injective
end ProPGrothendieck.SeriesGrowthTranscendence
