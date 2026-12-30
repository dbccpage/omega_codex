import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.FormalCocycles
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.Part01

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter NormedSpace PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion
section
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {O : Subgroup Y.Q} {h : ℕ} {x : Ix h → Y.Q} (hs : Y.IsSurfaceSystemOf O x)
include hs
theorem eventually_pow_eq_one_and_eq_of_near {l : Y.Q → ℂ_[p]} (hb : IsBoundedHom O l) {ζ : CharacterSpace₂ p O} (fe : ∀ u ∈ O, l u = 0 → ζ.1 u = 1) (t : Tr ζ) :
    ∀ᶠ n : ℕ in atTop, (∀ u ∈ O, ζ.1 u ^ p ^ (n + 2) = 1) ∧ ∀ u ∈ O, ∀ v ∈ O, ‖l u - l v‖ * p ^ n ≤ 1 → ζ.1 u = ζ.1 v := by
  obtain ⟨m, t⟩ := t
  have f : ({x : ℂ_[p] | x ^ p ^ m = 1} \ {1}).Finite := by
    classical
    refine Set.Finite.sdiff (((Polynomial.nthRoots (p ^ m) (1 : ℂ_[p])).toFinset.finite_toSet).subset fun x hx => ?_)
    simpa [Polynomial.mem_nthRoots (pow_pos (Fact.out : p.Prime).pos m)] using hx
  obtain ⟨ε, e0, he⟩ := (ζ.2.1.1.preimage_isClosed_of_isClosed (O.isClosed_of_isOpen hs.1) f.isClosed).isCompact.exists_forall_le' (a := 0)
    (hb.1.2.1.norm.mono Set.inter_subset_left) fun u hu => norm_pos_iff.2 fun k => hu.2.2 (fe u hu.1 k)
  filter_upwards [eventually_ge_atTop m, ((tendsto_pow_atTop_atTop_of_one_lt (rw_p1 (p := p))).const_mul_atTop e0).eventually_gt_atTop 1] with n a b
  refine ⟨fun u hu => ?_, fun u hu v hv k => ?_⟩
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (a.trans (Nat.le_add_right n 2))
    rw [hj, pow_add, pow_mul, t u hu, one_pow]
  · have w := mul_mem (inv_mem hv) hu
    have h1 := (hb.1.2.2.2 v hv _ w).2
    have h2 := (ζ.2.1.2.2.2 v hv _ w).1
    rw [mul_inv_cancel_left] at h1 h2
    rw [h1, add_sub_cancel_left, Pi.one_apply, one_mul] at k
    by_contra c
    have := he _ ⟨w, t _ w, fun q => c (by rw [h2, show ζ.1 _ = 1 from q, mul_one])⟩
    exact absurd (b.trans_le ((mul_le_mul_of_nonneg_right this (by positivity)).trans k)) (lt_irrefl _)
theorem eq_zero_at_torsion_of_isGermAt_zero (S₀ : NodalCurveWithGroup p Y.Q Y.g) (ch : SubgroupLayerCondition O) {l : Y.Q → ℂ_[p]} (b : IsBoundedHom O l) {φ} (m : φ ∈ AnalyticFunctionAlgebra₂ p O) {ζ ξ : CharacterSpace₂ p O} (fe : ∀ u ∈ O, l u = 0 → ζ.1 u = 1) (t : Tr ζ)
    (fe' : ∀ u ∈ O, l u = 0 → ξ.1 u = 1) (t' : Tr ξ) (g : IsGermAt l ζ φ 0) : φ ξ = 0 := by
  classical
  have hp := Y.odd
  have W := (properRingLawsAndGerms_holds p Y S₀ O h x hs ch).2
  obtain ⟨n, ⟨h1, h2⟩, h3, h4⟩ := ((eventually_pow_eq_one_and_eq_of_near hs b fe t).and (eventually_pow_eq_one_and_eq_of_near hs b fe' t')).exists
  have w := (W l b).1 φ m
  obtain ⟨_, -, u⟩ := (((W l b).2 0 φ w).2.2 ζ t).1
  obtain ⟨c, w⟩ := w
  obtain ⟨s, a, f, R, M, hR, bd, w⟩ := w n
  have p1 := rw_p1 (p := p)
  have q1 : (p : ℝ)⁻¹ ≤ p ^ n := (inv_le_one_of_one_le₀ p1.le).trans (one_le_pow₀ p1.le)
  have p0 : p ^ (n + 2) ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have n1 : ∀ k, ‖ζ.1 (a k)‖ = 1 := fun k => (pow_eq_one_iff_of_nonneg (norm_nonneg _) p0).1 (by rw [← norm_pow, h1 _ (a k).2, norm_one])
  have bd' := fun k => bd_smul_le (n1 k).le (bd k)
  have G := rw_sum mp_holds hp Finset.univ _ _ fun k => (rw_ex mp_holds hp (b.2 _ (a k).2)).mul mp_holds hp
    (show HasSeriesValuesNearZero (ζ.1 (a k) • f k) _ from ⟨⟨M, series_bounded_mono (bd' k) (by positivity) (q1.trans hR.le) le_rfl⟩, fun z _ => mp_smul _ _ z⟩)
  have z := (u _ ⟨G.1, fun z ψ hz e => by
    rw [G.2 z hz, (w z ψ ⟨hz.le.trans q1, fun v hv => ?_⟩).1]
    · exact Finset.sum_congr rfl fun k _ => by rw [e _ (a k).2]; ring
    · have := exp_mul_intCast_eq_zpow ex_holds₂ hp (x := z * l v) ((norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (b.2 v hv)).trans hz.le)) (p ^ (n + 2) : ℕ)
      rw [e v hv, mul_pow, h1 v hv, one_mul, ← zpow_natCast, ← this]
      congr 1
      push_cast
      ring⟩).trans (u 0 g).symm
  have y := exponentialRelationSplits_holds p s n _ _ R M hR bd' z
  let S : Setoid (Fin s) := ⟨fun k j => ‖l (a k) - l (a j)‖ * p ^ n ≤ 1, fun k => by simp, fun h => by rwa [norm_sub_rev], fun {i j k} h h' => by
    have := IsUltrametricDist.norm_add_le_max (l (a i) - l (a j)) (l (a j) - l (a k))
    rw [sub_add_sub_cancel] at this
    refine (mul_le_mul_of_nonneg_right this (by positivity)).trans ?_
    rw [max_mul_of_nonneg _ _ (by positivity)]
    exact max_le h h'⟩
  rw [(w 0 ξ ⟨by simp, fun v hv => by simp [h3 v hv]⟩).1, ← Finset.sum_fiberwise Finset.univ (Quotient.mk S)]
  refine Finset.sum_eq_zero fun q _ => ?_
  obtain ⟨j, rfl⟩ := q.exists_rep
  have := congrArg (fun g => ξ.1 (a j) / ζ.1 (a j) * constantCoeff g) (y (l (a j)))
  simp only [map_sum, map_zero, mul_zero, Finset.mul_sum] at this
  refine Eq.trans ?_ this
  refine Finset.sum_congr (Finset.filter_congr fun k _ => Quotient.eq) fun k hk => ?_
  have hk := (Finset.mem_filter.1 hk).2
  have n0 : ζ.1 (a j) ≠ 0 := norm_ne_zero_iff.1 (by rw [n1]; exact one_ne_zero)
  have c1 : constantCoeff (ex (l (a k))) = 1 := by rw [← coeff_zero_eq_constantCoeff_apply]; simp [ex]
  rw [h2 _ (a k).2 _ (a j).2 hk, h4 _ (a k).2 _ (a j).2 hk, mp_at_zero, map_mul, c1, ← coeff_zero_eq_constantCoeff_apply, map_smul, smul_eq_mul]
  field_simp
theorem eq_zero_on_subdisc_of_eq_zero_on_torsion (S₀ : NodalCurveWithGroup p Y.Q Y.g) (ch : SubgroupLayerCondition O) (Λ : Set (Y.Q → ℂ_[p])) {φ} (m : φ ∈ AnalyticFunctionAlgebra₂ p O) (k : ∀ ζ, Tr ζ → (∀ u ∈ CommonHomKernel O Λ, ζ.1 u = 1) → φ ζ = 0)
    (ψ : CharacterSpace₂ p O) (d : ∀ u ∈ CommonHomKernel O Λ, ψ.1 u = 1) : φ ψ = 0 := by
  obtain ⟨l, n, z, b, o⟩ := (characterDiscOfFreeGroup_holds p Y S₀ O h x hs ch).2.1 ψ
  by_cases z0 : z = 0
  · exact k ψ ⟨n + 2, fun u hu => by simpa [z0] using o.2 u hu⟩ d
  refine vanishingOnSubdisc_holds p Y S₀ O h x hs ch Λ l 0 φ b one_pos (((properRingLawsAndGerms_holds p Y S₀ O h x hs ch).2 l b).1 φ m) (fun u hu => ?_) k n z ψ o d
  have p1 := rw_p1 (p := p)
  have e : ‖(p : ℂ_[p]) ^ (n + 2) * z * l u‖ ≤ (p : ℝ)⁻¹ := by
    rw [norm_mul, norm_mul, norm_pow, mp_norm_p]
    refine (mul_le_of_le_one_right (by positivity) (b.2 u hu.1)).trans ((mul_le_mul_of_nonneg_left o.1 (by positivity)).trans ?_)
    rw [pow_add, mul_right_comm, ← mul_pow, inv_mul_cancel₀ (by positivity), one_pow, one_mul]
    exact pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ p1.le) two_ne_zero
  have := ((ex_holds₂ p ℂ_[p] Y.odd (by simp)).1 _ 0 e (by simp)).2.1
  rw [← o.2 u hu.1, d u hu, one_pow, NormedSpace.exp_zero, sub_self, norm_zero, sub_zero, eq_comm, norm_eq_zero] at this
  exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero (p3_p0 _) z0)
theorem exists_free_line_on_subdisc (S₀ : NodalCurveWithGroup p Y.Q Y.g) (ch : SubgroupLayerCondition O) (Λ : Set (Y.Q → ℂ_[p])) : ∃ l, IsBoundedHom (p := p) O l ∧ ∀ u ∈ O, l u = 0 ↔ u ∈ CommonHomKernel O Λ := by
  obtain ⟨l₀, b, f⟩ := exists_free_boundedHom_line hs (characterDiscOfFreeGroup_holds p Y S₀ O h x hs ch).2.2
  obtain ⟨n, n0, -, n2, -, n4, n5⟩ := exists_abelianization_coordinates hs
  obtain ⟨E, hE⟩ : ∃ E : (Ix h → ℤ_[p]) →ₗ[ℤ_[p]] Ix h → ℤ_[p], ∀ v, (∀ l ∈ Λ, NodalCurveWithGroup.IsCharacterCocyclePair O 1 l → ∑ i, zC p (E v i) * l (x i) = ∑ i, zC p (v i) * l (x i)) ∧
      ((∀ l ∈ Λ, NodalCurveWithGroup.IsCharacterCocyclePair O 1 l → ∑ i, zC p (v i) * l (x i) = 0) → E v = 0) := by
    let _ : Algebra ℤ_[p] ℂ_[p] := (zC p).toAlgebra
    have : Module.IsTorsionFree ℤ_[p] ℂ_[p] := Module.isTorsionFree_iff_algebraMap_injective.2 isometry_padicInt_coe_padicComplex.injective
    obtain ⟨E, hE⟩ := exists_endomorphism_killing_ker (LinearMap.pi fun l : {l ∈ Λ | NodalCurveWithGroup.IsCharacterCocyclePair O 1 l} => Fintype.linearCombination ℤ_[p] (l.1 ∘ x))
    exact ⟨E, fun v => ⟨fun l a b => congrFun (hE v).1 ⟨l, a, b⟩, fun o => (hE v).2 (funext fun l => o l l.2.1 l.2.2)⟩⟩
  choose ε e1 e2 using fun u => n4 (E (n u))
  have e u l (z : NodalCurveWithGroup.IsCharacterCocyclePair (p := p) O 1 l) : l (ε u) = ∑ i, zC p (E (n u) i) * l (x i) := by rw [n5 _ (e1 u) l z, e2]
  refine ⟨fun u => l₀ (ε u), ⟨⟨continuousOn_const, ?_, rfl, fun u o v o' => ⟨by simp, ?_⟩⟩, fun u _ => b.2 _ (e1 u)⟩, fun u o => ⟨fun k => ⟨o, fun l a z => ?_⟩, fun k => ?_⟩⟩
  · simp only [e _ _ b.1]
    exact continuousOn_finsetSum _ fun i _ => ((isometry_padicInt_coe_padicComplex.continuous.comp ((continuous_apply i).comp E.continuous_on_pi)).comp_continuousOn n0).mul continuousOn_const
  · simp [e _ _ b.1, n2 u o v o', add_mul, Finset.sum_add_distrib]
  · rw [n5 u o l z, ← (hE _).1 l a z, ← e u l z]
    exact f _ (e1 u) k l z
  · simp [e _ _ b.1, (hE _).2 fun l a z => (n5 u o l z).symm.trans (k.2 l a z)]
end
theorem subdiscAnalyticVanishing_holds : SubdiscAnalyticVanishing := by
  rintro p _ Y S O h x hs ch X A - - rfl φ m
  refine ⟨fun l ζ fo t d g => eq_zero_on_subdisc_of_eq_zero_on_torsion hs S ch _ m fun ξ t' d' => eq_zero_at_torsion_of_isGermAt_zero hs S ch fo.1 m (fun u _ k => d u ((fo.2 u).1 k)) t (fun u _ k => d' u ((fo.2 u).1 k)) t' g,
    eq_zero_on_subdisc_of_eq_zero_on_torsion hs S ch _ m, (exists_free_line_on_subdisc hs S ch _).imp fun l a => ⟨a.1, fun u => a.2 u trivial⟩⟩
end ProPGrothendieck.HyperbolicCurves
