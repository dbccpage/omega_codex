import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.KoszulCocycle
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AnalyticCharacters.NearKernel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AnalyticCharacters.ExponentialLogarithm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AnalyticCharacters.DominantCoefficient

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter NormedSpace PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion
section
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {O : Subgroup Y.Q} {h : ℕ} {x : Ix h → Y.Q} (hs : Y.IsSurfaceSystemOf O x)
include hs
theorem qc_ker {ψ : Y.Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ 0) {m : ℕ} (hm : ∀ u ∈ O, ψ u ^ p ^ m = 1) {u : Y.Q} (hu : u ∈ O) (hn : ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair (p := p) O 1 l → l u = 0) : ψ u = 1 := by
  have xO : ∀ i, x i ∈ O := fun i => by obtain ⟨-, w, e, -⟩ := hs; rw [e]; exact (w i).2
  rw [(character_eq_prod_pow_appr hs z fun i => hm _ (xO i)).2 u hu 0 fun l hl => by simp [hn l hl]]
  exact Finset.prod_eq_one fun i _ => by rw [pow_appr_eq_of_toZModPow_eq (a := 0) (hm _ (xO i)) (by simp), pow_zero]
theorem qc_near {l : Y.Q → ℂ_[p]} (hb : IsBoundedHom O l) (fe : HasMinimalKernel O l) {ζ : CharacterSpace₂ p O} (t : Tr ζ) :
    ∀ᶠ n : ℕ in atTop, (∀ u ∈ O, ζ.1 u ^ p ^ (n + 2) = 1) ∧ ∀ u ∈ O, ∀ v ∈ O, ‖l u - l v‖ * p ^ n ≤ 1 → ζ.1 u = ζ.1 v := by
  obtain ⟨m, t⟩ := t
  have f : ({x : ℂ_[p] | x ^ p ^ m = 1} \ {1}).Finite := by
    classical
    refine Set.Finite.sdiff (((Polynomial.nthRoots (p ^ m) (1 : ℂ_[p])).toFinset.finite_toSet).subset fun x hx => ?_)
    simpa [Polynomial.mem_nthRoots (pow_pos (Fact.out : p.Prime).pos m)] using hx
  obtain ⟨ε, e0, he⟩ := (ζ.2.1.1.preimage_isClosed_of_isClosed (O.isClosed_of_isOpen hs.1) f.isClosed).isCompact.exists_forall_le' (a := 0)
    (hb.1.2.1.norm.mono Set.inter_subset_left) fun u hu => norm_pos_iff.2 fun k => hu.2.2 (qc_ker hs ζ.2.1 t hu.1 (fe u hu.1 k))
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
theorem exists_free_boundedHom_line (e : ∀ (ψ : _ → ℂ_[p]) w, NodalCurveWithGroup.IsCharacterCocyclePair O ψ 0 → ((∃ c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ c ∧ c ∘ x = w ∧ ∀ u ∈ O, ‖c u‖ ≤ ‖w‖) ↔ sy (ψ ∘ x - 1) w = 0)) :
    ∃ l, IsBoundedHom (p := p) O l ∧ HasMinimalKernel O l := by
  obtain ⟨w, w1, w2⟩ := exists_norm_le_one_linearIndependent_padicComplex (p := p) (h + h)
  obtain ⟨c, a, b, k⟩ := (e 1 (w ∘ finSumFinEquiv) ⟨continuousOn_const, continuousOn_const, rfl, by simp⟩).2 (by simp [sy])
  refine ⟨c, ⟨a, fun u hu => (k u hu).trans ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => (norm_le_pi_norm w _).trans w1)⟩, fun u hu h m hm => ?_⟩
  obtain ⟨n, hn⟩ := ((systemsCocyclesSecondHomology_holds p Y O).2 _ x hs).2.2.2 u hu
  have := Fintype.linearIndependent_iff.1 (w2.comp _ finSumFinEquiv.injective) (fun i => n i) (by
    rw [← h, hn _ a]
    exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, ← congrFun b i]; rfl)
  rw [hn m hm]
  exact Finset.sum_eq_zero fun i _ => by rw [PadicInt.coe_eq_zero.1 (this i), map_zero, zero_mul]
end
theorem qc_of (qe : CharacterDiscOfFreeGroup) (qw : ProperRingLawsAndGerms) (qv : ProperSmallGrowthVanishing) : AnalyticAlgebraDomainProperties := by
  classical
  intro p _ Y S₀ O h₀ x hs ch
  have hp := Y.odd
  obtain ⟨-, e2, e3⟩ := qe p Y S₀ O h₀ x hs ch
  obtain ⟨l₀, b₀, f₀⟩ := exists_free_boundedHom_line hs e3
  have W := (qw p Y S₀ O h₀ x hs ch).2
  have A : ∀ φ ∈ AnalyticFunctionAlgebra₂ p O, (∀ ζ, Tr ζ → φ ζ = 0) → φ = 0 := fun φ m h => funext fun ψ => by
    obtain ⟨l, n, z, b, o⟩ := e2 ψ
    exact qv p Y S₀ O h₀ x hs ch l 0 φ b one_pos ((W l b).1 φ m) h n z ψ o
  have B : ∀ l, IsBoundedHom O l → HasMinimalKernel O l → ∀ φ ∈ AnalyticFunctionAlgebra₂ p O, ∀ ζ, Tr ζ → IsGermAt l ζ φ 0 → φ = 0 := fun l b fe φ m ζ t g => A φ m fun ξ t' => by
    obtain ⟨n, ⟨h1, h2⟩, h3, h4⟩ := ((qc_near hs b fe t).and (qc_near hs b fe t')).exists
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
  refine ⟨?_, fun ⟨δ, m, n, h⟩ => n (A δ m fun ζ t => not_not.1 (h ζ t)), B⟩
  have i1 : ∀ u ∈ O, (O : Set Y.Q).indicator (1 : Y.Q → ℂ_[p]) u = 1 := fun u hu => Set.indicator_of_mem hu _
  let ζ : CharacterSpace₂ p O := ⟨(O : Set Y.Q).indicator 1, ⟨continuousOn_const.congr i1, continuousOn_const, i1 _ O.one_mem, fun u hu v hv => by
    simp [i1 _ hu, i1 _ hv, i1 _ (mul_mem hu hv)]⟩, fun u hu => Set.indicator_of_notMem hu _⟩
  have t : Tr ζ := ⟨0, fun u hu => by simpa using i1 u hu⟩
  have : Nontrivial (AnalyticFunctionAlgebra₂ p O) := ⟨0, 1, fun h => zero_ne_one (congrFun (congrArg Subtype.val h) ζ)⟩
  have : NoZeroDivisors (AnalyticFunctionAlgebra₂ p O) := ⟨fun {φ φ'} h => by
    have G := fun φ : AnalyticFunctionAlgebra₂ p O => ((W l₀ b₀).2 0 φ.1 ((W l₀ b₀).1 _ φ.2)).2.2 ζ t
    obtain ⟨f, g, -⟩ := (G φ).1
    obtain ⟨f', g', -⟩ := (G φ').1
    have k := (((G φ).2 f g).2.2 _ f' g').2
    have z : f * f' = 0 := (G (φ * φ')).1.unique k (by rw [h]; exact ⟨⟨0, series_bounded_zero le_rfl⟩, fun z _ _ _ => (mp_zero z).symm⟩)
    exact (mul_eq_zero.1 z).imp (fun e : f = 0 => Subtype.ext (B l₀ b₀ f₀ _ φ.2 ζ t (e ▸ g))) fun e : f' = 0 => Subtype.ext (B l₀ b₀ f₀ _ φ'.2 ζ t (e ▸ g'))⟩
  exact NoZeroDivisors.to_isDomain _
end ProPGrothendieck.HyperbolicCurves
