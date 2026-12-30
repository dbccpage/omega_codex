import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.CommutatorTraces
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Subdisc.FreeLine

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter NormedSpace PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion
variable {p : ℕ} [Fact p.Prime] {Q Q' : Type} [Group Q] [TopologicalSpace Q] [Group Q'] [TopologicalSpace Q']
def discCharacterOfContinuousMul (f : Q → ℂ_[p]) (c : Continuous f) (o : f 1 = 1) (m : ∀ a b, f (a * b) = f a * f b) : CharacterSpace₂ p (⊤ : Subgroup Q) :=
  ⟨f, ⟨c.continuousOn, continuousOn_const, o, fun a _ b _ => ⟨m a b, by simp⟩⟩, fun _ h => absurd trivial h⟩
theorem t8_c (ψ : CharacterSpace₂ p (⊤ : Subgroup Q)) : Continuous ψ.1 := continuousOn_univ.1 ψ.2.1.1
theorem t8_o (ψ : CharacterSpace₂ p (⊤ : Subgroup Q)) : ψ.1 1 = 1 := ψ.2.1.2.2.1
theorem t8_m (ψ : CharacterSpace₂ p (⊤ : Subgroup Q)) (a b) : ψ.1 (a * b) = ψ.1 a * ψ.1 b := (ψ.2.1.2.2.2 a trivial b trivial).1
theorem t8_z {l : Q → ℂ_[p]} (c : Continuous l) (m : ∀ a b, l (a * b) = l a + l b) : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l := ⟨continuousOn_const, c.continuousOn, rfl, fun a _ b _ => ⟨by simp, by simp [m]⟩⟩
theorem t8_pull (P : CharacterSpace₂ p (⊤ : Subgroup Q') → CharacterSpace₂ p (⊤ : Subgroup Q)) (ε : Q → Q') (c : Q → ℂ_[p]) (m : ℕ) (hc : ∀ u, c u ^ p ^ m = 1) (hP : ∀ ψ u, (P ψ).1 u = c u * ψ.1 (ε u))
    (hb : ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair (p := p) ⊤ 1 l → NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 (l ∘ ε)) {φ} (h : φ ∈ AnalyticFunctionAlgebra₂ p (⊤ : Subgroup Q)) : φ ∘ P ∈ AnalyticFunctionAlgebra₂ p (⊤ : Subgroup Q') := Algebra.subset_adjoin fun l hl => by
  have p1 := rw_p1 (p := p)
  obtain ⟨c0, w⟩ := wt_zero_of_mem_la (l := l ∘ ε) ⟨hb l hl.1, fun u _ => hl.2 _ trivial⟩ h
  refine growth_of_character_sum_bound c0 fun n => ?_
  obtain ⟨s, a, f, R, M, r, b, w⟩ := w (n + m)
  have q : (p : ℝ) ^ n ≤ p ^ (n + m) := pow_le_pow_right₀ p1.le (Nat.le_add_right _ _)
  refine ⟨Fin s, inferInstance, fun k => ⟨ε (a k), trivial⟩, fun k => c (a k) • f k, fun k => overconvergent_of_bound (series_bounded_smul _ (b k)) (q.trans_lt r), fun z ψ o => ?_⟩
  have e : ‖(p : ℂ_[p]) ^ (n + 2) * z‖ < (p : ℝ)⁻¹ := by
    rw [norm_mul, norm_pow, mp_norm_p]
    refine (mul_le_mul_of_nonneg_left o.1 (by positivity)).trans_lt ?_
    rw [pow_add, mul_right_comm, ← mul_pow, inv_mul_cancel₀ (by positivity), one_pow, one_mul, pow_two]
    exact mul_lt_of_lt_one_left (by positivity) (inv_lt_one_of_one_lt₀ p1)
  obtain ⟨e1, e2⟩ := w z (P ψ) ⟨o.1.trans q, fun u _ => by
    have k := map_pow_and_exp_pow_of_isBoundedHom hl e (u := ε u) trivial (p ^ m)
    rw [hP, mul_pow, add_right_comm, pow_add p, mul_comm (p ^ _), pow_mul, hc, one_pow, one_mul, mul_comm (p ^ m), pow_mul, o.2 _ trivial, k.2, k.1]
    congr 1
    push_cast
    simp only [Function.comp]
    ring⟩
  refine ⟨e1.trans (Finset.sum_congr rfl fun k _ => ?_), by simpa using e2⟩
  rw [hP, mp_smul]; ring
section
variable [CompactSpace Q] {O : Subgroup Q}
theorem t8_near (cO : IsClosed (O : Set Q)) {l : Q → ℂ_[p]} (hb : IsBoundedHom O l) {ζ : CharacterSpace₂ p O} (fe : ∀ u ∈ O, l u = 0 → ζ.1 u = 1) (t : Tr ζ) :
    ∀ᶠ n : ℕ in atTop, (∀ u ∈ O, ζ.1 u ^ p ^ (n + 2) = 1) ∧ ∀ u ∈ O, ∀ v ∈ O, ‖l u - l v‖ * p ^ n ≤ 1 → ζ.1 u = ζ.1 v := by
  obtain ⟨m, t⟩ := t
  have f : ({x : ℂ_[p] | x ^ p ^ m = 1} \ {1}).Finite := by
    classical
    refine Set.Finite.sdiff (((Polynomial.nthRoots (p ^ m) (1 : ℂ_[p])).toFinset.finite_toSet).subset fun x hx => ?_)
    simpa [Polynomial.mem_nthRoots (pow_pos (Fact.out : p.Prime).pos m)] using hx
  obtain ⟨ε, e0, he⟩ := (ζ.2.1.1.preimage_isClosed_of_isClosed cO f.isClosed).isCompact.exists_forall_le' (a := 0)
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
theorem t8_line (hp : p ≠ 2) (cO : IsClosed (O : Set Q)) {l : Q → ℂ_[p]} (b : IsBoundedHom O l) {φ} (m : φ ∈ AnalyticFunctionAlgebra₂ p O) {ζ ξ : CharacterSpace₂ p O} (fe : ∀ u ∈ O, l u = 0 → ζ.1 u = 1) (t : Tr ζ)
    (fe' : ∀ u ∈ O, l u = 0 → ξ.1 u = 1) (t' : Tr ξ) (g : IsGermAt l ζ φ 0) : φ ξ = 0 := by
  classical
  obtain ⟨n, ⟨h1, h2⟩, h3, h4⟩ := ((t8_near cO b fe t).and (t8_near cO b fe' t')).exists
  obtain ⟨c, w⟩ := wt_zero_of_mem_la b m
  obtain ⟨s, a, f, R, M, hR, bd, w⟩ := w n
  have p1 := rw_p1 (p := p)
  have q1 : (p : ℝ)⁻¹ ≤ p ^ n := (inv_le_one_of_one_le₀ p1.le).trans (one_le_pow₀ p1.le)
  have p0 : p ^ (n + 2) ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have n1 : ∀ k, ‖ζ.1 (a k)‖ = 1 := fun k => (pow_eq_one_iff_of_nonneg (norm_nonneg _) p0).1 (by rw [← norm_pow, h1 _ (a k).2, norm_one])
  have bd' := fun k => bd_smul_le (n1 k).le (bd k)
  have G := rw_sum mp_holds hp Finset.univ _ _ fun k => (rw_ex mp_holds hp (b.2 _ (a k).2)).mul mp_holds hp
    (show HasSeriesValuesNearZero (ζ.1 (a k) • f k) _ from ⟨⟨M, series_bounded_mono (bd' k) (by positivity) (q1.trans hR.le) le_rfl⟩, fun z _ => mp_smul _ _ z⟩)
  have z := gj_unique b (ζ := ζ) (φ := φ) ⟨G.1, fun z ψ hz e => by
    rw [G.2 z hz, (w z ψ ⟨hz.le.trans q1, fun v hv => ?_⟩).1]
    · exact Finset.sum_congr rfl fun k _ => by rw [e _ (a k).2]; ring
    · have := exp_mul_intCast_eq_zpow ex_holds₂ hp (x := z * l v) ((norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (b.2 v hv)).trans hz.le)) (p ^ (n + 2) : ℕ)
      rw [e v hv, mul_pow, h1 v hv, one_mul, ← zpow_natCast, ← this]
      congr 1
      push_cast
      ring⟩ g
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
end
theorem t8_two [CompactSpace Q] (hp : p ≠ 2) {l l' : Q → ℂ_[p]} (hl : IsBoundedHom ⊤ l) (hl' : IsBoundedHom ⊤ l') {a b} (ma : a ∈ AnalyticFunctionAlgebra₂ p (⊤ : Subgroup Q)) (mb : b ∈ AnalyticFunctionAlgebra₂ p (⊤ : Subgroup Q))
    (h : ∀ (z : ℂ_[p]) ψ ψ', ‖z‖ < (p : ℝ)⁻¹ → (ψ.1 = fun u => exp (z * l u)) → (ψ'.1 = fun u => exp (z * l' u)) → a ψ * b ψ' = a ψ' * b ψ)
    {ζ ξ : CharacterSpace₂ p (⊤ : Subgroup Q)} (t : Tr ζ) (t' : Tr ξ) (k : ∀ s u, l s + l' u = 0 → ζ.1 s * ξ.1 u = 1) : a ζ * b ξ = a ξ * b ζ := by
  have A : ∀ ε : Q →* Q × Q, Continuous ε → ∃ P : CharacterSpace₂ p (⊤ : Subgroup (Q × Q)) → CharacterSpace₂ p (⊤ : Subgroup Q), (∀ ψ, (P ψ).1 = ψ.1 ∘ ε) ∧ ∀ φ ∈ AnalyticFunctionAlgebra₂ p (⊤ : Subgroup Q), φ ∘ P ∈ AnalyticFunctionAlgebra₂ p ⊤ := fun ε c =>
    ⟨fun ψ => discCharacterOfContinuousMul (ψ.1 ∘ ε) ((t8_c ψ).comp c) (by simp [t8_o]) (by simp [t8_m]), fun _ => rfl, fun φ => t8_pull _ ε 1 0 (by simp) (fun _ _ => (one_mul _).symm)
      fun l z => t8_z ((continuousOn_univ.1 z.2.1).comp c) fun a b => by simp [trivial_cocycle_map_mul z]⟩
  obtain ⟨P, p1, p2⟩ := A (.inl Q Q) (Continuous.prodMk_left 1)
  obtain ⟨P', q1, q2⟩ := A (.inr Q Q) (Continuous.prodMk_right 1)
  have cl := continuousOn_univ.1 hl.1.2.1
  have cl' := continuousOn_univ.1 hl'.1.2.1
  have := t8_c ζ
  have := t8_c ξ
  obtain ⟨m, t⟩ := t
  obtain ⟨m', t'⟩ := t'
  let Ξ : CharacterSpace₂ p (⊤ : Subgroup (Q × Q)) := discCharacterOfContinuousMul (fun w => ζ.1 w.1 * ξ.1 w.2) (by fun_prop) (by simp [t8_o]) fun _ _ => by simp only [Prod.fst_mul, Prod.snd_mul, t8_m]; ring
  have := t8_line (l := fun w : Q × Q => l w.1 + l' w.2) hp isClosed_univ ⟨t8_z (by fun_prop) fun _ _ => by simp only [Prod.fst_mul, Prod.snd_mul, trivial_cocycle_map_mul hl.1 trivial trivial, trivial_cocycle_map_mul hl'.1 trivial trivial]; ring,
    fun w _ => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hl.2 _ trivial) (hl'.2 _ trivial))⟩ (sub_mem (mul_mem (p2 a ma) (q2 b mb)) (mul_mem (q2 a ma) (p2 b mb)))
    (ζ := discCharacterOfContinuousMul 1 continuous_const rfl (by simp)) (ξ := Ξ) (fun _ _ _ => rfl) ⟨0, fun _ _ => one_pow _⟩ (fun w _ => k w.1 w.2)
    ⟨m + m', fun w _ => show (_ * _) ^ _ = _ by rw [mul_pow, pow_add, pow_mul, t _ trivial, mul_comm (p ^ m), pow_mul, t' _ trivial]; simp⟩
    ⟨⟨0, series_bounded_zero le_rfl⟩, fun z ψ hz e => (sub_eq_zero.2 (h z _ _ hz (funext fun u => by simp [p1, e, discCharacterOfContinuousMul, trivial_cocycle_map_one hl'.1]) (funext fun u => by simp [q1, e, discCharacterOfContinuousMul, trivial_cocycle_map_one hl.1]))).trans (mp_zero z).symm⟩
  have e1 : P Ξ = ζ := Subtype.ext (funext fun u => by rw [p1]; simp [Ξ, discCharacterOfContinuousMul, t8_o])
  have e2 : P' Ξ = ξ := Subtype.ext (funext fun u => by rw [q1]; simp [Ξ, discCharacterOfContinuousMul, t8_o])
  simpa [e1, e2, sub_eq_zero] using this
end ProPGrothendieck.HyperbolicCurves
