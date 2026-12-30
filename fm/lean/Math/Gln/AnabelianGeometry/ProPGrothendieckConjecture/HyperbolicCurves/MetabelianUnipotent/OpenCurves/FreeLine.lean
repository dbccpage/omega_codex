import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.CohomologyCoordinates
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.Part01

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter NormedSpace PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion
theorem zero_cocycle_of_continuous_character {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q} {ψ : Q → ℂ_[p]} (a : ContinuousOn ψ O) (b : ψ 1 = 1) (c : ∀ u ∈ O, ∀ v ∈ O, ψ (u * v) = ψ u * ψ v) : NodalCurveWithGroup.IsCharacterCocyclePair O ψ 0 :=
  ⟨a, continuousOn_const, b, fun u m v m' => ⟨c u m v m', by simp⟩⟩
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {O : Subgroup Q} {r : ℕ} {x : Fin (r + 1) → Q} (hp : p ≠ 2) (r1 : 1 ≤ r) (fr : Fr p O x)
include fr
omit [T2Space Q] [TotallyDisconnectedSpace Q] in
theorem eventually_pow_eq_one_and_eq_of_near₂ {l : Q → ℂ_[p]} (hb : IsBoundedHom O l) {ζ : CharacterSpace₂ p O} (fe : ∀ u ∈ O, l u = 0 → ζ.1 u = 1) (t : Tr ζ) :
    ∀ᶠ n : ℕ in atTop, (∀ u ∈ O, ζ.1 u ^ p ^ (n + 2) = 1) ∧ ∀ u ∈ O, ∀ v ∈ O, ‖l u - l v‖ * p ^ n ≤ 1 → ζ.1 u = ζ.1 v := by
  obtain ⟨m, t⟩ := t
  have f : ({x : ℂ_[p] | x ^ p ^ m = 1} \ {1}).Finite := by
    classical
    refine Set.Finite.sdiff (((Polynomial.nthRoots (p ^ m) (1 : ℂ_[p])).toFinset.finite_toSet).subset fun x hx => ?_)
    simpa [Polynomial.mem_nthRoots (pow_pos (Fact.out : p.Prime).pos m)] using hx
  obtain ⟨ε, e0, he⟩ := (ζ.2.1.1.preimage_isClosed_of_isClosed (O.isClosed_of_isOpen fr.1) f.isClosed).isCompact.exists_forall_le' (a := 0)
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
include hp r1
theorem eq_zero_at_torsion_of_isGermAt_zero₂ {l : Q → ℂ_[p]} (b : IsBoundedHom O l) {φ} (m : φ ∈ AnalyticFunctionAlgebra₂ p O) {ζ ξ : CharacterSpace₂ p O} (fe : ∀ u ∈ O, l u = 0 → ζ.1 u = 1) (t : Tr ζ)
    (fe' : ∀ u ∈ O, l u = 0 → ξ.1 u = 1) (t' : Tr ξ) (g : IsGermAt l ζ φ 0) : φ ξ = 0 := by
  classical
  have W := (ringLawsAndGerms_holds p Q O r x hp r1 fr).2
  obtain ⟨n, ⟨h1, h2⟩, h3, h4⟩ := ((eventually_pow_eq_one_and_eq_of_near₂ fr b fe t).and (eventually_pow_eq_one_and_eq_of_near₂ fr b fe' t')).exists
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
theorem exists_padicInt_coords_of_homs : ∃ n : Q → Fin (r + 1) → ℤ_[p], ContinuousOn n O ∧ n 1 = 0 ∧ (∀ u ∈ O, ∀ v ∈ O, n (u * v) = n u + n v) ∧
    (∀ i, n (x i) = Pi.single i 1) ∧ (∀ a, ∃ u ∈ O, n u = a) ∧ ∀ u ∈ O, ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair O 1 l → l u = ∑ i, zC p (n u i) * l (x i) := by
  choose! n hn using (exponentialLogarithm_ec_holds p Q O r x hp r1 fr).2.2.2.2.2
  have xO : ∀ i, x i ∈ O := fun i => fr.2.2.elim fun z o => o.1 i ▸ (z i).2
  have y := fun w => (exponentialLogarithm_ec_holds p Q O r x hp r1 fr).2.2.2.1 1 w ⟨continuousOn_const, continuousOn_const, rfl, fun _ _ _ _ => by simp⟩
  have q : ∀ j k, ec (p := p) O x 1 (Pi.single j 1) (x k) = Pi.single (M := fun _ => ℂ_[p]) j 1 k := fun j => congrFun (y _).2.1
  have e : ∀ u ∈ O, ∀ j, zC p (n u j) = ec O x 1 (Pi.single j 1) u := fun u m j => by simp [hn u m _ (y _).1, q, Pi.single_apply]
  have c : ContinuousOn n O := continuousOn_pi.2 fun j => isometry_padicInt_coe_padicComplex.isEmbedding.isInducing.continuousOn_iff.2 ((y _).1.2.1.congr fun u m => e u m j)
  have n1 : n 1 = 0 := funext fun j => isometry_padicInt_coe_padicComplex.injective (by rw [e _ O.one_mem, trivial_cocycle_map_one (y _).1, Pi.zero_apply, map_zero])
  have a : ∀ u ∈ O, ∀ v ∈ O, n (u * v) = n u + n v := fun u m v m' => funext fun j => isometry_padicInt_coe_padicComplex.injective (by
    rw [Pi.add_apply, map_add, e _ (mul_mem m m'), e u m, e v m', trivial_cocycle_map_mul (y _).1 m m'])
  have b : ∀ i, n (x i) = Pi.single i 1 := fun i => funext fun j => isometry_padicInt_coe_padicComplex.injective (by rw [e _ (xO i), q]; by_cases o : i = j <;> simp [o, eq_comm])
  refine ⟨n, c, n1, a, b, fun v => ((exponentialLogarithm_ec_holds p Q O r x hp r1 fr).2.2.2.2.1 v).imp fun u o => ⟨o.1, funext fun j => isometry_padicInt_coe_padicComplex.injective ?_⟩, hn⟩
  simp [e u o.1, o.2 _ (y _).1, q, Pi.single_apply]
theorem boundedHom_characterSpace_function_aux : ∀ Λ l θ (φ : CharacterSpace₂ p O → ℂ_[p]), IsBoundedHom O l → θ < 1 → IsAnalyticAlongLineWithGrowth l θ φ → (∀ u ∈ CommonHomKernel (p := p) O Λ, l u = 0) → (∀ ζ, Tr ζ → (∀ u ∈ CommonHomKernel O Λ, ζ.1 u = 1) → φ ζ = 0) →
    ∀ n z ψ, IsExponentialOnLine l n z ψ → (∀ u ∈ CommonHomKernel O Λ, ψ.1 u = 1) → φ ψ = 0 := by
  classical
  intro Λ l θ φ hb t1 ⟨c, w⟩ lk hz m z ψ ow pk
  obtain ⟨n, n0, n1, n2, n3, n4, n5⟩ := exists_padicInt_coords_of_homs hp r1 fr
  choose g g0 g1 g2 g3 using fun ψ : CharacterSpace₂ p O => exists_continuous_character_of_norm_sub_one_lt (ψ.1 ∘ x) (((exponentialLogarithm_ec_holds p Q O r x hp r1 fr).1 _).2 ⟨ψ, rfl⟩)
  have g4 : ∀ ψ : CharacterSpace₂ p O, ∀ u ∈ O, ψ.1 u = g ψ (n u) := fun ψ u o => ((((exponentialLogarithm_ec_holds p Q O r x hp r1 fr).2.2.2.1 _ 0 ψ.2.1).2.2.2 (g ψ ∘ n) 0 (zero_cocycle_of_continuous_character ((g0 ψ).comp_continuousOn n0) (by simp [n1, g1])
    fun u o v o' => by simp [n2 u o v o', g2]) (funext fun i => by simp [n3, g3]) rfl).1 o).symm
  obtain ⟨E, hE⟩ : ∃ E : (Fin (r + 1) → ℤ_[p]) →ₗ[ℤ_[p]] Fin (r + 1) → ℤ_[p], ∀ v, (∀ l ∈ Λ, NodalCurveWithGroup.IsCharacterCocyclePair O 1 l → ∑ i, zC p (E v i) * l (x i) = ∑ i, zC p (v i) * l (x i)) ∧
      ((∀ l ∈ Λ, NodalCurveWithGroup.IsCharacterCocyclePair O 1 l → ∑ i, zC p (v i) * l (x i) = 0) → E v = 0) := by
    let _ : Algebra ℤ_[p] ℂ_[p] := (zC p).toAlgebra
    have : Module.IsTorsionFree ℤ_[p] ℂ_[p] := Module.isTorsionFree_iff_algebraMap_injective.2 isometry_padicInt_coe_padicComplex.injective
    obtain ⟨E, hE⟩ := exists_endomorphism_killing_ker (LinearMap.pi fun l : {l ∈ Λ | NodalCurveWithGroup.IsCharacterCocyclePair O 1 l} => Fintype.linearCombination ℤ_[p] (l.1 ∘ x))
    exact ⟨E, fun v => ⟨fun l a b => congrFun (hE v).1 ⟨l, a, b⟩, fun o => (hE v).2 (funext fun l => o l l.2.1 l.2.2)⟩⟩
  choose ε e1 e2 using fun u => n4 (E (n u))
  have ek : ∀ u ∈ O, u⁻¹ * ε u ∈ CommonHomKernel O Λ := fun u o => ⟨mul_mem (inv_mem o) (e1 u), fun l a b => by
    have := trivial_cocycle_map_mul b o (mul_mem (inv_mem o) (e1 u))
    rwa [mul_inv_cancel_left, n5 _ (e1 u) l b, e2, (hE _).1 l a b, ← n5 u o l b, left_eq_add] at this⟩
  obtain ⟨P, hP⟩ : ∃ P : CharacterSpace₂ p O → CharacterSpace₂ p O, ∀ ψ, ∀ u ∈ O, (P ψ).1 u = ψ.1 (ε u) := ⟨fun ψ => ⟨(O : Set Q).indicator (g ψ ∘ E ∘ n), d1_mono le_rfl
    (zero_cocycle_of_continuous_character (((g0 ψ).comp E.continuous_on_pi).comp_continuousOn n0) (by simp [n1, g1]) fun u o v o' => by simp [n2 u o v o', g2]) fun u o => Set.indicator_of_mem o _,
      fun u o => Set.indicator_of_notMem o _⟩, fun ψ u o => (Set.indicator_of_mem o _).trans (by rw [g4 ψ _ (e1 u), e2]; rfl)⟩
  have e : P ψ = ψ := Subtype.ext (funext fun u => by
    by_cases o : u ∈ O
    · rw [hP ψ u o, ← mul_inv_cancel_left u (ε u), (ψ.2.1.2.2.2 u o _ (ek u o).1).1, pk _ (ek u o), mul_one]
    · rw [ψ.2.2 u o, (P ψ).2.2 u o])
  rw [← e]
  refine smallGrowthVanishing_holds p Q O r x hp r1 fr l θ (φ ∘ P) hb t1 ⟨c, fun k => ?_⟩ (fun ζ ⟨j, t⟩ => hz _ ⟨j, fun u o => by rw [hP ζ u o, t _ (e1 u)]⟩ fun u o => ?_) m z ψ ow
  · obtain ⟨s, a, f, R, M, r1, r2, r3⟩ := w k
    refine ⟨s, fun i => ⟨_, e1 (a i)⟩, f, R, M, r1, r2, fun z ψ o => ?_⟩
    simpa only [hP ψ _ (a _).2, Function.comp_apply] using r3 z (P ψ) ⟨o.1, fun u q => by
      rw [hP ψ u q, o.2 _ (e1 u), ← mul_inv_cancel_left u (ε u), trivial_cocycle_map_mul hb.1 q (ek u q).1, lk _ (ek u q), add_zero]⟩
  · rw [hP ζ u o.1, g4 ζ _ (e1 u), e2, (hE _).2 fun l a b => (n5 u o.1 l b).symm.trans (o.2 l a b), g1]
theorem eq_zero_on_subdisc_of_torsion_points (Λ : Set (Q → ℂ_[p])) {φ} (m : φ ∈ AnalyticFunctionAlgebra₂ p O) (k : ∀ ζ, Tr ζ → (∀ u ∈ CommonHomKernel O Λ, ζ.1 u = 1) → φ ζ = 0)
    (ψ : CharacterSpace₂ p O) (d : ∀ u ∈ CommonHomKernel O Λ, ψ.1 u = 1) : φ ψ = 0 := by
  obtain ⟨l, n, z, b, o⟩ := (exponentialLogarithm_ec_holds p Q O r x hp r1 fr).2.1 ψ
  by_cases z0 : z = 0
  · exact k ψ ⟨n + 2, fun u hu => by simpa [z0] using o.2 u hu⟩ d
  refine boundedHom_characterSpace_function_aux hp r1 fr Λ l 0 φ b one_pos (((ringLawsAndGerms_holds p Q O r x hp r1 fr).2 l b).1 φ m) (fun u hu => ?_) k n z ψ o d
  have p1 := rw_p1 (p := p)
  have e : ‖(p : ℂ_[p]) ^ (n + 2) * z * l u‖ ≤ (p : ℝ)⁻¹ := by
    rw [norm_mul, norm_mul, norm_pow, mp_norm_p]
    refine (mul_le_of_le_one_right (by positivity) (b.2 u hu.1)).trans ((mul_le_mul_of_nonneg_left o.1 (by positivity)).trans ?_)
    rw [pow_add, mul_right_comm, ← mul_pow, inv_mul_cancel₀ (by positivity), one_pow, one_mul]
    exact pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ p1.le) two_ne_zero
  have := ((ex_holds₂ p ℂ_[p] hp (by simp)).1 _ 0 e (by simp)).2.1
  rw [← o.2 u hu.1, d u hu, one_pow, NormedSpace.exp_zero, sub_self, norm_zero, sub_zero, eq_comm, norm_eq_zero] at this
  exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero (p3_p0 _) z0)
theorem exists_isBoundedHom_free_on_subdisc (Λ : Set (Q → ℂ_[p])) : ∃ l, IsBoundedHom (p := p) O l ∧ ∀ u ∈ O, l u = 0 ↔ u ∈ CommonHomKernel O Λ := by
  obtain ⟨l₀, b, f⟩ := (exponentialLogarithm_ec_holds p Q O r x hp r1 fr).2.2.1
  obtain ⟨n, n0, -, n2, -, n4, n5⟩ := exists_padicInt_coords_of_homs hp r1 fr
  obtain ⟨E, hE⟩ : ∃ E : (Fin (r + 1) → ℤ_[p]) →ₗ[ℤ_[p]] Fin (r + 1) → ℤ_[p], ∀ v, (∀ l ∈ Λ, NodalCurveWithGroup.IsCharacterCocyclePair O 1 l → ∑ i, zC p (E v i) * l (x i) = ∑ i, zC p (v i) * l (x i)) ∧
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
theorem openSubdiscAnalyticVanishing_holds : CD5 := by
  rintro p _ X hp Q _ _ _ _ _ _ A O r x r1 fr rfl - φ m
  exact ⟨fun l ζ fo t d g => eq_zero_on_subdisc_of_torsion_points hp r1 fr _ m fun ξ t' d' => eq_zero_at_torsion_of_isGermAt_zero₂ hp r1 fr fo.1 m (fun u _ k => d u ((fo.2 u).1 k)) t (fun u _ k => d' u ((fo.2 u).1 k)) t' g,
    eq_zero_on_subdisc_of_torsion_points hp r1 fr _ m, (exists_isBoundedHom_free_on_subdisc hp r1 fr _).imp fun l a => ⟨a.1, fun u => a.2 u trivial⟩⟩
end ProPGrothendieck.HyperbolicCurves
