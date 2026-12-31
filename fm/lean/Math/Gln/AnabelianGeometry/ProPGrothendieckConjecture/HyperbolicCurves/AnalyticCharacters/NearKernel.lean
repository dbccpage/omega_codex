import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.Characters
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.GrowthBounds.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Rows.SeriesValues
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.SeriesCocycles.PowerSeriesIdentity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.SenOperator.Descent
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.Exponential

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter NormedSpace PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {O : Subgroup Q} {r : ℕ} {x : Fin (r + 1) → Q} (ec' : CharactersCocyclesFromValues) (hp : p ≠ 2) (r1 : 1 ≤ r) (fr : Fr p O x)
include ec' hp r1 fr
theorem nearKernel_ker {ψ : Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ 0) {m : ℕ} (hm : ∀ u ∈ O, ψ u ^ p ^ m = 1) {u : Q} (hu : u ∈ O) (hn : ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair (p := p) O 1 l → l u = 0) : ψ u = 1 := by
  obtain ⟨-, -, -, E, -, s3⟩ := ec' p Q O r x hp r1 fr
  have xO : ∀ i, x i ∈ O := fun i => by obtain ⟨-, -, w, e, -⟩ := fr; rw [e]; exact (w i).2
  have hz := fun i => hm _ (xO i)
  have iso : Isometry (zC p) := AddMonoidHomClass.isometry_of_norm _ norm_zC₂
  have E1 := fun w => E 1 w ⟨continuousOn_const, continuousOn_const, rfl, fun _ _ _ _ => by simp⟩
  let L := fun i => ec O x 1 (Pi.single i (1 : ℂ_[p]))
  have Lx : ∀ i j, L i (x j) = (Pi.single i (1 : ℂ_[p]) : _ → _) j := fun i j => congrFun (E1 _).2.1 j
  choose! ν hν using s3
  have k' : ∀ u ∈ O, ∀ i, zC p (ν u i) = L i u := fun u hu i => by
    rw [hν u hu (L i) (E1 _).1]; simp [Lx, Pi.single_apply]
  have ad : ∀ u ∈ O, ∀ v ∈ O, ∀ i, ν (u * v) i = ν u i + ν v i := fun u hu v hv i => iso.injective (by
    rw [map_add, k' _ hu, k' _ hv, k' _ (mul_mem hu hv)]; simpa using ((E1 _).1.2.2.2 u hu v hv).2)
  have o : ∀ i, ψ (x i) ^ (0 : ℤ_[p]).appr m = 1 := fun i => by rw [pow_appr_eq_of_toZModPow_eq (a := 0) (hz i) (by simp), pow_zero]
  have := ((E ψ 0 z).2.2.2 (fun u => ∏ i, ψ (x i) ^ (ν u i).appr m) 0 ⟨continuousOn_finsetProd _ fun i _ => (continuous_pow_appr (hz i)).comp_continuousOn
    (iso.isEmbedding.isInducing.continuousOn_iff.2 ((E1 _).1.2.1.congr fun u hu => k' u hu i)), continuousOn_const, Finset.prod_eq_one fun i _ => ?_,
    fun u hu v hv => ⟨by simp only [ad u hu v hv, pow_appr_add₂ (hz _), Finset.prod_mul_distrib], by simp⟩⟩ (funext fun j => ?_) rfl).1 hu
  · rw [← this]
    exact Finset.prod_eq_one fun i _ => by rw [iso.injective (((k' u hu i).trans (hn _ (E1 _).1)).trans (map_zero _).symm), o]
  · have := ad 1 O.one_mem 1 O.one_mem i
    rw [mul_one, left_eq_add] at this
    rw [this, o]
  · have e : ∀ i, ψ (x i) ^ (ν (x j) i).appr m = if i = j then ψ (x i) else 1 := fun i => by
      have := (k' _ (xO j) i).trans (Lx i j)
      split_ifs with c
      · subst c
        rw [Pi.single_eq_same, ← map_one (zC p)] at this
        rw [iso.injective this, pow_appr_eq_of_toZModPow_eq (a := 1) (hz i) (by simp), pow_one]
      · rw [Pi.single_eq_of_ne' c, ← map_zero (zC p)] at this
        rw [iso.injective this, o]
    simp [e]
theorem eventually_pow_eq_one_and_eq_of_norm_sub_le {l : Q → ℂ_[p]} (hb : IsBoundedHom O l) (fe : HasMinimalKernel O l) {ζ : CharacterSpace₂ p O} (t : Tr ζ) :
    ∀ᶠ n : ℕ in atTop, (∀ u ∈ O, ζ.1 u ^ p ^ (n + 2) = 1) ∧ ∀ u ∈ O, ∀ v ∈ O, ‖l u - l v‖ * p ^ n ≤ 1 → ζ.1 u = ζ.1 v := by
  obtain ⟨m, t⟩ := t
  have f : ({x : ℂ_[p] | x ^ p ^ m = 1} \ {1}).Finite := by
    classical
    refine Set.Finite.sdiff (((Polynomial.nthRoots (p ^ m) (1 : ℂ_[p])).toFinset.finite_toSet).subset fun x hx => ?_)
    simpa [Polynomial.mem_nthRoots (pow_pos (Fact.out : p.Prime).pos m)] using hx
  obtain ⟨ε, e0, he⟩ := (ζ.2.1.1.preimage_isClosed_of_isClosed (O.isClosed_of_isOpen fr.1) f.isClosed).isCompact.exists_forall_le' (a := 0)
    (hb.1.2.1.norm.mono Set.inter_subset_left) fun u hu => norm_pos_iff.2 fun k => hu.2.2 (nearKernel_ker ec' hp r1 fr ζ.2.1 t hu.1 (fe u hu.1 k))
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
end
theorem proTwoSectionsEllipticCurve_of_smallGrowthVanishing (ec : ProPGrothendieck.HyperbolicCurves.CharactersCocyclesFromValues) (wa : ProPGrothendieck.HyperbolicCurves.RingLawsAndGerms) (vn : ProPGrothendieck.HyperbolicCurves.SmallGrowthVanishing) (ei : ProPGrothendieck.HyperbolicCurves.ExponentialRelationSplits) : ProPGrothendieck.HyperbolicCurves.FreeLineConnected := by
  classical
  intro p _ Q _ _ _ _ _ _ O r x hp r1 fr
  obtain ⟨-, e2, ⟨l₀, b₀, f₀⟩, -⟩ := ec p Q O r x hp r1 fr
  have W := (wa p Q O r x hp r1 fr).2
  have A : ∀ φ ∈ AnalyticFunctionAlgebra₂ p O, (∀ ζ, Tr ζ → φ ζ = 0) → φ = 0 := fun φ m h => funext fun ψ => by
    obtain ⟨l, n, z, b, o⟩ := e2 ψ
    exact vn p Q O r x hp r1 fr l 0 φ b one_pos ((W l b).1 φ m) h n z ψ o
  have B : ∀ l, IsBoundedHom O l → HasMinimalKernel O l → ∀ φ ∈ AnalyticFunctionAlgebra₂ p O, ∀ ζ, Tr ζ → IsGermAt l ζ φ 0 → φ = 0 := fun l b fe φ m ζ t g => A φ m fun ξ t' => by
    obtain ⟨n, ⟨h1, h2⟩, h3, h4⟩ := ((eventually_pow_eq_one_and_eq_of_norm_sub_le ec hp r1 fr b fe t).and (eventually_pow_eq_one_and_eq_of_norm_sub_le ec hp r1 fr b fe t')).exists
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
    have y := ei p s n _ _ R M hR bd' z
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
  have i1 : ∀ u ∈ O, (O : Set Q).indicator (1 : Q → ℂ_[p]) u = 1 := fun u hu => Set.indicator_of_mem hu _
  let ζ : CharacterSpace₂ p O := ⟨(O : Set Q).indicator 1, ⟨continuousOn_const.congr i1, continuousOn_const, i1 _ O.one_mem, fun u hu v hv => by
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
