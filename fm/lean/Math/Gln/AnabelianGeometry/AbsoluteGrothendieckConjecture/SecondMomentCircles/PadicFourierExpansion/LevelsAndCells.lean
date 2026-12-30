import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Statements.LatticeDistributions

namespace AbsoluteGrothendieck.SecondMomentDistributions.D
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem d_sum_apply {X α : Type} [TopologicalSpace X] (s : Finset α)
    (F : α → LocallyConstant X ℂ_[p]) (x : X) : (∑ a ∈ s, F a) x = ∑ a ∈ s, F a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, LocallyConstant.add_apply, ih]

theorem existsClopenIndicator_holds : TopologicalExistenceClaim p := by
  intro X _ S hS
  refine ⟨LocallyConstant.charFn ℂ_[p] hS, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · exact (LocallyConstant.charFn_eq_one ℂ_[p] x hS).2 hx
  · exact (LocallyConstant.charFn_eq_zero ℂ_[p] x hS).2 hx

theorem d_ind_norm_le {X : Type} [TopologicalSpace X] {f : LocallyConstant X ℂ_[p]} {S : Set X}
    (hf : IsInd p f S) (x : X) : ‖f x‖ ≤ 1 := by
  by_cases hx : x ∈ S
  · rw [(hf x).1 hx, norm_one]
  · rw [(hf x).2 hx, norm_zero]; exact zero_le_one

theorem d_ind_eq {X : Type} [TopologicalSpace X] {f : LocallyConstant X ℂ_[p]} {S : Set X}
    (hf : IsInd p f S) {x y : X} (h : x ∈ S ↔ y ∈ S) : f x = f y := by
  by_cases hx : x ∈ S
  · rw [(hf x).1 hx, (hf y).1 (h.1 hx)]
  · rw [(hf x).2 hx, (hf y).2 (fun hy => hx (h.2 hy))]

theorem d_ind_mul {X : Type} [TopologicalSpace X] {f g : LocallyConstant X ℂ_[p]} {S T : Set X}
    (hf : IsInd p f S) (hg : IsInd p g T) : IsInd p (f * g) (S ∩ T) := by
  intro x
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · rw [LocallyConstant.mul_apply, (hf x).1 hx.1, (hg x).1 hx.2, one_mul]
  · rw [LocallyConstant.mul_apply]
    by_cases h1 : x ∈ S
    · rw [(hg x).2 (fun h2 => hx ⟨h1, h2⟩), mul_zero]
    · rw [(hf x).2 h1, zero_mul]

theorem invPrimePow_anti {m n : ℕ} (h : n ≤ m) : InvPrimePow₂ p m ≤ InvPrimePow₂ p n := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  exact zpow_le_zpow_right₀ hp1 (neg_le_neg (by exact_mod_cast h))

theorem invPrimePow_pos (n : ℕ) : 0 < InvPrimePow₂ p n := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  exact zpow_pos hp _

theorem d_lev_mono {ι Y : Type} {f : Lat p ι → Y} {n m : ℕ} (hf : Lev p f n) (h : n ≤ m) :
    Lev p f m := fun x y hxy => hf x y fun i => (hxy i).trans (invPrimePow_anti h)

theorem locallyConstantHasLevel_holds : LocallyConstantHasLevel p := by
  intro ι _ Y f
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨δ, hδ, hc⟩ := lebesgue_number_lemma_of_metric (s := Set.univ) isCompact_univ
    (c := fun y : Y => f ⁻¹' {y}) (fun y => f.isLocallyConstant.isOpen_fiber y)
    (fun x _ => Set.mem_iUnion.2 ⟨f x, rfl⟩)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ (inv_lt_one_of_one_lt₀ hp1)
  refine ⟨n, fun x y hxy => ?_⟩
  obtain ⟨c, hc'⟩ := hc x (Set.mem_univ _)
  have hyb : y ∈ Metric.ball x δ := by
    rw [Metric.mem_ball, dist_pi_lt_iff hδ]
    intro i
    rw [dist_eq_norm, ← norm_neg, neg_sub]
    calc ‖x i - y i‖ ≤ InvPrimePow₂ p n := hxy i
      _ < δ := by simpa [InvPrimePow₂, zpow_neg, zpow_natCast, inv_pow] using hn
  have h1 := hc' hyb
  have h2 := hc' (Metric.mem_ball_self hδ)
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at h1 h2
  rw [h2, h1]

theorem d_norm_sub_le_iff (z w : ℤ_[p]) (n : ℕ) :
    ‖z - w‖ ≤ InvPrimePow₂ p n ↔ PadicInt.toZModPow n z = PadicInt.toZModPow n w := by
  rw [InvPrimePow₂, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
    map_sub, sub_eq_zero]

def d_lift {ι : Type} {n : ℕ} (a : ι → ZMod (p ^ n)) : Lat p ι :=
  fun i => (((a i).val : ℕ) : ℤ_[p])

theorem d_toZModPow_lift {ι : Type} {n : ℕ} (a : ι → ZMod (p ^ n)) (i : ι) :
    PadicInt.toZModPow n (d_lift a i) = a i := by
  simp [d_lift]

def d_res {ι : Type} (n : ℕ) (x : Lat p ι) : ι → ZMod (p ^ n) :=
  fun i => PadicInt.toZModPow n (x i)

theorem d_mem_cell_lift {ι : Type} {n : ℕ} (a : ι → ZMod (p ^ n)) (x : Lat p ι) :
    x ∈ cell p n (d_lift a) ↔ d_res n x = a := by
  simp only [cell, Set.mem_ofPred_eq]
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  rw [← InvPrimePow₂, d_norm_sub_le_iff, d_toZModPow_lift]
  rfl

theorem d_mem_cell_iff {ι : Type} (n : ℕ) (a x : Lat p ι) :
    x ∈ cell p n a ↔ ∀ i, ‖x i - a i‖ ≤ InvPrimePow₂ p n := Iff.rfl

theorem d_cell_clopen {ι : Type} [Finite ι] (n : ℕ) (a : Lat p ι) : IsClopen (cell p n a) := by
  have : cell p n a = ⋂ i, (fun x : Lat p ι => x i) ⁻¹' Metric.closedBall (a i) (InvPrimePow₂ p n) := by
    ext x
    simp [cell, Metric.mem_closedBall, dist_eq_norm]
  rw [this]
  exact isClopen_iInter_of_finite fun i =>
    (IsUltrametricDist.isClopen_closedBall (a i) (invPrimePow_pos n).ne').preimage (continuous_apply i)

theorem d_ind_cell_lev {ι : Type} {n : ℕ} {a : Lat p ι} {h : LocallyConstant (Lat p ι) ℂ_[p]}
    (hh : IsInd p h (cell p n a)) : Lev p h n := by
  intro x y hxy
  apply d_ind_eq hh
  constructor
  · intro hx i
    calc ‖y i - a i‖ = ‖(y i - x i) + (x i - a i)‖ := by ring_nf
      _ ≤ max ‖y i - x i‖ ‖x i - a i‖ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ InvPrimePow₂ p n := max_le (by rw [← norm_neg, neg_sub]; exact hxy i) (hx i)
  · intro hy i
    calc ‖x i - a i‖ = ‖(x i - y i) + (y i - a i)‖ := by ring_nf
      _ ≤ max ‖x i - y i‖ ‖y i - a i‖ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ InvPrimePow₂ p n := max_le (hxy i) (hy i)

theorem d_expand {ι : Type} [Fintype ι] [DecidableEq ι] (n : ℕ)
    (f : LocallyConstant (Lat p ι) ℂ_[p]) (hf : Lev p f n)
    (g : (ι → ZMod (p ^ n)) → LocallyConstant (Lat p ι) ℂ_[p])
    (hg : ∀ a, IsInd p (g a) (cell p n (d_lift a))) :
    f = ∑ a, f (d_lift a) • g a := by
  ext x
  rw [d_sum_apply, Finset.sum_eq_single (d_res n x)]
  · have hx : x ∈ cell p n (d_lift (d_res n x)) := (d_mem_cell_lift _ x).2 rfl
    rw [LocallyConstant.smul_apply, (hg _ x).1 hx, smul_eq_mul, mul_one]
    exact hf _ _ hx
  · intro b _ hb
    rw [LocallyConstant.smul_apply, (hg b x).2 (fun h => hb ((d_mem_cell_lift b x).1 h).symm),
      smul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem d_D2_thm : D2_Cut p := by
  intro ι _ _ μ n f hf g hg
  conv_lhs => rw [d_expand n f hf g hg]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, smul_eq_mul]
  rfl

theorem exists_cell_indicators {ι : Type} [Fintype ι] (n : ℕ) :
    ∃ g : (ι → ZMod (p ^ n)) → LocallyConstant (Lat p ι) ℂ_[p],
      ∀ a, IsInd p (g a) (cell p n (d_lift a)) := by
  choose g hg using fun a : ι → ZMod (p ^ n) => existsClopenIndicator_holds (p := p) _ _ (d_cell_clopen n (d_lift a))
  exact ⟨g, hg⟩

theorem d_bound_level {ι : Type} [Fintype ι] (μ : Dist p (Lat p ι)) (c : ℕ)
    (hc : ∀ (n : ℕ) (a : Lat p ι) f, IsInd p f (cell p n a) → ‖μ f‖ ≤ (p : ℝ) ^ (2 * n + c))
    (m : ℕ) (f : LocallyConstant (Lat p ι) ℂ_[p]) (hf : Lev p f m) (h1 : ∀ x, ‖f x‖ ≤ 1) :
    ‖μ f‖ ≤ (p : ℝ) ^ (2 * m + c) := by
  classical
  obtain ⟨g, hg⟩ := exists_cell_indicators (ι := ι) (p := p) m
  rw [d_expand m f hf g hg, map_sum]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro a _
  rw [map_smul, smul_eq_mul, norm_mul]
  calc ‖f (d_lift a)‖ * ‖μ (g a)‖ ≤ 1 * (p : ℝ) ^ (2 * m + c) :=
        mul_le_mul (h1 _) (hc m _ _ (hg a)) (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

theorem orderTwoGrowthRestriction_holds : OrderTwoGrowthRestriction p := by
  intro ι _ μ g S hg ⟨c, hc⟩
  obtain ⟨N, hN⟩ := locallyConstantHasLevel_holds (p := p) ι ℂ_[p] g
  refine ⟨c + 2 * N, fun n a h hh => ?_⟩
  rw [base_res_apply]
  have hlev : Lev p (g * h) (n + N) := by
    intro x y hxy
    rw [LocallyConstant.mul_apply, LocallyConstant.mul_apply,
      d_lev_mono hN (by omega) x y hxy, d_lev_mono (d_ind_cell_lev hh) (by omega) x y hxy]
  have := d_bound_level μ c hc (n + N) (g * h) hlev (fun x => by
    rw [LocallyConstant.mul_apply, norm_mul]
    exact mul_le_one₀ (d_ind_norm_le hg x) (norm_nonneg _) (d_ind_norm_le hh x))
  calc ‖μ (g * h)‖ ≤ (p : ℝ) ^ (2 * (n + N) + c) := this
    _ = (p : ℝ) ^ (2 * n + (c + 2 * N)) := by ring_nf

theorem rationalValuesRestriction_holds : RationalValuesRestriction p := by
  intro X _ μ g S hg hμ f T hf
  rw [base_res_apply]
  exact hμ _ _ (d_ind_mul hg hf)

theorem invarianceRestriction_holds : InvarianceRestriction p := by
  intro X _ μ g S T hg hT hμ f h hfh
  rw [base_res_apply, base_res_apply]
  apply hμ
  intro x
  rw [LocallyConstant.mul_apply, LocallyConstant.mul_apply, hfh,
    d_ind_eq hg (hT x).symm]

theorem fourierBoundPushforward_holds : FourierBoundPushforward p := by
  intro ι ι' μ T B hT hμ ψ h0 hψ
  rw [base_push_apply]
  have hT0 : T 0 = 0 := by
    have := hT 0 0
    rw [add_zero] at this
    exact left_eq_add.1 this
  apply hμ
  · rw [LocallyConstant.coe_comap_apply, hT0, h0]
  · intro x y
    rw [LocallyConstant.coe_comap_apply, LocallyConstant.coe_comap_apply,
      LocallyConstant.coe_comap_apply, hT, hψ]

theorem orderTwoGrowthPushforward_holds : OrderTwoGrowthPushforward p := by
  intro ι ι' _ _ μ g S T k hg hT ⟨c, hc⟩
  obtain ⟨N, hN⟩ := locallyConstantHasLevel_holds (p := p) ι ℂ_[p] g
  refine ⟨c + 2 * k + 2 * N, fun m a h hh => ?_⟩
  rw [base_push_apply, base_res_apply]
  have hlev : Lev p (g * LocallyConstant.comap T h) (m + k + N) := by
    intro x y hxy
    rw [LocallyConstant.mul_apply, LocallyConstant.mul_apply,
      LocallyConstant.coe_comap_apply, LocallyConstant.coe_comap_apply]
    have hgxy : g x = g y := d_lev_mono hN (by omega) x y hxy
    by_cases hx : x ∈ S
    · by_cases hy : y ∈ S
      · rw [hgxy, d_ind_cell_lev hh (T x) (T y)
          (hT x hx y hy m fun i => (hxy i).trans (invPrimePow_anti (by omega)))]
      · exfalso
        have h1 := (hg x).1 hx
        have h2 := (hg y).2 hy
        rw [hgxy, h2] at h1
        exact zero_ne_one h1
    · rw [← hgxy, (hg x).2 hx, zero_mul, zero_mul]
  have := d_bound_level μ c hc (m + k + N) _ hlev (fun x => by
    rw [LocallyConstant.mul_apply, norm_mul, LocallyConstant.coe_comap_apply]
    exact mul_le_one₀ (d_ind_norm_le hg x) (norm_nonneg _) (d_ind_norm_le hh _))
  calc _ ≤ (p : ℝ) ^ (2 * (m + k + N) + c) := this
    _ = (p : ℝ) ^ (2 * m + (c + 2 * k + 2 * N)) := by ring_nf

theorem vanishingOfLocalVanishing_holds : LocalProperty p := by
  intro X _ _ μ S hS hloc
  classical
  choose W hW using fun x : S => hloc x x.2
  obtain ⟨t, ht⟩ := hS.isClosed.isCompact.elim_finite_subcover W
    (fun x => (hW x).1.isOpen) (fun x hx => Set.mem_iUnion.2 ⟨⟨x, hx⟩, (hW ⟨x, hx⟩).2.1⟩)
  have key : ∀ t : Finset S, ∀ f : LocallyConstant X ℂ_[p],
      (∀ y, y ∉ ⋃ i ∈ t, W i → f y = 0) → μ f = 0 := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro f hf
      have : f = 0 := by
        ext y; exact hf y (by simp)
      rw [this, map_zero]
    | insert i t hi ih =>
      intro f hf
      have hf' : f = LocallyConstant.charFn ℂ_[p] (hW i).1 * f +
          (1 - LocallyConstant.charFn ℂ_[p] (hW i).1) * f := by ring
      rw [hf', map_add]
      have e1 : μ (LocallyConstant.charFn ℂ_[p] (hW i).1 * f) = 0 := by
        apply (hW i).2.2
        intro y hy
        rw [LocallyConstant.mul_apply, (LocallyConstant.charFn_eq_zero ℂ_[p] y (hW i).1).2 hy, zero_mul]
      have e2 : μ ((1 - LocallyConstant.charFn ℂ_[p] (hW i).1) * f) = 0 := by
        apply ih
        intro y hy
        rw [LocallyConstant.mul_apply, LocallyConstant.sub_apply, LocallyConstant.one_apply]
        by_cases hyi : y ∈ W i
        · rw [(LocallyConstant.charFn_eq_one ℂ_[p] y (hW i).1).2 hyi, sub_self, zero_mul]
        · rw [hf y (by
            simp only [Finset.mem_insert, Set.mem_iUnion, exists_prop, not_exists, not_and] at hy ⊢
            intro j hj
            rcases hj with rfl | hj
            · exact hyi
            · exact hy j hj), mul_zero]
      rw [e1, e2, add_zero]
  intro f hf
  exact key t f fun y hy => hf y fun hyS => hy (ht hyS)

theorem exists_level_locallyConstant_lattice {ι : Type} [Fintype ι] (f : LocallyConstant (Lat p ι) ℂ_[p]) :
    ∃ n, Lev p f n := locallyConstantHasLevel_holds (p := p) ι ℂ_[p] f

theorem vanishing_of_cell_vanishing : VanishingOfCellVanishing p := by
  intro ι _ μ W hW ⟨n₀, hn₀⟩
  classical
  apply vanishingOfLocalVanishing_holds (p := p) (Lat p ι) μ W hW
  intro x hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hW.isOpen x hx
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨n₁, hn₁⟩ := exists_pow_lt_of_lt_one hr (inv_lt_one_of_one_lt₀ hp1)
  set n := max n₀ n₁ with hn
  have hPn : InvPrimePow₂ p n < r := by
    calc InvPrimePow₂ p n ≤ InvPrimePow₂ p n₁ := invPrimePow_anti (le_max_right _ _)
      _ < r := by simpa [InvPrimePow₂, zpow_neg, zpow_natCast, inv_pow] using hn₁
  have hsub : cell p n x ⊆ W := by
    intro y hy
    apply hball
    rw [Metric.mem_ball, dist_pi_lt_iff hr]
    intro i
    rw [dist_eq_norm]
    exact (hy i).trans_lt hPn
  refine ⟨cell p n x, d_cell_clopen n x, fun i => by simp, fun f hf => ?_⟩
  obtain ⟨m, hm⟩ := exists_level_locallyConstant_lattice f
  set L := max m n
  obtain ⟨g, hg⟩ := exists_cell_indicators (ι := ι) (p := p) L
  rw [d_expand L f (d_lev_mono hm (le_max_left _ _)) g hg, map_sum]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [map_smul, smul_eq_mul]
  by_cases ha : d_lift a ∈ cell p n x
  · rw [hn₀ L (le_trans (le_max_left _ _) (le_max_right m n)) (d_lift a) (hsub ha) (g a) (hg a),
      mul_zero]
  · rw [hf _ ha, zero_mul]

theorem boundFromIndicatorBound_holds : BoundFromIndicatorBound p := by
  intro X _ _ ν R hR f hf
  classical
  have hR0 : 0 ≤ R := by
    have := hR 0 ∅ (fun x => ⟨fun h => absurd h (Set.notMem_empty x), fun _ => rfl⟩)
    exact (norm_nonneg _).trans this
  have exists_place_above₆ : ∀ v : ℂ_[p], IsClopen {x | f x = v} := fun v => f.isLocallyConstant.isClopen_fiber v
  set s := f.range_finite.toFinset with hs
  have hsum : f = ∑ v ∈ s, v • LocallyConstant.charFn ℂ_[p] (exists_place_above₆ v) := by
    ext x
    rw [d_sum_apply, Finset.sum_eq_single (f x)]
    · rw [LocallyConstant.smul_apply, (LocallyConstant.charFn_eq_one ℂ_[p] x (exists_place_above₆ _)).2 rfl,
        smul_eq_mul, mul_one]
    · intro b _ hb
      rw [LocallyConstant.smul_apply,
        (LocallyConstant.charFn_eq_zero ℂ_[p] x (exists_place_above₆ _)).2 (fun h => hb h.symm), smul_zero]
    · intro h; exact absurd (by simp [hs]) h
  rw [hsum, map_sum]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hR0
  intro v hv
  rw [map_smul, smul_eq_mul, norm_mul]
  have hv1 : ‖v‖ ≤ 1 := by
    rw [hs, Set.Finite.mem_toFinset] at hv
    obtain ⟨x, rfl⟩ := hv
    exact hf x
  have hind : IsInd p (LocallyConstant.charFn ℂ_[p] (exists_place_above₆ v)) {x | f x = v} := fun x =>
    ⟨(LocallyConstant.charFn_eq_one ℂ_[p] x (exists_place_above₆ v)).2, (LocallyConstant.charFn_eq_zero ℂ_[p] x (exists_place_above₆ v)).2⟩
  calc ‖v‖ * ‖ν _‖ ≤ 1 * R := mul_le_mul hv1 (hR _ _ hind) (norm_nonneg _) zero_le_one
    _ = R := one_mul R

end
end AbsoluteGrothendieck.SecondMomentDistributions.D
