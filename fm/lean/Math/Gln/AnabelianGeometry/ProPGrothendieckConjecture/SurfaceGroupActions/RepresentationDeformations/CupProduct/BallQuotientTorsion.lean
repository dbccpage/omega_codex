import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CupProduct.CocycleValueNaturality
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.GoodThickening
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.ChartConditions

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.B
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions

theorem cc_lc {Q D : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q]
    (f : Q × Q → D) (hf : IsLocallyConstant f) :
    ∃ N : Subgroup Q, IsOpen (N : Set Q) ∧ N.Normal ∧ ∀ x y, ∀ n ∈ N, ∀ m ∈ N, f (x * n, y * m) = f (x, y) := by
  have h1 : ∀ z : Q × Q, ∃ U : OpenNormalSubgroup Q, ∀ q ∈ U, ∀ q' ∈ U, f (z.1 * q, z.2 * q') = f z := by
    intro z
    have o : IsOpen ((fun w : Q × Q => (z.1 * w.1, z.2 * w.2)) ⁻¹' {w | f w = f z}) :=
      (hf.isOpen_fiber (f z)).preimage ((continuous_const.mul continuous_fst).prodMk (continuous_const.mul continuous_snd))
    obtain ⟨u, v, hu, hv, u1, v1, s⟩ := isOpen_prod_iff.1 o 1 1 (by simp)
    obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (hu.inter hv) ⟨u1, v1⟩
    exact ⟨U, fun q hq q' hq' => s (Set.mk_mem_prod (hU hq).1 (hU hq').2)⟩
  choose U hU using h1
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun z : Q × Q => {w : Q × Q | z.1⁻¹ * w.1 ∈ U z ∧ z.2⁻¹ * w.2 ∈ U z})
    (fun z => ((U z).isOpen.preimage (continuous_const.mul continuous_fst)).inter ((U z).isOpen.preimage (continuous_const.mul continuous_snd)))
    (fun w _ => Set.mem_iUnion.2 ⟨w, show w.1⁻¹ * w.1 ∈ U w ∧ w.2⁻¹ * w.2 ∈ U w by rw [inv_mul_cancel, inv_mul_cancel]; exact ⟨one_mem _, one_mem _⟩⟩)
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := ⋂ z ∈ t, (U z : Set Q))
    (isOpen_biInter_finset fun z _ => (U z).isOpen) (Set.mem_iInter₂.2 fun z _ => one_mem (U z))
  refine ⟨N.toSubgroup, N.isOpen, N.isNormal', fun x y n hn m hm => ?_⟩
  obtain ⟨z, zt, h1, h2⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ (x, y)))
  have hn' : n ∈ U z := Set.mem_iInter₂.1 (hN hn) z zt
  have hm' : m ∈ U z := Set.mem_iInter₂.1 (hN hm) z zt
  have a1 := hU z _ (mul_mem h1 hn') _ (mul_mem h2 hm')
  have a2 := hU z _ h1 _ h2
  simp only [mul_assoc, mul_inv_cancel_left] at a1 a2
  rw [a1, a2]

section
variable {p : ℕ} [Fact p.Prime]

def ccB (ε : ℝ) (hε : 0 < ε) : AddSubgroup ℂ_[p] where
  carrier := {x | ‖x‖ ≤ ε}
  zero_mem' := by simpa using hε.le
  add_mem' ha hb := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
  neg_mem' ha := by simpa using ha

theorem cc_mem {ε : ℝ} {hε : 0 < ε} {x : ℂ_[p]} : x ∈ ccB ε hε ↔ ‖x‖ ≤ ε := Iff.rfl

theorem cc_open (ε : ℝ) (hε : 0 < ε) : IsOpen ((ccB ε hε : AddSubgroup ℂ_[p]) : Set ℂ_[p]) := by
  convert IsUltrametricDist.isOpen_closedBall (0 : ℂ_[p]) hε.ne' using 1
  ext x
  simp [cc_mem]

theorem padicComplex_norm_p_lt_one : ‖(p : ℂ_[p])‖ < 1 := by
  rw [← map_natCast (zC p), ProPGrothendieck.SenTheoryCharts.norm_zC₂, PadicInt.norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

theorem cc_tor (ε : ℝ) (hε : 0 < ε) (y : ℂ_[p] ⧸ ccB ε hε) : ∃ k : ℕ, p ^ k • y = 0 := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
  have t := ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (padicComplex_norm_p_lt_one (p := p))).mul_const ‖x‖).eventually (gt_mem_nhds (by simpa using hε))
  obtain ⟨k, hk⟩ := t.exists
  refine ⟨k, ?_⟩
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, cc_mem, nsmul_eq_mul, norm_mul, Nat.cast_pow, norm_pow]
  exact hk.le
end
end ProPGrothendieck.SurfaceGroupOuterActions.B
