import Gln.GaussianModel.AllRanks.Twisted.Lang.CrossRatioDivisor
import Gln.GaussianModel.AllRanks.Twisted.CommonBasisHypotheses

namespace Grand.Twisted
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Mirror Filter Topology MeasureTheory
noncomputable section
set_option linter.unusedSectionVars false

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} [Waves G] [Points G G] {P : Type} [MulAction G P] [Points G P] {C : Curve Ω G P} [C.IsAdditive]
  {v : C.Var} {T T' : Frame Ω G G} {S : Set (PhaseProfile G)} {χ χ' : PhaseProfile G} {δ ε : ℝ} {K : PhaseProfile G → Ω.Sub Unit} {j : PhaseProfile G → Ω.Map Unit Unit} {b : PhaseProfile G → ℝ}

theorem PhaseProfile.eventually_le (χ : PhaseProfile G) : ∀ᶠ t in atTop, ∀ u z, χ u z ≤ t := by
  obtain ⟨B, h⟩ := χ.bounded
  obtain ⟨t, k⟩ := B.continuous.bddAbove_range_of_hasCompactSupport B.hasCompactSupport
  exact (eventually_ge_atTop t).mono fun _ l u z => (h u z).trans ((k ⟨u, rfl⟩).trans l)

def PhaseProfile.peak (χ : PhaseProfile G) : ℝ := ((eventually_gt_atTop 0).and χ.eventually_le).exists.choose

theorem PhaseProfile.peak_spec (χ : PhaseProfile G) : 0 < χ.peak ∧ ∀ u z, χ u z ≤ χ.peak := ((eventually_gt_atTop 0).and χ.eventually_le).exists.choose_spec

theorem tendsto_mass_frequency_cocompact (χ : PhaseProfile G) : Tendsto (fun ξ => (χ.profileAtFrequency ξ).mass) (cocompact G) (𝓝 χ.mass) := by
  simpa only [Divisor.mass_eq_integral, PhaseProfile.frequency_apply] using Waves.tendsto χ

theorem tendsto_rk_frequency_cocompact (T : Frame Ω G G) (χ : PhaseProfile G) : Tendsto (fun ξ => rk (T.K (χ.profileAtFrequency ξ))) (cocompact G) (𝓝 (T.unit * max (T.width - χ.mass) 0)) := by
  simpa only [T.rk_K] using (((tendsto_mass_frequency_cocompact χ).const_sub _).max tendsto_const_nhds).const_mul _

namespace IsLang
variable (h : IsLang v T b S δ K)
include h

theorem rk_le (m : χ ∈ S) : rk (K χ) ≤ T.unit * max (T.width - χ.mass) 0 + δ := have := noncompact_of_points G G
  ge_of_tendsto ((tendsto_rk_frequency_cocompact T χ).add_const δ) <| h.like.mono fun ξ ⟨a, _, d⟩ => by
    have := (abs_rk_sub_le ..).trans (d χ m)
    rw [Auto.rk_smul, (v.val _).rk_eq (h.field χ m), abs_le] at this; linarith

theorem rk_inf_le (m : χ ∈ S) (m' : χ' ∈ S) (d : ∀ ξ, Disjoint (χ.profileAtFrequency ξ) (χ'.profileAtFrequency ξ)) (w : χ.mass + χ'.mass = T.width) : rk (K χ ⊓ K χ') ≤ 2 * δ := by
  have := noncompact_of_points G G
  refine le_trans (ge_of_tendsto ((((((tendsto_mass_frequency_cocompact χ).add (tendsto_mass_frequency_cocompact χ')).const_sub T.width).max (tendsto_const_nhds (x := 0))).const_mul T.unit).add_const (δ + δ))
    (h.like.mono fun ξ ⟨a, _, e⟩ => ?_)) (by simp [w, two_mul])
  grw [← (v.val (ξ • v.base)).rk_eq (Class.inf _ (h.field χ m) (h.field χ' m')), (v.val _).inf_le (h.field χ m) (h.field χ' m'),
    rk_le_rk_add_excess _ (a • T.K (χ.profileAtFrequency ξ) ⊓ a • T.K (χ'.profileAtFrequency ξ)), excess_le_dist₂, dist_comm, dist_inf_inf, e χ m, e χ' m', ← Auto.smul_inf, Auto.rk_smul, ← T.K_add (d ξ), T.rk_K,
    Divisor.mass_add]

omit h in
open Classical in
theorem enlarge (h : IsLang v T b {χ ∈ S | χ.mass < T.width} δ K) (f : S.Finite) (p : 0 < δ) (l : 2 * δ ≤ ε) (z : ∀ χ, 0 ≤ b χ)
    (e : ∀ ξ, ∃ a : Auto Ω, v.const a.1.graph ∧ ∀ χ ∈ S, dist (a • T'.K (χ.profileAtFrequency ξ)) (T.K (χ.profileAtFrequency ξ)) ≤ δ) :
    IsLang v T' b S ε fun χ => if χ.mass < T.width then K χ else ⊥ where
  field χ m := by split; exacts [h.field χ ⟨m, ‹_›⟩, Class.bot _]
  like := by
    filter_upwards [h.like, f.eventually_all.2 fun χ _ => (tendsto_rk_frequency_cocompact T χ).eventually_le_const (lt_add_of_pos_right _ p)] with ξ ⟨a, c, d⟩ r
    obtain ⟨b, k, e⟩ := e ξ
    refine ⟨a * b, Auto.mul_mem c k, fun χ m => (Auto.dist_mul_smul ..).trans ((add_le_add (e χ m) ?_).trans (two_mul δ ▸ l))⟩
    split_ifs with n
    exacts [d χ ⟨m, n⟩, by simpa [dist_comm, dist_of_le, not_lt.1 n] using r χ m]
  flat m := by
    split
    exacts [(h.flat ⟨m, ‹_›⟩).imp fun _ h => ⟨h.1, by linarith⟩, ⟨⊥, Class.bot _, by rw [dist_self]; linarith⟩]
  degree {χ t} i m := by
    have k := v.const_iff.1 (v.const.bot (ι := Unit))
    split
    exacts [(h.degree i ⟨m, ‹_›⟩).imp fun _ h => ⟨h.1, by linarith, by linarith⟩, ⟨⊥, k.1, by linarith [mul_nonneg (z χ) (sq_nonneg t)], by rw [dist_self]; linarith⟩]

end IsLang

namespace Graded
variable (g : Graded v)

variable (T S j) in
structure AreJets : Prop where
  finite : S.Finite
  whole : T.K 0 = ⊤
  pos : 0 < g.T.width
  fibre (E) : g.fibre (T.K E)
  low : ∀ χ ∈ S, ∀ u z, χ u z ≤ g.T.width / 4
  poly : ∀ χ ∈ S, ∀ t > 0, (∀ u z, χ u z ≤ t) → g.IsPoly (2 * t) (j χ)
  range : ∀ χ ∈ S, ∃ Y, g.fibre Y ∧ (∀ x, j χ x ∈ Y) ∧ rk Y = T.unit * χ.mass
  flat {ψ : Profile G} : .flat ψ ∈ S → ∃ X, g.fibre X ∧ X ≤ (j (.flat ψ)).ker ∧ rk X = rk (T.K ψ)
  like : ∀ δ > 0, ∀ᶠ α in thin G, ∀ᶠ ξ in cocompact G, ∃ (Φ : Ω.Map Unit Unit) (Z : _), v.const Φ.graph ∧ On (g.T.sites ∪ g.sites) Φ.graph ∧ Φ.range ≤ g.polys α.mass ∧
    g.fibre Z ∧ 1 - δ ≤ rk Z ∧ g.polys α.mass ⊓ Z ⊓ Φ.ker ≤ ⊥ ∧
      ∀ χ ∈ S, g.polys α.mass ⊓ Z ⊓ (j χ).preimage (g.T.K (α.about (ξ • v.base))) ≤ Φ.preimage (T.K ((χ.profileAtFrequency ξ).lower δ))

variable {g} in
theorem AreJets.isLang (h : g.AreJets T S j) (p : 0 < ε) : ∀ᶠ α in thin G, ∀ c : Cancel g.T.sites ⊥ (g.polys α.mass), c.In v.const.toClass → Disjoint c.new g.sites →
    IsLang v T (fun χ => 2 * χ.peak * (T.unit * χ.mass)) S ε fun χ => kernel c (j χ) := by
  choose B lB using PhaseProfile.bounded (G := G)
  obtain ⟨δ, ⟨lδ, mB⟩, pδ⟩ := (((eventually_le_nhds (show 0 < ε / 12 by positivity)).and (h.finite.eventually_all.2 fun χ _ =>
    (((B χ).tendsto_mass_lower.const_sub (B χ).mass).const_mul T.unit).eventually_le_const (u := ε / 8) (by simpa))).filter_mono nhdsWithin_le_nhds |>.and
    (self_mem_nhdsWithin (s := .Ioi 0))).exists
  filter_upwards [h.like δ pδ, tendsto_mass_thin.eventually_le_const (half_pos h.pos)] with α like le c mc dis
  have w := h.pos
  have lw : α.mass ≤ g.T.width := by linarith
  obtain ⟨cU, oU⟩ := g.polys_mem lw
  have pj χ m := h.poly χ m _ (by positivity) (h.low χ m)
  have off {ι : Type} [Finite ι] {X : Ω.Sub ι} (o : On (g.T.sites ∪ g.sites) X) := On.mono o (c.disjoint.union_left dis.symm).subset_compl_right
  have oj χ m := off (Class.HasMap.preimage (pj χ m).on (On.inl (g.T.on_K (α.about v.pt))))
  have fj χ m : v.field _ := Class.HasMap.preimage (v.const_le (pj χ m).const) (v.field_K g.mem α)
  have fK χ m := (mc.mono (P' := v.field.toClass) v.const_le).down (Class.bot _) (fj χ m)
  have same {X : Ω.Sub Unit} (o : g.fibre X) : c.down X = X := c.down_off (On.mono o.2 (g.disjoint.union_left dis).subset_compl_left)
  have z := c.pos
  rw [rk_bot, sub_zero] at z
  have like : ∀ᶠ ξ in cocompact G, ∃ a : Auto Ω, v.const a.1.graph ∧ ∀ χ ∈ S, dist (a • T.K (χ.profileAtFrequency ξ)) (v.val (ξ • v.base) (kernel c (j χ))) ≤ ε := by
    have rank χ (m : χ ∈ S) : T.unit * max (T.width - χ.mass) 0 ≤ rk (kernel c (j χ)) := by
      obtain ⟨Y, y, l, r⟩ := h.range χ m
      have a := (excess_mono₃ (a := g.polys α.mass) (fun x _ => Lin.Map.mem_preimage.2 (l x)) le_rfl).trans ((j χ).excess_preimage_le₄ Y (g.cell α))
      have b := rk_add_of_isCompl (g.isCompl lw)
      have d := (mul_le_mul_of_nonneg_left (le_max_left ..) T.unit_pos.le).trans ((T.rk_K 0).ge.trans (rk_le_one _))
      rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, (On.indep y.2 (g.T.on_K _) g.disjoint.symm).rk_inf, inf_comm, cell] at a
      rw [mul_max_of_nonneg _ _ T.unit_pos.le, mul_zero, max_le_iff, and_iff_left (rk_nonneg _), kernel, c.rk_down (oj χ m), mul_sub, ← r]
      simp [le_div_iff₀ z, -tsub_le_iff_right, cell] at b d ⊢; rw [eq_sub_of_add_eq' b] at a; nlinarith
    filter_upwards [like, h.finite.eventually_all.2 fun χ m => (tendsto_rk_frequency_cocompact T χ).eventually_le_const (lt_add_of_le_of_pos (rank χ m) (show 0 < ε / 4 by positivity))]
      with ξ ⟨Φ, Z, cΦ, oΦ, rΦ, fZ, rZ, inj, le⟩ rank
    obtain ⟨Φ', e⟩ := exists_gives c (off oΦ) fun x _ => rΦ (by simp)
    obtain ⟨a, ca, ba, d⟩ := v.rich.exists_bijective_near (e.graph_eq ▸ mc.down (Class.bot _) cΦ)
    have mem {x} (m : x ∈ Z) a : coord c a x ∈ g.polys α.mass ⊓ Z := ⟨(coord_mem c a x).1, (mem_down_unit c).1 ((same fZ).ge m) a⟩
    have k := rk_sup_add_inf Z Φ'.ker
    rw [show Z ⊓ Φ'.ker = ⊥ from bot_unique fun x m => (coord_inj c).1 fun a => Eq.trans (inj ⟨mem m.1 a, Lin.Map.mem_preimage.2 (by
      simp [← e _ _, show Φ' x = 0 from Lin.Map.mem_preimage.1 m.2])⟩) (map_zero _).symm, rk_bot] at k
    rw [← relPreimage_bot, ← Lin.Map.preimage] at d
    refine ⟨(Auto.ofMap a ba)⁻¹, Auto.inv_mem ca, fun χ m => ?_⟩
    have V : v.val (ξ • v.base) (kernel c (j χ)) ⊓ Z ≤ Φ'.preimage (T.K ((χ.profileAtFrequency ξ).lower δ)) := by
      grw [kernel, ← c.down_inf_source, c.fixes_down mc (Class.bot _) cU (v.fixes _) (Class.inf _ (fj χ m) (Class.pow _ (v.const_le cU)))
        (Class.inf _ (oj χ m) (Class.pow _ (c.off_new oU))) (by simp) inf_le_right, (v.val _).inf_le (fj χ m) (Class.pow _ (v.const_le cU)),
        inf_le_left (b := v.val _ _), (v.val _).preimage_le (v.const_le (pj χ m).const) (v.val_const _ (pj χ m).const) (v.field_K g.mem α), v.val_K _ g.mem]
      exact fun x n => Lin.Map.mem_preimage.2 ((same (h.fibre _)).le ((mem_down_unit c).2 fun a =>
        e a x ▸ Lin.Map.mem_preimage.1 (le χ m ⟨mem n.2 a, (mem_down_unit c).1 n.1 a⟩)))
    have M : (χ.profileAtFrequency ξ - (χ.profileAtFrequency ξ).lower δ).mass ≤ (B χ).mass - ((B χ).lower δ).mass := by
      rw [le_sub_iff_add_le, ← Divisor.mass_add]
      exact Divisor.mass_mono fun u => by have := lB χ u (wave ξ u); have := χ.nonneg u (wave ξ u); simp only [Divisor.add_apply, Divisor.sub_apply, Divisor.lower_apply, PhaseProfile.frequency_apply]; grind only [max_def]
    have X := (excess_inf_inf (v.val (ξ • v.base) (kernel c (j χ))) ⊤ (v.val (ξ • v.base) (kernel c (j χ))) Z).trans_eq (by rw [excess_self₃, excess_of_ge₂ le_top])
    rw [inf_top_eq] at X
    grw [Auto.dist_inv_smul, dist_eq_two_mul_excess, Auto.rk_smul, show rk (v.val _ (kernel c (j χ))) = rk (kernel c (j χ)) from (v.val _).rk_eq (fK χ m), rank χ m,
      excess_triangle₄ _ (T.K ((χ.profileAtFrequency ξ).lower δ)), T.excess_kernel_le, mul_le_mul_of_nonneg_left M T.unit_pos.le, mB χ m, ← Lin.Map.image_le_iff.2 V, Auto.smul_unit,
      Lin.Map.image, Lin.Map.image, exc_relImage_le₂, X, excess_le_dist₂, Auto.val_ofMap, d]
    simp; linarith [rk_le_one (Z ⊔ Φ'.ker)]
  refine ⟨fK, like, fun {ψ} m => ?_, fun {χ t} i m => ?_⟩
  · have := noncompact_of_points G G
    obtain ⟨X, x, l, r⟩ := h.flat m
    obtain ⟨ξ, a, -, d⟩ := like.exists
    replace d := (abs_rk_sub_le ..).trans (d _ m)
    rw [Auto.rk_smul, kernel, (v.val _).rk_eq (fK _ m), abs_le, show (PhaseProfile.flat ψ).profileAtFrequency ξ = ψ from rfl] at d
    exact ⟨X, x.1, by rw [kernel, dist_of_le ((same x).ge.trans (c.down_mono (l.trans (Lin.Map.preimage_mono _ bot_le))))]; linarith⟩
  obtain ⟨Y, y, l, r⟩ := h.range _ m
  have q := h.poly _ m (min (t * χ.peak) _) (lt_min (mul_pos i.1 χ.peak_spec.1) (by positivity)) fun u z =>
    le_min (by simpa [i.1, i.1.le] using χ.peak_spec.2 u z) (h.low _ m u z)
  have lt : α.mass + 2 * min (t * χ.peak) (g.T.width / 4) ≤ g.T.width := by grw [min_le_right]; linarith
  obtain ⟨b, e⟩ := ht_preimage_le q lt q.const cU y fun x m => ⟨q.mem_polys m lt, l x⟩
  have := ((hasDiv_zero (ι := Unit) (κ := Unit) v.rational_base).2 ⟨_, Class.comap (f := .fst) _ b, (v.ht_comap_le b _).trans e, (dist_self _).le⟩).down c mc
    (by exact Class.comap _ (Class.inf _ (oj _ m) (c.off_new oU)))
  obtain ⟨X, b, e, d⟩ := (hasDiv_zero v.rational_base).1 this
  rw [zero_div, dist_le_zero, c.down_comap (by simp), show c.down (_ ⊓ g.polys α.mass) = kernel c (j (t • χ)) by simpa only [pow_unit, kernel] using c.down_inf_source (κ := Unit) _] at d
  refine ⟨X.comap .inl, Class.comap _ b, ?_, le_of_eq_of_le (dist_eq_zero.2 (by ext; simp [d])) p.le⟩
  have u := g.rk_polys α.mass_nonneg lw (Class.top _)
  simp only [inf_top_eq, rk_top, Nat.card_unique, Nat.cast_one, mul_one] at u
  grw [v.ht_comap_le b, e, ← u, mul_assoc, mul_div_cancel_left₀ _ z.ne', min_le_left, r, ← p.le]
  exacts [le_of_eq (by simp [PhaseProfile.mass, integral_const_mul, i.1.le]; ring), rk_nonneg _]

end Graded
end
end Grand.Twisted
