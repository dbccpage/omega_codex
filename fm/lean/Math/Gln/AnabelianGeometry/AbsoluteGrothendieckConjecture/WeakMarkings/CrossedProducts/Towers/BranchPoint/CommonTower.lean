import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Notation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.GaussFields.GaussPointClasses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.TowersToLine.FormPullback
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.BranchPoint.ScaledFormData

section
namespace AbsoluteGrothendieck.WeakMarkings.U.W82.CommonTower
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.WeakMarkings.U.L0 AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers AbsoluteGrothendieck.WeakMarkings.U.TowerFormsPoints Filter Topology AbsoluteGrothendieck.WeakMarkings.U.TowerFormsPoints.KY
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {X : Ctx p} {A : Arith X} {M M' : Mod X}

theorem gt_two (h : In p) (hef : PointFormValueAtZero p) (T : Pre A) (z : Pt M) (hz : (L0.GaussPoint₂.Alg z) A) {io : T.KK →+* z.G.CC}
    {q : z.G.De → X.F} (hq : IsPt T.toPre0 M.V z.G io q) {x : z.G.CC} (hx : z.Cl x) (hE : ∃ j k, z.E x j k ≠ 0)
    (he : ∀ j k, Ept z q j k = - z.E x j k) {g : Fin (M.d + 1) → T.KK} (hg : OmZ T.toPre0 z g) :
    ∑ j, z.G.θ j * io (g j) = 0 ∧ g ≠ 0 ∧ Two T.toPre0 M.V := by
  obtain ⟨a1, a2⟩ := (hef X A T M).2 z g io q hz hg hq
  have h0 := a1.mpr fun k => by
    simp only [he, mul_neg, Finset.sum_neg_distrib, ((h.h.cl X M z).2.2.2.2.2.2.2.2 x hx).2.1 k, neg_zero]
  have h1 : g ≠ 0 := fun e => by
    obtain ⟨j, k, hjk⟩ := hE
    obtain ⟨d, -, hd⟩ := (hef X A T M).1 _ z.G io q hq
    have := hd _ _ ((h.span X A M z hz).1 j) (hg j) k
    rw [e, Pi.zero_apply, map_zero, zero_mul] at this
    exact hjk (neg_eq_zero.mp ((he j k).symm.trans this))
  exact ⟨h0, h1, (a2 h0 h1).1⟩

theorem gt_data (h : In p) (hef : PointFormValueAtZero p) (hd : UltrafilterTowerDatumConstant p) {z : Pt M} {z' : Pt M'} (s : Step z z')
    (hf : M'.IsFull) (hz : (L0.GaussPoint₂.Alg z') A) (𝒰 : Ultrafilter ℕ) (x : ℕ → z'.G.CC)
    (hx : ∀ᶠ N in (𝒰 : Filter ℕ), (s.pt N).Cl (x N) ∧ (s.pt N).eta (x N) ≠ 0 ∧ ∃ T : Pre A, T.Tower ∧ Mx T.toPre0 ⊤ ∧
      ∃ (io : T.KK →+* z'.G.CC) (q : z'.G.De → X.F), IsPt T.toPre0 M'.V z'.G io q ∧
        ∀ j k, Ept (s.pt N) q j k = - (s.pt N).E (x N) j k) :
    ∃ T : Pre A, T.Tower ∧ Mx T.toPre0 ⊤ ∧ ∃ (io : ℕ → (T.KK →+* z'.G.CC)) (q : ℕ → z'.G.De → X.F),
      ∀ᶠ N in (𝒰 : Filter ℕ), IsPt T.toPre0 M'.V z'.G (io N) (q N) ∧
        ∀ j k, Ept (on z' (s.pt N)) (q N) j k = - (on z' (s.pt N)).E (x N) j k := by
  have h1 : ∀ᶠ N in (𝒰 : Filter ℕ), ∃ T : Pre A, (T.Tower ∧ Mx T.toPre0 ⊤) ∧ Two T.toPre0 M'.V ∧
      ∃ (io : T.KK →+* z'.G.CC) (q : z'.G.De → X.F), IsPt T.toPre0 M'.V z'.G io q ∧
        ∀ j k, Ept (s.pt N) q j k = - (s.pt N).E (x N) j k := hx.mono fun N a => by
    obtain ⟨a1, a2, T, a3, a4, io, q, a5, a6⟩ := a
    have ha := algebraic_point_scale z' (Set.range s.ι) N hz
    obtain ⟨g, hg⟩ := Cm.exists_omZ_of_alg h T (s.pt N) ha
    exact ⟨T, ⟨a3, a4⟩, (gt_two h hef T (s.pt N) ha a5 a1 (Cm.cm_E_ne h _ hf a1 a2) a6 hg).2.2, io, q, a5, a6⟩
  have : Nonempty (Pre A) := ⟨h1.exists.choose_spec.choose⟩
  obtain ⟨T, hT⟩ := h1.choice
  obtain ⟨N0, b1, b2⟩ := hd X A M' T 𝒰 (fun N => (T N).Tower ∧ Mx (T N).toPre0 ⊤) hf (hT.mono fun N a => ⟨a.1, a.2.1⟩)
  have h2 : ∀ᶠ N in (𝒰 : Filter ℕ), ∃ r : ((T N0).KK →+* z'.G.CC) × (z'.G.De → X.F),
      IsPt (T N0).toPre0 M'.V z'.G r.1 r.2 ∧
        ∀ j k, Ept (on z' (s.pt N)) r.2 j k = - (on z' (s.pt N)).E (x N) j k := by
    filter_upwards [hT, b2] with N a b
    obtain ⟨-, -, io, q, a5, a6⟩ := a
    obtain ⟨io', q', c1, c2⟩ := b _ z'.G io q a5
    exact ⟨(io', q'), c1, fun j k => (c2 _ ((h.span X A M' _ (algebraic_point_scale z' (Set.range s.ι) N hz)).1 j) k).trans
      (a6 j k)⟩
  have : Nonempty (((T N0).KK →+* z'.G.CC) × (z'.G.De → X.F)) := ⟨h2.exists.choose_spec.choose⟩
  obtain ⟨r, hr⟩ := h2.choice
  exact ⟨T N0, b1.1, b1.2, fun N => (r N).1, fun N => (r N).2, hr⟩

theorem classHasFormOfTowerZero_of_enlargement (h : In p) (hc : VisibleClassFromTower p) (hef : PointFormValueAtZero p) (hd : UltrafilterTowerDatumConstant p) (hr : ThirdPartStatement p)
    (hen : TowerEnlargementToStabilizer p) : ClassHasFormOfTowerZero p := by
  intro X A hn hns
  obtain ⟨N1, hN1, hch⟩ := hc X A hn hns
  refine ⟨N1, hN1, fun M z hle hf hl ha x hx => ?_⟩
  obtain ⟨k0, hv⟩ := h.vis X M z hf hl
  obtain ⟨M', z', s, hk, hf', ha', hst⟩ := h.h.stepEx X A M z ha k0
  obtain ⟨μ0, C, h0, hF⟩ := Cm.cm_fine h.h.step s
  have hU : (hyperfilter ℕ : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have h1 : ∀ᶠ N in (hyperfilter ℕ : Filter ℕ), ∃ y : z'.G.CC,
      ((s.pt N).Cl y ∧ ∃ κ, (s.scale N).Par y κ ∧ z.eta κ = z.eta x) ∧
      (s.pt N).Cl y ∧ (s.pt N).eta y ≠ 0 ∧ ∃ T : Pre A, T.Tower ∧ Mx T.toPre0 ⊤ ∧
      ∃ (io : T.KK →+* z'.G.CC) (q : z'.G.De → X.F), IsPt T.toPre0 M'.V z'.G io q ∧
        ∀ j k, Ept (s.pt N) q j k = - (s.pt N).E y j k := by
    refine Eventually.filter_mono hU ?_
    filter_upwards [hF μ0 h0 le_rfl, (h.h.step X M M' z z' s).2.2 hl, hv M' z' s hf' hk.ge (hst hf)] with N a b c
    obtain ⟨x', a1, a2⟩ := Cm.cm_child h.h.cl (s.scale N) a hx
    obtain ⟨⟨r, y, -, a3⟩, -⟩ := h.h.r1 X M' (s.pt N) hf' b x' a1
    have a4 : (s.pt N).HasBlockPointAt x' fun j => (s.pt N).G.frm ((s.pt N).c j) y :=
      ⟨b x' a1, fun k => ⟨r * (s.pt N).G.frm ((s.pt N).c k) y, fun j => by
        simp only [GaussPoint₂.E, a3, GF.frm, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by simp only [← Finset.mul_sum]; ring⟩⟩
    obtain ⟨x2, b1, b2, T, b3, b4, io, q, b5, b6⟩ := hch M' (s.pt N) ((Cm.cm_le s).trans hle) hf' b
      (algebraic_point_scale z' _ N ha') _ (c.2 _ x' a1 a4)
    obtain ⟨κ, b7, -⟩ := a.2.2.2.1 x2 b1
    have b8 : (s.scale N).Par x2 κ := ⟨κ, b7, 0, by simp [GaussPoint₂.β, form]⟩
    obtain ⟨T', φ, c1, c2, c3⟩ := hen X A T M'.V hns M'.ex.1 b3 b4
    exact ⟨x2, ⟨b1, κ, b8, c.1 _ x2 x' κ x b1 a1 b2 a4 b8 (Cm.cm_par _ a2)⟩, b1, b x2 b1, T', c1, c2, _, q,
      c3 _ _ io q b5, Cm.ept_eq_neg_E (s.pt N) b6⟩
  obtain ⟨y, hy⟩ := h1.choice
  obtain ⟨T, hT, hM, io, q, hq⟩ := gt_data h hef hd s hf' ha' _ y (hy.mono fun N a => a.2)
  have hlim : ∀ j k, Tendsto (fun N => Ept (on z' (s.pt N)) (q N) (s.ι j) (s.ι k)) (hyperfilter ℕ)
      (𝓝 (s.φ (- z.E x j k))) := fun j k => by
    have := (Cm.cm_E_lim s h0 (hyperfilter ℕ : Filter ℕ) id (fun μ a b => (hF μ a b).filter_mono hU) y _
      (hy.mono fun N a => a.1) j k).neg
    rw [map_neg]
    exact this.congr' (hq.mono fun N a => (a.2 _ _).symm)
  obtain ⟨j0, l0, hne⟩ := Cm.cm_E_ne h z hf hx (hl x hx)
  have hne' : ¬ Tendsto (fun N => Ept (on z' (s.pt N)) (q N) (s.ι j0) (s.ι l0)) (hyperfilter ℕ)
      (𝓝 (0 : z'.G.CC)) := fun e =>
    hne (neg_eq_zero.mp ((map_eq_zero s.φ).mp (tendsto_nhds_unique (hlim j0 l0) e)))
  obtain ⟨g, hg⟩ := Cm.exists_omZ_of_alg h T z' ha'
  have hg0 : g (s.ι j0) ≠ 0 := fun e => hne' (tendsto_const_nhds.congr' (hq.mono fun N a => by
    obtain ⟨d, -, hd⟩ := (hef X A T M').1 _ z'.G (io N) (q N) a.1
    have := hd _ _ ((h.span X A M' z' ha').1 (s.ι j0)) (hg _) (s.ι l0)
    rw [e, map_zero, zero_mul] at this
    refine this.symm.trans ?_
    exact congrArg (z'.G.frm · _) (show z'.c (s.ι j0) = (s.pt N).c (s.ι j0) by simp [GaussPoint₂.scale])))
  rcases hr X A T M M' z z' s g _ io q ha ha' hg ⟨j0, hg0⟩ hU (by
    filter_upwards [hq, hy] with N a b
    refine ⟨a.1, fun k => ?_⟩
    simp only [a.2, mul_neg, Finset.sum_neg_distrib, neg_eq_zero]
    exact ((h.h.cl X M' (s.pt N)).2.2.2.2.2.2.2.2 _ b.2.1).2.1 k) with ⟨io0, q0, c1, -, c2⟩ | ⟨c1, -⟩
  · exact ⟨T, hT, hM, io0, q0, c1, fun j k => s.φ.injective (tendsto_nhds_unique (c2 j k) (hlim j k))⟩
  · exact absurd (c1 j0 l0) hne'

end
end AbsoluteGrothendieck.WeakMarkings.U.W82.CommonTower
end
