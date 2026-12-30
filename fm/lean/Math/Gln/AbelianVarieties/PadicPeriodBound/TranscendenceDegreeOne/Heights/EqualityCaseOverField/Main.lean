import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.EqualityCaseOverField.RowIsometry

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Up Lo mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc
open JetTheory (NameSampleSpace Ren coord iv nm FZ)
open HadamardCones (co IsClosedConvex)
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} [Fact l.Prime] {Ax : Type} [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax}
namespace Cx
variable {N : c.PartialDegreeName c.V c.σU} {e e' : BoxSides c.b c.V} {N' H m m' h : ℕ → ℕ} {v : Win c.F}
theorem st_co {ι : ExponentialSizeIndexSets c.b} {𝒜} {B : Set ((NodeModuleSystem v).X ((ι.mul c.β).mul e.ix))} (s : ∀ z ∈ B, St (NodeModuleSystem v) (ρq v) e 𝒜 z) (n : B.Nonempty) : ∀ z ∈ co B, St (NodeModuleSystem v) (ρq v) e 𝒜 z := by
  obtain ⟨L⟩ := valAll _ _ _ (NodeModuleSystem v) c.H_top c.V
  have I := De.il (S := NodeModuleSystem v)
  have sm : ∀ (r : ℝ≥0) z, St (NodeModuleSystem v) (ρq v) e 𝒜 z → St (NodeModuleSystem v) (ρq v) e 𝒜 (r • z) := fun r z a =>
    ⟨(L.cn _ e).1.smul r a.1, (I.box _ _ _ _ _ r a.2.1 a.2.1).2, (I.box _ _ _ _ _ r a.2.2 a.2.2).2⟩
  exact HadamardCones.co_le (K := {z | St (NodeModuleSystem v) (ρq v) e 𝒜 z}) ((L.cn _ e).2.inter (((I.closed _).preimage (continuous_id.prodMk continuous_id)).inter
    ((I.closed _).preimage (continuous_id.prodMk continuous_id)))) ⟨let ⟨z, a⟩ := n; HCone.zero_smul z ▸ sm 0 z (s z a), sm, fun z a z' b =>
      ⟨(L.cn _ e).1.box a.1 b.1, (I.box _ _ _ _ _ 0 a.2.1 b.2.1).1, (I.box _ _ _ _ _ 0 a.2.2 b.2.2).1⟩⟩ s
variable {s : c.NodeClassWithJet} {W : Set Ax} {r : s.JetGridPresentation W m m' h}
theorem mv_mono {x} {u : X₁ e} {η η'} (a : r.ShiftMovesValuesAtMost N x u η) (b : η ≤ η') : r.ShiftMovesValuesAtMost N x u η' := let ⟨t, z, p, q, d⟩ := a; ⟨t, z, p, q, d.trans b⟩
theorem mv_up {x} {u : X₁ e} {u' : X₁ e'} {η} (U : Up u u') (G : c.cov.Good e') (a : r.ShiftMovesValuesAtMost N x u' η) : r.ShiftMovesValuesAtMost N x u η :=
  let ⟨t, z, p, q, d'⟩ := a; let ⟨f, _, b', E'⟩ := U; ⟨t, z, p, (c.bk.up r.Ψ u z f.1 G b').2 (E' ▸ q), d'⟩
theorem sig_fix {i} (σ : r.Sig N i e H) {y} (f : Fam e y) : r.ShiftMovesValuesAtMost N (true, i, 1) y 0 ↔ σ.f y = y :=
  ⟨fun a => dist_le_zero.1 ((σ.val y f).2 0 a), fun a => mv_mono (σ.val y f).1 (by rw [a, dist_self, mul_zero])⟩
structure TpW (N' : ℕ → ℕ) (e e' : BoxSides c.b c.V) (p : ∀ v, ThinCarrierChartShear (c := c) N' v → Prop) where
  v : Win c.F
  κ : ThinCarrierChartShear N' v
  t : κ.ThinCarrierOverSide e
  t' : κ.ThinCarrierOverSide e'
  ok : Deg v ∧ p v κ
variable {p : ∀ v, ThinCarrierChartShear (c := c) N' v → Prop}
abbrev tieAuxiliaryFamily (p : ∀ v, ThinCarrierChartShear (c := c) N' v → Prop) (e e' : BoxSides c.b c.V) : Filter (TpW N' e e' p) := c.most.comap TpW.v
theorem ev_W {q : Win c.F → Prop} (a : ∀ᶠ v in c.most, Deg v → q v) : ∀ᶠ ω in tieAuxiliaryFamily p e e', q ω.v := (a.comap _).mono fun ω a => a ω.ok.1
theorem reading_of_lifts (L : ∀ᶠ v in c.most, Deg v → ∀ a a₀ q, IsPowerMultipleOfSide v a a₀ q → Lift v a a₀ q) (b : ∀ᶠ j in c.UU, H j * c.τ j ≤ c.Q j) {a₀} (t : ∀ ω : TpW N' e e' p, ω.κ.ThinCarrierOverSide a₀) :
    HadamardCones.Rdg (tieAuxiliaryFamily p e e') (c.BoundedElements₂ H _) fun ω => (t ω).lf :=
  HadamardCones.Rdg.comp (q := fun ω : TpW N' e e' p => c.red ω.v) ⟨c.isClosed_boundCone _ _, c.isCone_boundCone _ _, .of_forall fun ω => ⟨(c.red_sh ω.v _).1, (c.red_sh ω.v _).2.1⟩,
    fun _ a _ a' => (red_iso (placeFilter_le_most_bound 1 (.of_forall fun _ => le_rfl) (by simpa using b)) a a').comap _⟩ ((ev_W L).mono fun ω L => lift_row_isometry (L _ _ _ (t ω).hi.1))
theorem keeps_base {r} (a : c.KeepsNames (Bas (c := c)) r) : ∀ᶠ j in c.UU, (∀ x, c.LetterResidueMap j x ∘ (r j).1 = c.LetterResidueMap j x) ∧ ∀ s, c.ξ j s ∘ (r j).1 = c.ξ j s := a.mono fun j a =>
  ⟨fun x => funext fun ω => JetTheory.Vars.dependsOn_coord _ _ fun y m => a ω y (by rw [Finset.mem_singleton.1 m]; exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))),
    fun x => funext fun ω => congrArg (fun x : ZMod _ => (x.val : ℤ)) (JetTheory.Vars.dependsOn_coord _ _ fun y m => a ω y (by
      rw [Finset.mem_singleton.1 m]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))))⟩
end Cx
open Cx
theorem tie_over_field_of_components (hL : NodeLiftStatement) (hF : SpanningClassesTieStatement) (h₁ : TieOverFieldFirstPart) (h₂ : TieOverFieldSecondPart) (h₃ : TieOverFieldThirdPart) (h₄ : TieOverFieldFourthPart) (hD : DeepLevelStatement) (hN : NodesStatement) (hH : ScaleDataExist) (hP : AllH fun h => h.Prd) (h₆ : TieOverFieldUpwardStatement) (h₇ : TieOverFieldSymmetryStatement)
    (h₈ : TieOverFieldPositivityStatement) (h₉ : TieOverFieldLiftStatement) (h₀ : TieOverFieldSourceStatement) : SpanningClassesCorollaryStatement := fun k A dg 𝒮 𝒮₁ => by
  filter_upwards [hL k A dg 𝒮 𝒮₁, hF k A dg 𝒮 𝒮₁, h₁ k A dg 𝒮 𝒮₁, h₂ k A dg 𝒮 𝒮₁, h₃ k A dg 𝒮 𝒮₁, h₄ k A dg 𝒮 𝒮₁, hD k A dg 𝒮 𝒮₁, hN k A dg 𝒮 𝒮₁, hP k A dg 𝒮 𝒮₁, h₆ k A dg 𝒮 𝒮₁, h₇ k A dg 𝒮 𝒮₁,
    h₈ k A dg 𝒮 𝒮₁, h₉ k A dg 𝒮 𝒮₁, h₀ k A dg 𝒮 𝒮₁] with _ hL hF h₁ h₂ h₃ h₄ hD hN hP h₆ h₇ h₈ h₉ h₀ K₀ n g Φ K _ l δ Ax _ _ c a₁ a₂ a₃ a₄ a₅ _ _ N e b₁ b₂ b₃ b₄ S s C y m hM hT hy hl hm
  replace hL := (hL K₀ n g Φ K l δ Ax c a₁ a₂ a₃ a₄ a₅).1
  obtain ⟨z, ⟨μ⟩, N', e', n₁, n₂, se, ye, my, hY, G, G', up, cr⟩ := h₁ K₀ n g Φ K l δ Ax c a₁ a₂ a₃ a₄ a₅ N e b₁ b₂ b₃ b₄ C m y hy hM hl hm
  obtain ⟨fY, C', eY⟩ := hY _ rfl
  replace hF := fun I => hF K₀ n g Φ K l δ Ax c a₁ a₂ a₃ a₄ a₅ N e b₁ b₂ b₃ b₄ S N' I (n₁.mono fun _ a => a.1)
  replace h₂ := h₂ K₀ n g Φ K l δ Ax c a₁ a₂ a₃ a₄ a₅ N e b₁ b₂ b₃ b₄ N'
  replace h₃ := h₃ K₀ n g Φ K l δ Ax c a₁ a₂ a₃ a₄ a₅ N e b₁ b₂ b₃ b₄ N' y hy
  replace h₄ := h₄ K₀ n g Φ K l δ Ax c a₁ a₂ a₃ a₄ a₅ N e b₁ b₂ b₃ b₄ N'
  obtain ⟨hc, -⟩ := hH k _ _ A _ c.toRc c.V b₁ (by
    obtain ⟨j, a, b⟩ := (b₂.2.and (c.κ_top.eventually_gt_atTop 1)).exists
    have := (Nat.pow_le_pow_iff_right b).1 ((pow_mul _ 8 8).trans_le ((Nat.pow_le_pow_left a.1 8).trans a.2))
    omega)
  replace hD := hD K₀ n g Φ K l δ Ax c a₁ a₂ a₃ a₄ a₅
  replace hN := hN _ _ _ c.toRc a₁ a₂ a₃ a₄ _ hc _ N e y (b₂.1.mono fun j a s => Finset.disjoint_right.1 a
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ s)))) hy
  have pp := perp_par (hP _ _ _ c.toRc a₁ a₂ a₃ a₄ _ hc) hy (by
    filter_upwards [b₃, z] with j a b u
    have : e.e j u ≤ c.Q₀ j ^ 2 := ((a u).trans_le (by cases u; exacts [le_rfl, Nat.div_le_self _ _])).trans (Nat.le_self_pow two_ne_zero _)
    exact (Nat.mul_le_mul_right _ this).trans ((mul_assoc _ _ _).symm.trans_le b.2.2.2)) fY eY
  obtain ⟨T, D, t₁, t₂⟩ := hT
  let p : ∀ v, ThinCarrierChartShear (c := c) N' v → Prop := fun v κ => κ.T = T v ∧ κ.D = D v ∧ ∀ s : c.NodeClassWithJet, s.Thn v κ.x (qK v * c.Q₀) 0 ∧ s.Thn v κ.x (qK v * m) √(C * (δ + 1))
  have ex : ∀ᶠ v in c.most, Deg v → ∃ ω : TpW N' e e' p, ω.v = v := by
    filter_upwards [t₁, most_in] with v t₁ i d
    obtain ⟨κ, th, tp⟩ := cr v i
    obtain ⟨a, q, x, u⟩ := tp e (by simp)
    obtain ⟨a', q', x', u'⟩ := tp e' (by simp)
    exact ⟨⟨v, { κ with T := T v, D := D v }, ⟨a, q, x, u, t₁ d a e q _ b₃ (.of_forall fun _ => by simp) u.1⟩, ⟨a', q', x', u', t₁ d a' e' q' _ se
      (hm.mono fun _ a => by simpa using (Nat.le_self_pow three_ne_zero _).trans a.1) u'.1⟩, d, rfl, rfl, th⟩, rfl⟩
  haveI : (tieAuxiliaryFamily p e e').NeBot := comap_neBot fun B b => by
    obtain ⟨_, d, x, b⟩ := (b₁.and_eventually (ex.and b)).exists
    obtain ⟨ω, rfl⟩ := x d
    exact ⟨ω, b⟩
  have gn : ∀ᶠ ω in tieAuxiliaryFamily p e e', LiftsAndTestPointProducts ω.t N := by filter_upwards [ev_W h₂, ev_W h₃] with ω a b using b _ _ (a _ _)
  choose σ hσ using fun i x => t₂ (some i) _ _ _ _ _ (S.r i) x e z b₃ ⟨y, hy⟩
  have fx : ∀ I u, u ∈ S.Fix N true I 1 e ↔ Fam e u ∧ ∀ i : Fin S.J × Set.Ici I, (σ i.1 i.2).f u = u := fun I u => and_congr_right fun f =>
    ⟨fun a i => (sig_fix _ f).1 (a _ _ i.2.2), fun a i x b => (sig_fix _ f).2 (a (i, ⟨x, b⟩))⟩
  have mF := (gn.exists.choose_spec.2 _ C' fY eY).1 (c.Q₀ ^ 2 * c.τ ^ 4)
  have R := reading_of_lifts (p := p) (e := e) (e' := e') hL (z.mono fun _ a => a.2.2.2) TpW.t
  obtain ⟨u, mu, fu, nu, qu⟩ := Co.least_hull_point_read_as_mean (ι := μ.I ⊕ Fin S.J × ℕ) (φ := Sum.elim μ.f fun i => (σ i.1 i.2).f) (D := Sum.elim (fun _ => .univ) fun _ => {y | Fam e y})
    (C := fun ω => ω.t.co N) (F := FZ' e N') (p := fun ω w => ∀ B, IsClosedConvex B → (∀ i, ω.t.V i ⊞₂ ω.t.L N i ∈ B) → w ∈ B) R
    (by rintro (i | i); exacts [(μ.iso i).1.nrm_eq, (σ _ _).lip.2.1]) (by rintro (i | i); exacts [(μ.iso i).2.1.mapsTo, (σ _ _).lip.2.2])
    (by
      rintro (i | i) x a b
      · filter_upwards [ev_W (μ.red i), gn] with ω r G w o
        exact (r _ _ ω.t.hi.1 x w (st_co (by rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩); exacts [(G.1 i).1, (G.1 i).2]) ⟨_, .inl ⟨0, rfl⟩⟩ w o)).le
      · filter_upwards [ev_W (hσ i.1 i.2 x a b), gn] with ω r G w o
        obtain ⟨k₁, k₂, k₃, k₄, k₅⟩ := ω.κ.ok
        rw [← ω.ok.2.1, ← ω.ok.2.2.1] at r
        exact Co.Fol.cone (fun I => let ⟨𝒟, f, c₁, c₂, c₃, c₄, c₅⟩ := r _ _ _ _ _ _ _ _ 0 ω.t.hi.1 k₁ k₂ k₃ k₄ k₅ ω.t.hi.2 (ω.ok.2.2.2 _).1 I
          ⟨𝒟, f, c₁, c₂, c₃, fun i => ⟨c₄ _ (G.1 i).1, c₄ _ (G.1 i).2⟩, c₅⟩) o)
    mF my
    (fun u a => have f := (μ.fix u).2 fun i => a (.inl i) trivial; hF 0 u ((fx 0 u).2 ⟨f, fun i => a (.inr (i.1, i.2)) f⟩))
    (by
      filter_upwards [ev_W h₂, ev_W h₄, ev_W hL, ev_W hD, ev_W hN, gn, R.box my mF] with ω a b L d d' G i o
      obtain ⟨k₁, k₂, k₃, k₄, k₅⟩ := ω.κ.ok
      obtain ⟨w, k₁, k₂⟩ := key_at ω.t (L _ _ _ ω.t.hi.1) hy.2.1 b₂.1 (d' _ _ _ rw_inj ω.t.hi.1)
        (d _ _ _ _ _ _ _ _ _ _ _ ω.t.hi.1 ⟨Nat.le_succ _, by simp only; omega⟩ k₁ k₂ k₃ k₄ k₅ ω.t.hi.2 ω.t.ch.1) (a _ _) G (b _ _) fY eY (i.2.trans pp) o
      rw [(widen_iso _ _).nrm_eq]
      exact ⟨w, k₁ _ (.of (HadamardCones.co_closed _) (HadamardCones.cone_convexHull _)) fun i => (HadamardCones.cone_convexHull _).box (HadamardCones.sub_co _ (.inl ⟨i, rfl⟩)) (HadamardCones.sub_co _ (.inr ⟨i, rfl⟩)), k₁, k₂⟩)
  rw [(widen_iso _ _).nrm_eq] at nu
  have f := (μ.fix u).2 fun i => fu (.inl i) trivial
  have ns : Nst N' N S y u := ⟨⟨n₂, hy⟩, fun I => by
    have E : S.Fix N true I 1 e = _ ∩ _ := Set.ext (fx I)
    have a := Co.fix_sh (f := fun i : Fin S.J × Set.Ici I => (σ i.1 i.2).f) fun i => ⟨(σ _ _).lip.1, (σ _ _).lip.2.1⟩
    exact ⟨E ▸ (c.bk.cn _ e G).2.inter a.1, E ▸ (c.bk.cn _ e G).1.inter a.2, (fx I u).2 ⟨f, fun i => fu (.inr (i.1, i.2)) f⟩, hF I⟩, nu⟩
  obtain ⟨sp, kk, rn, wr⟩ := h₇ K₀ n g Φ K l δ Ax c a₁ a₂ a₃ a₄ a₅ N e b₁ b₂ b₃ b₄ N' y u hy h₂ ⟨⟨f, mu⟩, by
    filter_upwards [ex, eventually_comap.1 qu] with v a b d
    obtain ⟨ω, rfl⟩ := a d
    exact ⟨ω.κ, ω.t, (b ω rfl).1⟩⟩
  have lf := h₉ K₀ n g Φ K l δ Ax c a₁ a₂ a₃ a₄ a₅ N e b₁ b₂ b₃ b₄ N' S y u _ ns mu sp
  refine ⟨N', u, n₁, n₂, ⟨⟨⟨f, mu⟩, sp⟩, nu, kk, fun r a b => lf.2 0 r a ((keeps_base b).mono fun _ b => ⟨fun _ => b.1 _, fun _ _ => b.2 _⟩), wr, ⟨fun Y C a b => ?_,
    h₈ K₀ n g Φ K l δ Ax c a₁ a₂ a₃ a₄ a₅ N e b₁ b₂ b₃ b₄ N' S y u ns rn⟩, h₀ K₀ n g Φ K l δ Ax c a₁ a₂ a₃ a₄ a₅ N e b₁ b₂ b₃ b₄ N' u n₁ f sp lf kk wr⟩,
    (ns.cn 0).2.2.1, fun W m' h H r x Z => ?_⟩
  · obtain ⟨ω, G, i, o⟩ := (gn.and ((R.box mu ((gn.exists.choose_spec.2 Y C a b).1 _)).and qu)).exists
    obtain ⟨-, d, -, w⟩ := G.2 Y C a b
    rw [← i.2, d]
    exact HadamardCones.co_nonneg₁ (A := {_}) (by rintro _ rfl _ (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> rw [coneInner_comm]; exacts [(w i).1, (w i).2]) _ o.1 _ rfl
  · obtain ⟨u', U, f', lo⟩ := up u ⟨f, mu⟩
    obtain ⟨τ, hτ⟩ := t₂ none _ _ _ _ _ r x e' Z se ye
    have lo := lo m' h H Z
    obtain ⟨ω, Gω, i, o, w, q⟩ := (gn.and (((reading_of_lifts (p := p) (e := e) (e' := e') hL (Z.mono fun _ a => a.2.2.2) TpW.t').iso _ (τ.lip.2.2 lo) _ lo).and (qu.and ((ev_W (hτ u' lo f')).and
      (ev_W (h₆ K₀ n g Φ K l δ Ax c a₁ a₂ a₃ a₄ a₅ N e b₁ b₂ b₃ b₄ N' e' u u' U)))))).exists
    obtain ⟨φ, iφ, eφ, q⟩ := q _ ω.t Gω ω.t'
    obtain ⟨k₁, k₂, k₃, k₄, k₅⟩ := ω.κ.ok
    rw [← ω.ok.2.1, ← ω.ok.2.2.1] at w
    have := Co.Fol.mean (x := ω.t'.lf u') (fun I => let ⟨𝒟, f, c₁, c₂, c₃, c₄, c₅⟩ := w _ _ _ _ _ _ _ _ _ ω.t'.hi.1 k₁ k₂ k₃ k₄ k₅ ω.t'.hi.2 (ω.ok.2.2.2 _).2 I
      ⟨𝒟, f, c₁, c₂, c₃, fun i => ⟨c₄ _ (q i).2.2.1, c₄ _ (q i).2.2.2⟩, c₅⟩) fun B b d => eφ ▸ o.2 _ (HadamardCones.cc_pre_iso iφ b) fun i => by
        rw [Set.mem_setOf_eq, iφ.box, (q i).1, (q i).2.1]; exact d i
    rw [dist_self, zero_add] at this
    refine mv_up U G' (mv_mono (τ.val u' f').1 ?_)
    rw [Real.sqrt_mul (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (i.ge.trans this) (Real.sqrt_nonneg _)

end TranscendenceDegreeOne.E
