import Gln.AbelianVarieties.MumfordTate.TateForms.Topology.UniversalCover.Sheets

open Topology Filter Metric

noncomputable section
namespace MumfordTateTateForms.V

variable {Z : Type} [TopologicalSpace Z] {x : Z}

theorem isOpen_sheet_of_isOpen {U : Set Z} (hU : IsOpen U) (y : UniversalCover₂ x) : IsOpen (sheet U y) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨U, y, hU, rfl⟩

theorem mem_sheet_self_of_fst_mem {U : Set Z} (y : UniversalCover₂ x) (hy : y.1 ∈ U) : y ∈ sheet U y :=
  ⟨Path.refl y.1, fun _ => hy, (Path.Homotopic.Quotient.trans_refl _).symm⟩

theorem fst_mem_of_mem_sheet₂ {U : Set Z} {y q : UniversalCover₂ x} (hq : q ∈ sheet U y) : q.1 ∈ U := by
  obtain ⟨δ, hδ, -⟩ := hq
  simpa using hδ 1

theorem disjoint_sheet_smul_of_ne_one {U : Set Z} (hU : Good U) (y : UniversalCover₂ x) {g : FundamentalGroup Z x}
    (hg : g ≠ 1) : Disjoint (sheet U y) (sheet U (g • y)) := by
  rw [Set.disjoint_left]
  intro q hq hq'
  apply hg
  have h1 : g⁻¹ • q ∈ sheet U y := (smul_sheet g U y (g⁻¹ • q)).mp (by rwa [smul_inv_smul])
  exact hU.disj y g h1 (by rwa [smul_inv_smul])

theorem disjoint_sheet_smul_smul_of_ne {U : Set Z} (hU : Good U) (y : UniversalCover₂ x) {g g' : FundamentalGroup Z x}
    (hne : g ≠ g') : Disjoint (sheet U (g • y)) (sheet U (g' • y)) := by
  have e : g' • y = (g' * g⁻¹) • (g • y) := by rw [smul_smul, inv_mul_cancel_right]
  rw [e]
  exact disjoint_sheet_smul_of_ne_one hU (g • y) (fun h1 => hne (mul_inv_eq_one.mp h1).symm)

theorem isCoveringMap_universalCover_proj [LocallyPathConnectedSpace Z] [ConnectedSpace Z]
    (h : ∀ p : Z, ∃ U, Good U ∧ p ∈ U) : IsCoveringMap (fun y : UniversalCover₂ x => y.1) := by
  intro p
  obtain ⟨U, hU, hpU⟩ := h p
  haveI : PathConnectedSpace Z := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  let y0 : UniversalCover₂ x := ⟨p, Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x p)⟩
  letI : TopologicalSpace (FundamentalGroup Z x) := ⊥
  haveI : DiscreteTopology (FundamentalGroup Z x) := ⟨rfl⟩
  have hsh : ∀ g : FundamentalGroup Z x, ∃ e : OpenPartialHomeomorph (UniversalCover₂ x) Z,
      e.source = sheet U (g • y0) ∧ e.target = U ∧ ∀ q, e q = q.1 := fun g =>
    hU.homeo (g • y0) hpU
  choose e he1 he2 he3 using hsh
  have hfun : ∀ g, (fun y : UniversalCover₂ x => y.1) = e g := fun g => funext fun q => (he3 g q).symm
  haveI : Nonempty (Z → UniversalCover₂ x) := ⟨fun _ => y0⟩
  have open_iff : ∀ (g : FundamentalGroup Z x) {W : Set Z}, W ⊆ U →
      (IsOpen W ↔ IsOpen ((fun y : UniversalCover₂ x => y.1) ⁻¹' W ∩ sheet U (g • y0))) := by
    intro g W hW
    rw [hfun g, Set.inter_comm, ← he1 g]
    constructor
    · exact fun hWo => (e g).isOpen_inter_preimage hWo
    · intro hWo
      have hEq : (e g) '' ((e g).source ∩ (e g) ⁻¹' W) = W := by
        ext q
        constructor
        · rintro ⟨r, ⟨-, hr⟩, rfl⟩
          exact hr
        · intro hq
          have hqt : q ∈ (e g).target := by rw [he2 g]; exact hW hq
          refine ⟨(e g).symm q, ⟨(e g).map_target hqt, ?_⟩, (e g).right_inv hqt⟩
          show (e g) ((e g).symm q) ∈ W
          rw [(e g).right_inv hqt]
          exact hq
      rw [← hEq]
      exact (e g).isOpen_image_of_subset_source hWo Set.inter_subset_left
  have inj : ∀ g : FundamentalGroup Z x, (sheet U (g • y0)).InjOn (fun y : UniversalCover₂ x => y.1) := by
    intro g
    rw [hfun g, ← he1 g]
    exact (e g).injOn
  have surj : ∀ g : FundamentalGroup Z x, (sheet U (g • y0)).SurjOn (fun y : UniversalCover₂ x => y.1) U := by
    intro g
    rw [hfun g, ← he1 g, ← he2 g]
    exact (e g).toPartialEquiv.surjOn
  have disj : Pairwise (Function.onFun Disjoint fun g : FundamentalGroup Z x => sheet U (g • y0)) :=
    fun g g' hne => disjoint_sheet_smul_smul_of_ne hU y0 hne
  have exh : (fun y : UniversalCover₂ x => y.1) ⁻¹' U ⊆ ⋃ g : FundamentalGroup Z x, sheet U (g • y0) := by
    intro q hq
    obtain ⟨δ, hδ⟩ := (hU.2.1.joinedIn p hpU q.1 hq)
    let q' : UniversalCover₂ x := ⟨q.1, y0.2.trans (Path.Homotopic.Quotient.mk δ)⟩
    have hq' : q' ∈ sheet U y0 := ⟨δ, hδ, rfl⟩
    obtain ⟨g, hg⟩ := universalCover_exists_smul_of_fst_eq (y := q') (y' := q) rfl
    refine Set.mem_iUnion.mpr ⟨g, ?_⟩
    rw [hg]
    exact (smul_sheet g U y0 q').mpr hq'
  let t := IsOpen.trivializationDiscrete (f := fun y : UniversalCover₂ x => y.1)
    (fun g : FundamentalGroup Z x => sheet U (g • y0)) U hU.1 open_iff inj surj disj exh
  exact (IsEvenlyCovered.of_trivialization (t := t) (by simpa [t] using hpU)).to_isEvenlyCovered_preimage

def projectedCoverPath (Γ : C(unitInterval, UniversalCover₂ x)) : Path (Γ 0).1 (Γ 1).1 where
  toFun t := (Γ t).1
  continuous_toFun := universalCover_continuous_fst.comp Γ.continuous
  source' := rfl
  target' := rfl

theorem homotopicQuotient_trans_right_cancel {a b c : Z} (u v : Path.Homotopic.Quotient a b)
    (w : Path.Homotopic.Quotient b c) : u.trans w = v.trans w ↔ u = v := by
  constructor
  · intro hh
    have := congrArg (fun z => z.trans w.symm) hh
    simpa only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl] using this
  · rintro rfl
    rfl

theorem homotopicQuotient_trans_left_cancel₂ {a b c : Z} (w : Path.Homotopic.Quotient a b)
    (u v : Path.Homotopic.Quotient b c) : w.trans u = w.trans v ↔ u = v := by
  constructor
  · intro hh
    have := congrArg (fun z => w.symm.trans z) hh
    simpa only [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans] using this
  · rintro rfl
    rfl

theorem dist_le_of_mem_uIcc_unitInterval {t0 r t : unitInterval} (hr : r ∈ Set.uIcc t0 t) :
    dist r t0 ≤ dist t t0 := by
  rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
  rcases Set.mem_uIcc.mp hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h1' : (t0 : ℝ) ≤ r := h1
    have h2' : (r : ℝ) ≤ t := h2
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · have h1' : (t : ℝ) ≤ r := h1
    have h2' : (r : ℝ) ≤ t0 := h2
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith

theorem lift_snd_eq_trans_subpath (h : ∀ p : Z, ∃ U, Good U ∧ p ∈ U) (Γ : C(unitInterval, UniversalCover₂ x))
    (t : unitInterval) : (Γ t).2 = (Γ 0).2.trans
      (Path.Homotopic.Quotient.mk ((projectedCoverPath Γ).subpath 0 t)) := by
  have loc : ∀ t0 : unitInterval, ∀ᶠ t in 𝓝 t0,
      ((Γ t).2 = (Γ 0).2.trans (Path.Homotopic.Quotient.mk ((projectedCoverPath Γ).subpath 0 t))) =
      ((Γ t0).2 = (Γ 0).2.trans (Path.Homotopic.Quotient.mk ((projectedCoverPath Γ).subpath 0 t0))) := by
    intro t0
    obtain ⟨U, hU, hq0U⟩ := h (Γ t0).1
    have hV : IsOpen (Γ ⁻¹' sheet U (Γ t0)) := (isOpen_sheet_of_isOpen hU.1 _).preimage Γ.continuous
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV t0 (mem_sheet_self_of_fst_mem _ hq0U)
    filter_upwards [Metric.ball_mem_nhds t0 hε] with t ht
    have hsub : ∀ s, (projectedCoverPath Γ).subpath t0 t s ∈ U := by
      intro s
      have hs : (projectedCoverPath Γ).subpath t0 t s ∈ Set.range ((projectedCoverPath Γ).subpath t0 t) :=
        Set.mem_range_self s
      rw [Path.range_subpath] at hs
      obtain ⟨r, hr, hrs⟩ := hs
      rw [← hrs]
      have hrb : r ∈ Metric.ball t0 ε :=
        lt_of_le_of_lt (dist_le_of_mem_uIcc_unitInterval hr) (Metric.mem_ball.mp ht)
      exact fst_mem_of_mem_sheet₂ (hball hrb)
    obtain ⟨η, hηU, hη⟩ := hball ht
    have hhom : η.Homotopic ((projectedCoverPath Γ).subpath t0 t) := hU.2.2 _ _ _ _ hηU hsub
    have hη' : (Γ t).2 = (Γ t0).2.trans
        (Path.Homotopic.Quotient.mk ((projectedCoverPath Γ).subpath t0 t)) := by
      rw [hη]
      exact congrArg _ (Path.Homotopic.Quotient.eq.mpr hhom)
    rw [hη']
    erw [← Path.Homotopic.mk_subpath_trans_mk_subpath (projectedCoverPath Γ) 0 t0 t]
    erw [← Path.Homotopic.Quotient.trans_assoc]
    exact propext (homotopicQuotient_trans_right_cancel _ _ _)
  have hlc : IsLocallyConstant (fun t : unitInterval => (Γ t).2 = (Γ 0).2.trans
      (Path.Homotopic.Quotient.mk ((projectedCoverPath Γ).subpath 0 t))) :=
    (IsLocallyConstant.iff_eventually_eq _).mpr loc
  have h0 : (Γ 0).2 = (Γ 0).2.trans
      (Path.Homotopic.Quotient.mk ((projectedCoverPath Γ).subpath 0 0)) := by
    rw [Path.subpath_self]
    exact (Path.Homotopic.Quotient.trans_refl _).symm
  exact Eq.mp (hlc.apply_eq_of_preconnectedSpace 0 t) h0

theorem lift_endpoint_snd_eq_trans_projection (h : ∀ p : Z, ∃ U, Good U ∧ p ∈ U) (Γ : C(unitInterval, UniversalCover₂ x))
    {a b : UniversalCover₂ x} (h0 : Γ 0 = a) (h1 : Γ 1 = b) (δ : Path a.1 b.1) (hδ : ∀ t, δ t = (Γ t).1) :
    b.2 = a.2.trans (Path.Homotopic.Quotient.mk δ) := by
  subst h0 h1
  have e := lift_snd_eq_trans_subpath h Γ 1
  rw [Path.subpath_zero_one] at e
  have hδ' : δ = (projectedCoverPath Γ).cast (projectedCoverPath Γ).source (projectedCoverPath Γ).target :=
    Path.ext (funext hδ)
  rw [hδ']
  exact e

end MumfordTateTateForms.V
