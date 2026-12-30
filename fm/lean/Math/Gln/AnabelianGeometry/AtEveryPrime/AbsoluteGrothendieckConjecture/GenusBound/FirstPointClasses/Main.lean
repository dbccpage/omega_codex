import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.FirstPointClasses.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusBound.FirstPointClasses.CosetClasses
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusBound.FirstPointClasses.BasePointForm
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusBound.FirstPointClasses.DistinctCosetClasses
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusBound.FirstPointClasses.CosetMembership


namespace AbsoluteGrothendieck.W83.FirstPointClasses
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY Filter
  Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {M M' : ModAtEveryPrime X}

theorem fs_main_atEveryPrime (h : InAtEveryPrime p) (hT : T3_Cut_atEveryPrime p) (hFx : Fix_Cut_atEveryPrime p) (hD : Dis_Cut_atEveryPrime p) (hne : fs_NE (p := p)) :
    First_Cut_atEveryPrime p := by
  classical
  intro X A T M M' z z' s g io x B U g' W hn hF hLo hDat hWe
  obtain ⟨hf, hlev, hz, h3, norms_le_uniformBound, hfix, hg, hgne, hZr, hm1, hall⟩ := hLo
  have hE : T.E = ⊤ := hF.1
  have hVo : IsOpen (M.V : Set X.F) := M.ex.1
  have hVo' : IsOpen (M'.V : Set X.F) := M'.ex.1
  have hle := fs_le_atEveryPrime s
  have h3' : T3AtEveryPrime X M'.V := ((hT X).2 M.V hVo h3).2.1 M'.V hle
  obtain ⟨hVF, -, hmono, -, -, hfxV⟩ := hFx X A T M.V hn hF hVo h3
  obtain ⟨hV'F, -, -, -, hext', hfx'⟩ := hFx X A T M'.V hn hF hVo' h3'
  have hbig' : BigAtEveryPrime T.toPre0AtEveryPrime M'.V := fun a ha => hmono M'.V hVo' hle (norms_le_uniformBound a ha)
  have hV'W : M'.V ≤ W := fun v hv => by
    rw [← SetLike.mem_coe, hWe]
    exact hV'F hv
  have hWV : ∀ m ∈ W, m ∈ M.V := fun m hm => by
    rw [← SetLike.mem_coe, hWe] at hm
    exact hfix fun a ha => hm a (hmono M'.V hVo' hle ha)
  have hfixg : ∀ v ∈ M.V, ∀ j, LN.lnAAtEveryPrime T.toPre0AtEveryPrime hE v (g j) = g j := fun v hv j => by
    rw [← LN.action_eq_lineAction_atEveryPrime T.toPre0AtEveryPrime hE]
    exact (hfxV v (hVF hv)).1 _ ⟨_, (algebraicFormsSpan_holds₉_atEveryPrime p h.w X A M z hz).1 j, hg j⟩
  obtain ⟨hw', hg0⟩ := fs_z0_atEveryPrime h.w T (Set.range s.ι) (hDat 0).2.1 (hDat 0).2.2.1
  have hgsc : ∀ N l, g' N l = algebraMap (Qb p) T.KK (scaledLatticeFactor p (Set.range s.ι) N l) * g' 0 l := fun N l =>
    form_scaled_point_eq_mul_atEveryPrime h.w T (Set.range s.ι) N (hDat N).2.1 hg0 (hDat N).2.2.1 hw' l
  have hold : ∀ j, g' 0 (s.ι j) = g j := fun j => restricted_form_eq_atEveryPrime h.w T s hz hg hg0 j
  have hg0M : ∀ l, g' 0 l ∈ T.M M'.V := fun l => characterDifferential_mem_atEveryPrime h.w.gal h.w.om T hVo' (hw' l) (hg0 l)
  obtain ⟨⟨μ0, hμ0, hsep⟩, ⟨C, hC⟩, -⟩ := h.w.step X M M' z z' s
  have hFi : ∀ μ, 0 < μ → μ ≤ μ0 → ∀ᶠ N in (hyperfilter ℕ : Filter ℕ), (s.scale N).Fine μ C := fun μ a b =>
    (hC μ a fun κ κ' c1 c2 c3 => hsep κ κ' c1 c2 (c3.trans b)).filter_mono Nat.hyperfilter_le_atTop
  have : Finite (X.F ⧸ M'.V) := Subgroup.quotient_finite_of_isOpen M'.V hVo'
  have : M'.V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : Finite (W ⧸ M'.V.subgroupOf W) := inferInstance
  have : Finite (M.V ⧸ M'.V.subgroupOf M.V) := inferInstance
  let _ : Fintype (M.V ⧸ M'.V.subgroupOf M.V) := Fintype.ofFinite _
  let v : (M.V ⧸ M'.V.subgroupOf M.V) → X.F := fun q => ((q.out : M.V) : X.F)
  have hvV : ∀ q, v q ∈ M.V := fun q => q.out.2
  have hinj : ∀ q q', (v q)⁻¹ * v q' ∈ M'.V → q = q' := fun q q' e => by
    rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q']
    exact QuotientGroup.eq.mpr (by rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv]; exact e)
  have hcos : ∀ w ∈ M.V, ∃ q, (v q)⁻¹ * w ∈ M'.V := fun w hw => by
    refine ⟨QuotientGroup.mk ⟨w, hw⟩, ?_⟩
    have := QuotientGroup.eq.mp
      (QuotientGroup.out_eq' (QuotientGroup.mk (⟨w, hw⟩ : M.V) : M.V ⧸ M'.V.subgroupOf M.V))
    rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv] at this
    exact this
  choose io' x' q' hlim hev using fun q =>
    fs_pt_atEveryPrime h hne T hE s hg0M hold hgne hZr hgsc hDat hlev hμ0 hFi hall (hfixg _ (hvV q))
  have hdis := fun N io1 io2 x1 x2 q1 q2 => hD X A T M M' s.k (s.pt N) (g' N) B U io1 io2 x1 x2 q1 q2 hn hF h3 norms_le_uniformBound
    hfix s.hV (hDat N)
  have hdq : ∀ q q', ∀ᶠ N in (hyperfilter ℕ : Filter ℕ), q ≠ q' → ¬ Eqv (s.pt N).β (x' q N) (x' q' N) :=
    fun q q' => if hqq : q = q' then Eventually.of_forall fun _ h1 => absurd hqq h1 else
      (classes_near_distinct_cosets_ne_atEveryPrime h T hE s hdis (hlim q) (hlim q') (((hev q).and (hev q')).mono fun N hN =>
        ⟨hN.1.1, hN.2.1, hN.1.2.1, hN.2.2.1⟩) fun e => hqq (hinj q q' e)).mono fun _ h1 _ => h1
  let q0 : M.V ⧸ M'.V.subgroupOf M.V := QuotientGroup.mk 1
  have hwq := fun q => inv_mul_mem_of_class_at_point_atEveryPrime h T hE s hDat hbig' hext' W hWe hWV hV'W (hlim q0) (hlim q)
    (((hev q0).and (hev q)).mono fun N hN => ⟨hN.1.1, hN.2.1, hN.2.2.1⟩)
  filter_upwards [Filter.eventually_all.mpr hev, Filter.eventually_all.mpr fun q => Filter.eventually_all.mpr (hdq q),
    Filter.eventually_all.mpr hwq, hFi μ0 hμ0 le_rfl] with N hN1 hN2 hN3 hN4
  have hat : ∀ q, (s.pt N).HasBlockPointAt (x' q N) (fun l => io' q N (g' N l)) := fun q =>
    (CuspMultiplicityOne.weight_one_coordinates_of_hypotheses_atEveryPrime h X A T M' (s.pt N) (g' N) B U (io' q N) (x' q N) (q' q N) (hDat N).2.1 (hDat N).2.2.1
      (hDat N).2.2.2.1 (hN1 q).2.1).1
  have hallc := fun XX hX => fs_all_atEveryPrime h (s.scale N) hN4 hm1 v hvV hcos (fun q => x' q N)
    (fun q l => io' q N (g' N l)) (fun q => (hN1 q).2.1.1) hat (fun q => (hN1 q).2.2)
    (fun q q' e => by_contra fun hqq => hN2 q q' hqq e) XX hX
  refine ⟨io' q0 N, x' q0 N, q' q0 N, (hN1 q0).1, (hN1 q0).2.1, fun XX hX => ?_, ?_⟩
  · exact fs_bound_atEveryPrime h (s.scale N) v (fun q => x' q N) q0 (fun l => io' q0 N (g' N l)) W hallc (hN1 q0).2.2
      (fun q ha => hN3 q ha) hinj XX hX
  · exact fs_eta_atEveryPrime h (s.scale N) (fun q => x' q N) q0 (fun l => io' q0 N (g' N l)) hallc (hN1 q0).2.2
      fun q ha => eta_eq_of_class_at_point_atEveryPrime h T (hDat N) hbig' hext' (fun m hm => (hfx' m hm).1) (hN1 q0).2.1 (hN1 q).2.1
        (hN1 q0).1 (hN1 q).1 ha

end

end AbsoluteGrothendieck.W83.FirstPointClasses
