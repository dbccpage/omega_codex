import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.MultiplicityOne.SingleClass
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CoordinateOnTheLine.PlacesOverCusps
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CoordinateOnTheLine.CanonicalGenerators
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusBound.MultiplicityOne.Preliminaries.Part02
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusBound.MultiplicityOne.UniqueClass
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusBound.MultiplicityOne.PointsNearCusp
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusBound.MultiplicityOne.RatiosAgree


namespace AbsoluteGrothendieck.W83.CuspMultiplicityOne
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY Filter
  Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem existsSingleClassLevel_of_hypotheses_atEveryPrime (h : InAtEveryPrime p) (hT : T3_Cut_atEveryPrime p) (hFx : Fix_Cut_atEveryPrime p) : ExistsSingleClassLevelAtEveryPrime p := by
  classical
  intro X A c0 T hat hn hF
  have hW := h.w
  have hsp := algebraicFormsSpan_holds₉_atEveryPrime p hW
  have descentField1 := genusZeroGroupCentreless_holds_atEveryPrime p hW
  have : Nontrivial (Fin X.n) := Fin.nontrivial_iff_two_le.2 hn
  obtain ⟨c, hc⟩ := exists_ne c0
  have hxI : X.x c ∈ Cyc (1 * X.x c * 1⁻¹) := by simpa using self_cyc (X.x c)
  obtain ⟨N0, hN0, h7⟩ := cuspClassesMultiplicityOne_of_hypotheses_atEveryPrime hW X A c0 c 1 hat fun e => cuspElement_pow_notMem_cyc_of_ne_atEveryPrime hW A hc one_pos (by rwa [← e, pow_one])
  obtain ⟨N1, hN1, h31⟩ := (hT X).1 hn
  obtain ⟨U, hU, -, hUN, hKY⟩ := h.e91 X A T hF (N0 ⊓ N1) (hN0.inter hN1)
  obtain ⟨y, M, z, q, f, α, H, hMU, hyM, hy, hz, hcj, hfac, hf0, hfU, hfu, hH, hα, -, hall⟩ :=
    h7 U hU (hUN.trans inf_le_left)
  obtain ⟨M', z', s, hk, hfull, hz', -⟩ := hW.stepEx X A M z hz 0
  have hV : ∀ v, v ∈ M'.V ↔ v ∈ M.V := fun v => by
    rw [s.hV v, hk]
    simp
  have hle : M'.V ≤ M.V := fun v hv => (hV v).mp hv
  have hVo : IsOpen (M'.V : Set X.F) := M'.ex.1
  have h3 := ((hT X).2 N1 hN1 h31).2.1
  have h3V := h3 M'.V (hle.trans (hMU.trans (hUN.trans inf_le_right)))
  obtain ⟨-, -, hmono, h2, -, -⟩ := hFx X A T U hn hF hU (h3 U (hUN.trans inf_le_right))
  obtain ⟨-, -, -, -, hext, hfix⟩ := hFx X A T M'.V hn hF hVo h3V
  have hKYle := hmono M'.V hVo (hle.trans hMU)
  have norms_le_uniformBound : BigAtEveryPrime T.toPre0AtEveryPrime M'.V := fun a ha => hKYle ((hKY a).mp fun d hd => ha d ⟨hd.1, trivial⟩)
  have hcy : ∀ i ∈ Cyc (1 * X.x c * 1⁻¹), i ∈ U → i ∈ M'.V := fun i a b =>
    Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 ((hV y).mpr hyM)) (M'.V.isClosed_of_isOpen hVo)
      (show i ∈ Cyc y from hy ▸ ⟨a, b⟩)
  have hfixV : W83.FixAtEveryPrime T.toPre0AtEveryPrime M'.V ⊆ M'.V := fun m hm => by
    have mU := mem_of_fixes_fixedField_atEveryPrime hW.gal T.toPre0AtEveryPrime hF.1 hU fun a ha => hm a (hKYle ((hKY a).mp ha))
    obtain ⟨v, hv, i, hi, rfl⟩ := (hfix m hm).2 c 1
    exact M'.V.mul_mem hv (hcy i hi ((U.mul_mem_cancel_left (hMU (hle hv))).mp mU))
  have hyI : y ∈ Cyc (1 * X.x c * 1⁻¹) := (hy ▸ self_cyc y : y ∈ Cyc (1 * X.x c * 1⁻¹) ⊓ U).1
  have hy1 : y ≠ 1 := by
    rintro rfl
    obtain ⟨k, k0, k1⟩ := exists_pow_mem_of_isOpen₄_atEveryPrime hU (X.x c)
    exact (descentField1 X c 1 _ hxI (cuspElement_ne_one_atEveryPrime X c)).1 k k0 (CoordinateOnTheLine.eq_one_of_mem_cyc_one₃_atEveryPrime (hy ▸ ⟨pow_mem hxI k, k1⟩))
  have hw := (hsp X A M' z' hz').1
  choose g hg using fun l => exists_characterDifferential_atEveryPrime hW.gal hW.om T hVo (hw l)
  choose O hO using fun t => (hF.2.2.1 c t).exists
  have hne : ∃ j ∈ Set.range s.ι, g j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨ν, hν, -, hνV, -⟩ := exists_canonical_generator_at_branch_place_atEveryPrime hW.gal descentField1 T hVo hy1 ((hO 1 y).mpr hyI) hyI
    obtain ⟨w, hwU, g1, hg1, hg0, hwν⟩ := exists_form_ne_zero_killing_generator_atEveryPrime hW.gal hW.om T hVo hU (hle.trans hMU) h2 hν
    obtain ⟨hwM, -⟩ := characterDifferential_restrict_atEveryPrime hW.gal hW.om T hU hwU hg1 M.ex.1 hMU
    obtain ⟨hwV, hgV⟩ := characterDifferential_restrict_atEveryPrime hW.gal hW.om T hU hwU hg1 hVo (hle.trans hMU)
    have h4 : w y = 0 := by
      obtain ⟨a, ha⟩ := (padicPowers_holds₃_atEveryPrime p X ν y).1.mp ((hν.1 y).mpr ⟨(hV y).mpr hyM, (hO 1 y).mpr hyI⟩)
      simpa [hwν] using (padicPowers_holds₃_atEveryPrime p X ν y).2.2 a M'.V w ha hVo hwV.1 hwV.2.1 1 (by simpa using hνV) ((hV y).mpr hyM)
    obtain ⟨b, hb⟩ := (hsp X A M z hz).2 w hwM (Or.inr (hfac w hwU h4))
    have h5 := (characterDifferential_sum_atEveryPrime hW.gal hW.om T hVo (fun j => hw (s.ι j)) (fun j => hg (s.ι j)) b Finset.univ).2
    have h6 := characterDifferential_unique_atEveryPrime hW.gal hW.om T hVo hwV hgV (characterDifferential_congr_atEveryPrime _ h5 fun u hu => by
      rw [hb u (hle hu)]
      exact Finset.sum_congr rfl fun j _ => by rw [s.hc, ← s.hπ _ hu])
    exact hg0 (h6.trans (Finset.sum_eq_zero fun j _ => by rw [hcon _ ⟨j, rfl⟩, mul_zero]))
  have hyk : ∀ k, Cyc (f k * y * (f k)⁻¹) = Cyc (f k * 1 * X.x c * (f k * 1)⁻¹) ⊓ U := fun k => by
    ext d
    have e1 : f k * 1 * X.x c * (f k * 1)⁻¹ = f k * (1 * X.x c * 1⁻¹) * (f k)⁻¹ := by group
    rw [e1, Subgroup.mem_inf, cyc_conj_iff, cyc_conj_iff, hy, Subgroup.mem_inf,
      U.mul_mem_cancel_right (hfU k), U.mul_mem_cancel_left (U.inv_mem (hfU k))]
  obtain ⟨⟨μ2, h0, hsep⟩, ⟨C, hC⟩, -⟩ := hW.step X M M' z z' s
  obtain ⟨δ, μ1, hδ, hμ1, hsm⟩ := exists_constant_parent_of_norm_lt_atEveryPrime (M' := M') h z
  have hμ0 := lt_min h0 hμ1
  have hFi : ∀ μ, 0 < μ → μ ≤ min μ2 μ1 → ∀ᶠ N in (hyperfilter ℕ : Filter ℕ), (s.scale N).Fine μ C := fun μ a b =>
    (hC μ a fun κ κ' c1 c2 c3 => hsep κ κ' c1 c2 (c3.trans (b.trans (min_le_left _ _)))).filter_mono
      Nat.hyperfilter_le_atTop
  choose io x hval hlim hev using fun i => points_near_cusp_key_atEveryPrime h hn T s hk hfull hz' hg hne hμ0 hFi (hyk i) hMU
    (hcj _ (hfU i)).1 (conj_ne_one_of_ne_one_atEveryPrime hy1) (hcj _ (hfU i)).2 (α i) hH (hα i).2 (O (f i * 1)) (hO _)
  have hdis : ∀ i, ∀ᶠ N in (hyperfilter ℕ : Filter ℕ), (∀ a ∈ T.M M'.V, io i N a = io 0 N a) → i = 0 := fun i => by
    by_contra hcon
    have h4 := (Ultrafilter.eventually_not.mpr hcon).mono fun N hN => (Classical.not_imp.mp hN).1
    have h5 : ∀ a ∈ T.M M'.V, (O (f 0 * 1)).1.valuation a < 1 ↔ (O (f i * 1)).1.valuation a < 1 := fun a ha => by
      rw [hlim, hlim]
      exact tendsto_congr' (h4.mono fun N hN => by simp only [hN a ha])
    obtain ⟨d, hd, hm⟩ := ((hW.gal X A T.toPre0AtEveryPrime M'.V hVo).2.2.2.2.2.2.1 (O (f 0 * 1)) (O (f i * 1))).mp fun a ha => by
      rw [mem_iff_eq_zero_or_not_valuation_inv_lt_one, mem_iff_eq_zero_or_not_valuation_inv_lt_one (O (f i * 1)).1, h5 _ (inv_mem ha)]
    have h6 := (hO _ _).mp ((CoordinateOnTheLine.mv_self_iff_mv_conj_self_atEveryPrime T.toPre0AtEveryPrime hF.1 hm _).mp ((hO _ _).mpr
      (hyk i ▸ self_cyc _ : f i * y * (f i)⁻¹ ∈ Cyc (f i * 1 * X.x c * (f i * 1)⁻¹) ⊓ U).1))
    rw [hf0, mul_one] at h6
    have h7 := (descentField1 X c 1 y hyI hy1).2.2 (d⁻¹ * f i) (by simpa [mul_assoc] using h6)
    have h8 := hcy _ h7 (U.mul_mem (U.inv_mem (hMU (hle hd))) (hfU i))
    refine hcon (Eventually.of_forall fun N _ => (hfu (f i) (hfU i)).unique
      (by rw [mul_inv_cancel]; exact one_mem _) ?_)
    rw [hf0, inv_one, mul_one]
    exact hle ((M'.V.mul_mem_cancel_left (M'.V.inv_mem hd)).mp h8)
  obtain ⟨l, hl, hlv⟩ := hval 0
  have hsmall : ∀ j, ∀ᶠ N in (hyperfilter ℕ : Filter ℕ), ‖io 0 N (g (s.ι j) / g l)‖ * (‖z'.c l‖ * max C 0) < δ :=
    fun j => (((hlim 0 _).mp (hlv j)).mul_const (‖z'.c l‖ * max C 0)).eventually_lt_const (by simpa using hδ)
  obtain ⟨N, b1, b2, b3, b4⟩ := ((hFi _ hμ0 le_rfl).and ((eventually_all.mpr hev).and
    ((eventually_all.mpr hdis).and (eventually_all.mpr hsmall)))).exists
  have hcls : ∀ x', (s.pt N).Cl x' → (∀ j k, ‖(s.pt N).E x' (s.ι j) (s.ι k)‖ < δ) → ∃ i, Eqv (s.pt N).β (x i N) x' :=
    fun x' c1 c2 => by
    obtain ⟨κ, d1, d2, d3⟩ := hsm (s.pt N) (s.scale N) _ C (min_le_right _ _) b1 x' c1 c2
    obtain ⟨i, d4⟩ := hall κ d1 d2
    obtain ⟨-, e1, -, κ', e2, e3⟩ := b2 i
    exact ⟨i, (eqv_and_multiplicity_eq_one_atEveryPrime hW.cl (s.scale N) hk b1 _ (hα i).1 _ _ e1 c1 _ _ e2 d4 e3 d3).1⟩
  have heta : ∀ a b, Eqv (s.pt N).β a b → (s.pt N).eta b = (s.pt N).eta a := fun a b e =>
    (((hW.cl X M' (s.pt N)).2.2.2.2.2.2.1 a).2.2.2.1 b e).2
  have hzN := alg_scale_atEveryPrime z' (Set.range s.ι) N hz'
  have hgN := pointDifferentials_scale_atEveryPrime hW.gal hW.om T z' hw hg (Set.range s.ι) N
  refine ⟨M', s.pt N, _, io 0 N, x 0 N, hfull, fun x' c1 c2 => ?_, hzN, h3V, norms_le_uniformBound, hfixV, hgN, fun h1 => hl
    ((mul_eq_zero.mp (congrFun h1 l)).resolve_left ((map_ne_zero _).mpr (scaledLatticeFactor_ne_zero _ N l))), (b2 0).1, ?_,
    fun x' c1 c2 => ?_⟩
  · obtain ⟨i, hi⟩ := hcls x' c1 fun j k => by simpa [PtAtEveryPrime.E, c2, GaussField₂.frm] using hδ
    exact (b2 i).2.2.1.1 ((heta _ _ hi).symm.trans c2)
  · obtain ⟨-, e1, -, κ', e2, e3⟩ := b2 0
    exact (eqv_and_multiplicity_eq_one_atEveryPrime hW.cl (s.scale N) hk b1 _ (hα 0).1 _ _ e1 e1 _ _ e2 e2 e3 e3).2
  · obtain ⟨i, hi⟩ := hcls x' c1 fun j k =>
      (norm_block_entry_le_of_small_coordinates_atEveryPrime s N b1 T.toPre0AtEveryPrime g (io 0 N) (b2 0).1.1 c1 c2 hl j k).trans_lt (b4 j)
    have c3 : (s.pt N).HasBlockPointAt x'
        fun j => io i N (algebraMap (Qb p) T.KK (scaledLatticeFactor p (Set.range s.ι) N j) * g j) := by
      have c4 := (b2 i).2.2.1
      unfold PtAtEveryPrime.HasBlockPointAt PtAtEveryPrime.E at c4 ⊢
      rw [heta _ _ hi]
      exact c4
    obtain ⟨m, hm, c5⟩ := hext _ (io 0 N) (io i N) norms_le_uniformBound (embeddings_agree_on_ratios_atEveryPrime hW T (s.pt N) hfull hzN hgN (b2 0).1.1
      (b2 i).1.1 (by
        by_contra c6
        push Not at c6
        exact c2.1 (eta_eq_zero_of_coordinates_eq_zero_atEveryPrime h _ c1 c6)) c2 c3)
    obtain rfl := b3 i fun a ha => by rw [c5, ha m ⟨LN.mem_geometricSubgroup_of_eq_top_atEveryPrime _ hF.1 m, hfixV hm⟩]
    exact hi

end

end AbsoluteGrothendieck.W83.CuspMultiplicityOne
