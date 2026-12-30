import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.Pigeonhole
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.LimitClass


namespace AbsoluteGrothendieck.TowerFormsPoints.KY
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem keyStatement_of_hyperplane_points_atEveryPrime (h : InAtEveryPrime p) (h71 : CuspClassMultiplicityOneAtEveryPrime p) (h3 : HyperplanePointGivesBlockAtEveryPrime p) (hge : GeneratorsOpenStabiliserAtEveryPrime p) (htw : TwistedActionFiniteOrbitEqZeroAtEveryPrime₂ p)
    (descentField1 : CentraliserPropertiesAtEveryPrime p) (hpow : PadicPowersAtEveryPrime p) (hper : PerfectnessStatementAtEveryPrime p) (hsp : AlgebraicFormsSpanAtEveryPrime p) (hl : LimitProperties)
    (hn : ∀ (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
      [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M], HyperplanePointsTendToPlace (Qb p) M ∧ OrbitCountBound (Qb p) M) :
    KeyBranchClassStatementAtEveryPrime p := by
  classical
  intro X A c0 c t N hn2 hat hI hN
  obtain ⟨U, y, M, z, α, H, hU, hUN, hMU, hyM, hy, hz, hab0, hfac, hm1, hH, hα⟩ := h71 X A c0 c t N hat hI hN
  obtain ⟨M', z', s, hk, hfull, hz', -⟩ := h.stepEx X A M z hz 0
  have hV : ∀ v, v ∈ M'.V ↔ v ∈ M.V := fun v => by
    rw [s.hV v, hk]
    simp
  have hle : M'.V ≤ M.V := fun v hv => (hV v).mp hv
  have hVo : IsOpen (M'.V : Set X.F) := M'.ex.1
  obtain ⟨⟨μ0, h0, hsep⟩, ⟨C, hC⟩, -⟩ := h.step X M M' z z' s
  have hF : ∀ μ, 0 < μ → μ ≤ μ0 → ∀ᶠ N in (hyperfilter ℕ : Filter ℕ), (s.scale N).Fine μ C := fun μ a b =>
    (hC μ a fun κ κ' c1 c2 c3 => hsep κ κ' c1 c2 (c3.trans b)).filter_mono Nat.hyperfilter_le_atTop
  choose XX hXX using fun i => (h.cl X M' (s.pt i)).2.2.2.1
  refine ⟨M', M'.d + 1, z'.G, fun i => - (s.pt i).eta (Classical.epsilon fun x0 => x0 ∈ XX i ∧
    (s.scale i).Clu x0 (∑ j, z.G.θ j * z.G.io (α j))), hfull, hle.trans (hMU.trans hUN), ?_⟩
  intro T h2 O v d hv hd hmv hdI
  have hvt : v * (t * X.x c * t⁻¹) * v⁻¹ = v * t * X.x c * (v * t)⁻¹ := by group
  rw [hvt] at hdI
  obtain ⟨ν, hν, hν1, hνV, hνm, hνI⟩ := exists_canonical_generator_at_branch_place_atEveryPrime h.gal descentField1 T hVo hd hmv hdI
  haveI := (h.gal X A T.toPre0AtEveryPrime M'.V hVo).1
  have hw := (hsp X A M' z' hz').1
  choose g hg using fun l => exists_characterDifferential_atEveryPrime h.gal h.om T hVo (hw l)
  have hνy : ν ∈ Cyc (v * y * v⁻¹) := by
    rw [cyc_conj_iff, hy]
    rw [← hvt, cyc_conj_iff] at hνI
    exact ⟨hνI, hMU (hle (M'.V.mul_mem (M'.V.mul_mem (M'.V.inv_mem hv) hνV) hv))⟩
  have hy' : v * y * v⁻¹ ∈ M'.V := (hV _).mpr (hab0 v (hMU (hle hv))).1
  obtain ⟨a, ha⟩ := (hpow X _ ν).1.mp hνy
  have ha0 : GaussFieldAbelConverse.zc p a ≠ 0 := fun h1 => by
    have h4 : a = 0 := by
      have h5 : ((a : ℤ_[p]) : ℚ_[p]) = 0 := (algebraMap ℚ_[p] ℂ_[p]).injective (h1.trans (map_zero _).symm)
      exact Subtype.ext h5
    exact hν1 ((hpow X _ ν).2.1 (h4 ▸ ha))
  have hpw : ∀ w ∈ WeightOneHomomorphismsAtEveryPrime A M'.V, w ν = GaussFieldAbelConverse.zc p a * w (v * y * v⁻¹) := fun w hw => by
    simpa using (hpow X _ ν).2.2 a M'.V w ha hVo hw.1 hw.2.1 1 (by simpa using hy') hνV
  have hold : ∀ j ∈ Set.range s.ι, form (z'.c j) (M'.ab ν) = 0 := by
    rintro _ ⟨j, rfl⟩
    have h4 := hpw _ (hw (s.ι j))
    rw [h4, s.hc, ← s.hπ _ hy', (hab0 v (hMU (hle hv))).2]
    simp [form]
  have hnew : ∃ l, form (z'.c l) (M'.ab ν) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨e, he, h4⟩ := (h.cl X M' z').2.1
    have h5 := h4 (M'.ab ν)
    simp only [PtAtEveryPrime.β, hcon, map_zero, mul_zero, Finset.sum_const_zero, norm_zero] at h5
    have h6 : ‖M'.ab ν‖ ≤ 0 := by
      by_contra h7
      exact absurd h5 (not_le.mpr (mul_pos he (not_le.mp h7)))
    exact hν1 (hper X A M' hn2 hfull ν hνV ⟨c, _, hνI⟩ (norm_le_zero_iff.mp h6))
  have hne : ∃ j ∈ Set.range s.ι, g j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨w, hwN, g1, hg1, hg0, hwν⟩ := exists_form_ne_zero_killing_generator_atEveryPrime h.gal h.om T hVo hN (hle.trans (hMU.trans hUN)) h2 hν
    obtain ⟨hwU, -⟩ := characterDifferential_restrict_atEveryPrime h.gal h.om T hN hwN hg1 hU hUN
    obtain ⟨hwM, -⟩ := characterDifferential_restrict_atEveryPrime h.gal h.om T hN hwN hg1 M.ex.1 (hMU.trans hUN)
    obtain ⟨hwV, hgV⟩ := characterDifferential_restrict_atEveryPrime h.gal h.om T hN hwN hg1 hVo (hle.trans (hMU.trans hUN))
    have h4 : w y = 0 := by
      have h5 := hpw w hwV
      rw [hwν] at h5
      have h6 := (mul_eq_zero.mp h5.symm).resolve_left ha0
      have hyV := (hV y).mpr hyM
      have h7 := hwV.2.1 _ hy' v hv
      rw [inv_mul_cancel_right, hwV.2.1 v hv y hyV, h6] at h7
      simpa using h7
    obtain ⟨b, hb⟩ := (hsp X A M z hz).2 w hwM (Or.inr (hfac w hwU h4))
    have h5 := (characterDifferential_sum_atEveryPrime h.gal h.om T hVo (fun j => hw (s.ι j)) (fun j => hg (s.ι j)) b Finset.univ).2
    have h6 := characterDifferential_unique_atEveryPrime h.gal h.om T hVo hwV hgV (characterDifferential_congr_atEveryPrime _ h5 fun u hu => by
      rw [hb u (hle hu)]
      exact Finset.sum_congr rfl fun j _ => by rw [s.hc, ← s.hπ _ hu])
    exact hg0 (h6.trans (Finset.sum_eq_zero fun j _ => by rw [hcon _ ⟨j, rfl⟩, mul_zero]))
  obtain ⟨io, hio1, hio2, hio3⟩ := exists_hyperplane_points_tendsto_branch_place_atEveryPrime h.gal h.om hl T z' (hn _).1 hw hg _ hν hold hnew hne
  obtain ⟨B, U1, hB0, hB⟩ := hge X A T.toPre0AtEveryPrime M'.V (Finset.univ.image g) hVo fun b hb => by
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hb
    exact characterDifferential_mem_atEveryPrime h.gal h.om T hVo (hw l) (hg l)
  obtain ⟨U2, hU2, -⟩ := (h.cl X M' z').2.2.2.2.2.2.2.1
  have hUo : IsOpen ((U1 ⊓ (U2 ⊓ H) : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := hB.1.inter (hU2.1.inter hH)
  have hB' := gens_of_le_of_isOpen_atEveryPrime _ hB hUo inf_le_left
  have hG' := grp_of_le_of_isOpen_atEveryPrime z' hU2 hUo (inf_le_right.trans inf_le_left)
  obtain ⟨j0, -, hj0⟩ := hne
  obtain ⟨dd, hdd⟩ := exists_ne_automorphisms_agree_on_generators₂_atEveryPrime T z'.G (hn _).2 (fun l => ⟨g l, characterDifferential_mem_atEveryPrime h.gal h.om T hVo (hw l) (hg l)⟩)
    (fun h1 => hj0 (congrArg Subtype.val (congrFun h1 j0))) (Set.range s.ι) B _ hB'
    fun l => hB0 (Finset.mem_image_of_mem _ (Finset.mem_univ l))
  have hc3 := hio2.mono fun i hi => h3 X A T M' (s.pt i) _ B _ (io i) (alg_scale_atEveryPrime z' _ i hz')
    (pointDifferentials_scale_atEveryPrime h.gal h.om T z' hw hg _ i) (fun h1 => hj0 ((mul_eq_zero.mp (congrFun h1 j0)).resolve_left
      ((map_ne_zero _).mpr (scaledLatticeFactor_ne_zero _ i j0)))) hB' (scale_grp_atEveryPrime z' _ i hG') (hio1 i) hi
  obtain ⟨x, hx⟩ := Eventually.choice (β := z'.G.CC) hc3
  obtain ⟨q, hq⟩ := Eventually.choice (β := z'.G.De → X.F) hx
  obtain ⟨κ0, hκ1, hκ2⟩ := exists_limit_of_nearest_classes_atEveryPrime h.cl s h0 _ hF x (hq.mono fun i hi => hi.1)
  have hpar := limit_class_eq_cusp_class₂_atEveryPrime htw descentField1 T s hle h0 _ hF hy (hle.trans hMU) ((hV y).mpr hyM) hv hν1 hνV hνm hνI α hG'
    (fun σ hσ => hα σ hσ.2.2) io hio3 B dd (hio2.mono fun i hi => hdd i (io i) (hio1 i) hi) x κ0 hκ1
    (hq.mono fun i hi => hi.2.2.2)
  refine ⟨io, q, ?_, hio3⟩
  filter_upwards [hq, hκ2, hF μ0 h0 le_rfl] with i a1 a2 a3
  obtain ⟨κ, b1, b2⟩ := a2
  have b3 := eta_eq_of_over_multiplicity_one_class_atEveryPrime h.cl (s.scale i) hk a3 (XX i) (hXX i) _ hm1 (x i) a1.1 κ (eqv_beta_trans₂_atEveryPrime z ⟨_, hpar⟩ b1) b2
  refine ⟨a1.2.1, ?_⟩
  exact (neg_eq_iff_eq_neg.mp (a1.2.2.1.symm.trans b3))

end

end AbsoluteGrothendieck.TowerFormsPoints.KY
