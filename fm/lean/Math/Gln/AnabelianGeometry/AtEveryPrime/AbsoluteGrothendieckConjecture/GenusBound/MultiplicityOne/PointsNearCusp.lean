import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.MultiplicityOne.PointsNearCusp
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusBound.MultiplicityOne.WeightOneCoordinates


namespace AbsoluteGrothendieck.W83.CuspMultiplicityOne
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY Filter
  Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {M M' : ModAtEveryPrime X}

theorem points_near_cusp_key_atEveryPrime (h0' : InAtEveryPrime p) (hn2 : 2 ≤ X.n) (T : PreAtEveryPrime A) {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z') (hk : s.k = 0)
    (hfull : M'.IsFull) (hz' : z'.Alg A) {g : Fin (M'.d + 1) → T.KK} (hg : OmZAtEveryPrime T.toPre0AtEveryPrime z' g)
    (hne : ∃ j ∈ Set.range s.ι, g j ≠ 0) {μ0 C : ℝ} (h0 : 0 < μ0)
    (hF : ∀ μ, 0 < μ → μ ≤ μ0 → ∀ᶠ N in (hyperfilter ℕ : Filter ℕ), (s.scale N).Fine μ C)
    {c : Fin X.n} {t y : X.F} {U : Subgroup X.F} (hy : Cyc y = Cyc (t * X.x c * t⁻¹) ⊓ U) (hMU : M.V ≤ U)
    (hyM : y ∈ M.V) (hy1 : y ≠ 1) (hab : M.ab y = 0) (α : Fin (M.d + 1) → ℂ_[p]) {H : Subgroup (padicInertiaSubgroup p)}
    (hH : IsOpen (H : Set (padicInertiaSubgroup p)))
    (hα : ∀ σ : X.H0, (σ : padicInertiaSubgroup p) ∈ H → ∀ v ∈ M.V, v * X.ρ σ y * v⁻¹ ∈ Cyc y → ∀ j,
      form (z.c j) (M.ab v) = α j - chi p ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) * ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • α j)
    (O : Place (Qb p) T.KK) (hO : ∀ d, T.MapsPlaceTo₃ d O O ↔ d ∈ Cyc (t * X.x c * t⁻¹)) :
    ∃ (io : ℕ → (T.KK →+* z'.G.CC)) (x : ℕ → z'.G.CC), (∃ l, g l ≠ 0 ∧ ∀ j, O.1.valuation (g (s.ι j) / g l) < 1) ∧
      (∀ a, O.1.valuation a < 1 ↔ Tendsto (fun N => ‖io N a‖) (hyperfilter ℕ) (𝓝 0)) ∧
      ∀ᶠ N in (hyperfilter ℕ : Filter ℕ),
        IsPointOnHyperplaneAtEveryPrime T.toPre0AtEveryPrime (s.pt N) (fun l => algebraMap (Qb p) T.KK (scaledLatticeFactor p (Set.range s.ι) N l) * g l) (io N) ∧
        (s.pt N).Cl (x N) ∧
        (s.pt N).HasBlockPointAt (x N) (fun l => io N (algebraMap (Qb p) T.KK (scaledLatticeFactor p (Set.range s.ι) N l) * g l)) ∧
        ∃ κ, Eqv z.β (∑ j, z.G.θ j * z.G.io (α j)) κ ∧ ‖x N - s.φ κ‖ ≤ μ0 := by
  classical
  have h := h0'.w
  have descentField1 := genusZeroGroupCentreless_holds_atEveryPrime p h
  have hpow := padicPowers_holds₃_atEveryPrime p
  have hper := perfectnessStatement_holds₃_atEveryPrime p h
  have hsp := algebraicFormsSpan_holds₉_atEveryPrime p h
  have hge := generatorsOpenStabiliser_holds₄_atEveryPrime p h
  have htw := twistedConjugationAction_holds₆_atEveryPrime p h
  have h3 := hyperplanePointGivesClass_holds₄_atEveryPrime p h
  have hl := limitSetNonemptyStable_holds₂
  have hV : ∀ v, v ∈ M'.V ↔ v ∈ M.V := fun v => by
    rw [s.hV v, hk]
    simp
  have hle : M'.V ≤ M.V := fun v hv => (hV v).mp hv
  have hVo : IsOpen (M'.V : Set X.F) := M'.ex.1
  have hdI : y ∈ Cyc (t * X.x c * t⁻¹) := (hy ▸ self_cyc y : y ∈ Cyc (t * X.x c * t⁻¹) ⊓ U).1
  obtain ⟨ν, hν, hν1, hνV, hνm, hνI⟩ := exists_canonical_generator_at_branch_place_atEveryPrime h.gal descentField1 T hVo hy1 ((hO y).mpr hdI) hdI
  have := (h.gal X A T.toPre0AtEveryPrime M'.V hVo).1
  have hw := (hsp X A M' z' hz').1
  have hνy : ν ∈ Cyc y := hy ▸ ⟨hνI, hMU (hle hνV)⟩
  have hy' : y ∈ M'.V := (hV _).mpr hyM
  obtain ⟨a, ha⟩ := (hpow X _ ν).1.mp hνy
  have ha0 : GaussFieldAbelConverse.zc p a ≠ 0 := fun h1 => by
    have h4 : a = 0 := by
      have h5 : ((a : ℤ_[p]) : ℚ_[p]) = 0 := (algebraMap ℚ_[p] ℂ_[p]).injective (h1.trans (map_zero _).symm)
      exact Subtype.ext h5
    exact hν1 ((hpow X _ ν).2.1 (h4 ▸ ha))
  have hpw : ∀ w ∈ WeightOneHomomorphismsAtEveryPrime A M'.V, w ν = GaussFieldAbelConverse.zc p a * w y := fun w hw => by
    simpa using (hpow X _ ν).2.2 a M'.V w ha hVo hw.1 hw.2.1 1 (by simpa using hy') hνV
  have hold : ∀ j ∈ Set.range s.ι, form (z'.c j) (M'.ab ν) = 0 := by
    rintro _ ⟨j, rfl⟩
    have h4 := hpw _ (hw (s.ι j))
    rw [h4, s.hc, ← s.hπ _ hy', hab]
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
  have hval : ∃ l, g l ≠ 0 ∧ ∀ j, O.1.valuation (g (s.ι j) / g l) < 1 := by
    let g0 : Fin (M'.d + 1) → T.M M'.V := fun l => ⟨g l, characterDifferential_mem_atEveryPrime h.gal h.om T hVo (hw l) (hg l)⟩
    obtain ⟨b, hb⟩ := exists_place_below₃_atEveryPrime h.gal T.toPre0AtEveryPrime hVo O
    obtain ⟨u, hu⟩ := exists_isUnif_thm b
    have hdx := dx_ne_zero_of_uniformiser b hu
    have hv := fun l => (value_at_generator_eq_zero_iff_regular₂_atEveryPrime h.gal h.om T hVo (hw l) (g := g0 l) (hg l) hb hν hu).2.1
    obtain ⟨l, hl0⟩ := hnew
    have a2 : 1 < b.1.valuation (g0 l / dx (Qb p) (T.M M'.V) u) :=
      lt_of_not_ge fun h3 => hl0 ((hv l).mpr ((b.1.valuation_le_one_iff _).mp h3))
    have a4 : g0 l ≠ 0 := fun e => by simp [e] at a2
    refine ⟨l, fun e => a4 (Subtype.ext e), fun j => ?_⟩
    have a3 := ((b.1.valuation_le_one_iff _).mpr ((hv _).mp (hold _ ⟨j, rfl⟩))).trans_lt a2
    rw [map_div₀, map_div₀] at a3
    have a5 := (div_lt_div_iff_of_pos_right ((Valuation.pos_iff _).mpr hdx)).mp a3
    rw [← div_lt_one₀ ((Valuation.pos_iff _).mpr a4), ← map_div₀] at a5
    exact (valuation_lt_one_iff_map_of_inv_mem_iff b.1 O.1 (algebraMap (T.M M'.V) T.KK) _ (by rw [← hb]; rfl)).mp a5
  obtain ⟨io, hio1, hio2, hio3⟩ := exists_hyperplane_points_tendsto_branch_place_atEveryPrime h.gal h.om hl T z' (hyperplanePointsTendToPlace_holds _ _) hw hg _ hν hold hnew hne
  obtain ⟨B, U1, hB0, hB⟩ := hge X A T.toPre0AtEveryPrime M'.V (Finset.univ.image g) hVo fun b hb => by
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hb
    exact characterDifferential_mem_atEveryPrime h.gal h.om T hVo (hw l) (hg l)
  obtain ⟨U2, hU2, -⟩ := (h.cl X M' z').2.2.2.2.2.2.2.1
  have hUo : IsOpen ((U1 ⊓ (U2 ⊓ H) : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := hB.1.inter (hU2.1.inter hH)
  have hB' := gens_of_le_of_isOpen_atEveryPrime _ hB hUo inf_le_left
  have hG' := grp_of_le_of_isOpen_atEveryPrime z' hU2 hUo (inf_le_right.trans inf_le_left)
  obtain ⟨j0, -, hj0⟩ := hne
  obtain ⟨dd, hdd⟩ := exists_ne_automorphisms_agree_on_generators₂_atEveryPrime T z'.G (orbitCountBound_holds₅ _ _) (fun l => ⟨g l, characterDifferential_mem_atEveryPrime h.gal h.om T hVo (hw l) (hg l)⟩)
    (fun h1 => hj0 (congrArg Subtype.val (congrFun h1 j0))) (Set.range s.ι) B _ hB'
    fun l => hB0 (Finset.mem_image_of_mem _ (Finset.mem_univ l))
  have hc3 := hio2.mono fun i hi => h3 X A T M' (s.pt i) _ B _ (io i) (alg_scale_atEveryPrime z' _ i hz')
    (pointDifferentials_scale_atEveryPrime h.gal h.om T z' hw hg _ i) (fun h1 => hj0 ((mul_eq_zero.mp (congrFun h1 j0)).resolve_left
      ((map_ne_zero _).mpr (scaledLatticeFactor_ne_zero _ i j0)))) hB' (scale_grp_atEveryPrime z' _ i hG') (hio1 i) hi
  obtain ⟨x, hx⟩ := Eventually.choice (β := z'.G.CC) hc3
  obtain ⟨q, hq⟩ := Eventually.choice (β := z'.G.De → X.F) hx
  obtain ⟨κ0, hκ1, hκ2⟩ := exists_limit_of_nearest_classes_atEveryPrime h.cl s h0 _ hF x (hq.mono fun i hi => hi.1)
  have hpar := limit_class_eq_cusp_class₂_atEveryPrime htw descentField1 T s hle h0 _ hF hy (hle.trans hMU) hy' M'.V.one_mem hν1 hνV hνm (by rwa [one_mul]) α hG'
    (fun σ hσ => hα σ hσ.2.2) io hio3 B dd (hio2.mono fun i hi => hdd i (io i) (hio1 i) hi) x κ0 hκ1
    (hq.mono fun i hi => hi.2.2.2)
  refine ⟨io, x, hval, hio3, ?_⟩
  filter_upwards [hq, hκ2, hio2] with i a1 a2 a3
  obtain ⟨κ, b1, b2⟩ := a2
  refine ⟨⟨hio1 i, a3⟩, a1.1, (weight_one_coordinates_of_hypotheses_atEveryPrime h0' X A T M' (s.pt i) _ B _ (io i) (x i) (q i) (alg_scale_atEveryPrime z' _ i hz')
    (pointDifferentials_scale_atEveryPrime h.gal h.om T z' hw hg _ i) (fun h1 => hj0 ((mul_eq_zero.mp (congrFun h1 j0)).resolve_left
      ((map_ne_zero _).mpr (scaledLatticeFactor_ne_zero _ i j0)))) a1).1, κ, eqv_beta_trans₂_atEveryPrime z ⟨_, hpar⟩ b1, b2⟩

end

end AbsoluteGrothendieck.W83.CuspMultiplicityOne
