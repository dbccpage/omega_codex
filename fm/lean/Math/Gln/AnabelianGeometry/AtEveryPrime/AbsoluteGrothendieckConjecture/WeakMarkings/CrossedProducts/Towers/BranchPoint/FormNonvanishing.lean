import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.BranchPoint.FormNonvanishing
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.BranchPoint.ZeroCoordinates
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.BranchPoint.CommonTower


section

namespace AbsoluteGrothendieck.WeakMarkings.U.W82.CommonTower
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.WeakMarkings.U.L0 AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers AbsoluteGrothendieck.WeakMarkings.U.TowerFormsPoints Filter Topology AbsoluteGrothendieck.WeakMarkings.U.TowerFormsPoints.KY

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {M M' : ModAtEveryPrime X}

theorem exists_form_step_ne_zero_atEveryPrime (h : InAtEveryPrime p) (hef : PointFormValueAtZeroAtEveryPrime p) (T : PreAtEveryPrime A) {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z') (hk : s.k = 0)
    (hz : (L0.GaussPoint₂AtEveryPrime.AlgAtEveryPrime z') A) {g : Fin (M'.d + 1) → T.KK} (hg : OmZAtEveryPrime T.toPre0AtEveryPrime z' g) {B : Finset T.KK}
    {U : Subgroup (padicInertiaSubgroup p)} {μ C : ℝ} {κ : z.G.CC} (hm : z.m κ = 1) (a : M'.B) (ha : a ≠ 0)
    (io : ℕ → (T.KK →+* z'.G.CC)) (x : ℕ → z'.G.CC) (q : ℕ → z'.G.De → X.F)
    (hx : ∀ᶠ N in (hyperfilter ℕ : Filter ℕ), (s.scale N).Fine μ C ∧ (s.scale N).Clu (x N) κ ∧
      (s.pt N).eta (x N) ≠ 0 ∧ IsZeroWithClassAtEveryPrime T.toPre0AtEveryPrime (onAtEveryPrime z' (s.pt N))
        (fun j => (p : T.KK) ^ Cm.cm_ex (Set.range s.ι) N j * g j) B U (io N) (x N) (q N))
    (hv : ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∃ v ∈ Submodule.span z'.G.CC
      {v : Fin M'.R → z'.G.CC | ∃ x', (s.scale N).Clu x' κ ∧ ∃ w' ∈ (s.pt N).K x', v = W72.ev0 w'},
      ∀ i, ‖∑ r, v r * z'.G.zp (M'.ab (M'.b r) i) - z'.G.zp (a i)‖ ≤ ε) : ∃ j, g (s.ι j) ≠ 0 := by
  by_contra h0
  push Not at h0
  let Y : (Fin M'.h → z'.G.CC) →ₗ[z'.G.CC] z'.G.CC :=
    { toFun := fun y => ∑ l, z'.G.θ l * z'.G.frm (z'.c l) y
      map_add' := fun y y' => by simp only [GF.frm, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c y => by
        simp only [GF.frm, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by ring }
  let Z : (Fin M'.R → z'.G.CC) →ₗ[z'.G.CC] (Fin M'.h → z'.G.CC) :=
    { toFun := fun v i => ∑ r, v r * z'.G.zp (M'.ab (M'.b r) i)
      map_add' := fun y y' => by ext i; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c y => by
        ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
  let YZ := Y.comp Z
  have hcl : IsClosed (LinearMap.ker Y : Set (Fin M'.h → z'.G.CC)) :=
    isClosed_singleton.preimage (f := Y) (by
      change Continuous fun y : Fin M'.h → z'.G.CC => ∑ l, z'.G.θ l * ∑ i, z'.G.io (z'.c l i) * y i
      fun_prop)
  have h1 : (fun i => z'.G.zp (a i)) ∈ closure (LinearMap.ker Y : Set (Fin M'.h → z'.G.CC)) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨N, ⟨a1, a2, a3, a4, a5, a6, a7, a8, -⟩, v, b1, b2⟩ :=
      (hx.and ((hv _ (half_pos hε)).filter_mono Nat.hyperfilter_le_atTop)).exists
    refine ⟨Z v, ?_, ?_⟩
    · obtain ⟨i, k, hik⟩ : ∃ i k, z'.G.hy (fun δ => M'.ab (q N δ)) i k ≠ 0 := by
        by_contra h2
        push Not at h2
        exact a3 (a7.trans (neg_eq_zero.mpr (funext fun i => funext fun k => h2 i k)))
      obtain ⟨w, c1, c2⟩ : ∃ w : Fin M'.R → PowerSeries z'.G.CC, w ∈ (onAtEveryPrime z' (s.pt N)).K (x N) ∧
          ∀ i, ∑ r, W72.ev0 w r * z'.G.zp (M'.ab (M'.b r) i) = z'.G.hy (fun δ => M'.ab (q N δ)) i k := a8 k
      have c3 : Z (W72.ev0 w) = fun i => z'.G.hy (fun δ => M'.ab (q N δ)) i k := funext c2
      refine Cm.cm_kill_atEveryPrime h (s.scale N) hk a1 hm a5 a2 YZ c1 (fun e => hik ?_) ?_ b1
      · have e : w = 0 := e
        rw [← c2 i, e]
        exact Finset.sum_eq_zero fun r _ => by simp [W72.ev0]
      · obtain ⟨d, -, hd⟩ := (hef X A T M').1 _ z'.G (io N) (q N) a6
        refine (congrArg Y c3).trans ?_
        change ∑ l, z'.G.θ l * z'.G.frm (z'.c l) _ = 0
        have c4 : (p : z'.G.CC) ^ N * ∑ l, z'.G.θ l * io N (g l) = 0 := by
          rw [← a4, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          by_cases hl : l ∈ Set.range s.ι
          · obtain ⟨j, rfl⟩ := hl
            simp [h0 j]
          · simp only [Cm.cm_ex, if_neg hl, map_mul, map_pow, map_natCast]
            ring
        have c5 := (mul_eq_zero.mp c4).resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))
        simp only [fun l => hd _ _ ((h.span X A M' z' hz).1 l) (hg l) k, ← mul_assoc, ← Finset.sum_mul, c5, zero_mul]
    · rw [dist_comm, dist_eq_norm]
      exact ((pi_norm_le_iff_of_nonneg (half_pos hε).le).mpr b2).trans_lt (half_lt_self hε)
  rw [hcl.closure_eq] at h1
  refine ha (Cm.cm_beta_inj_atEveryPrime h.h.cl z' (Eq.trans ?_ h1))
  change _ = ∑ l, z'.G.θ l * z'.G.frm (z'.c l) _
  simp only [GaussPoint₂AtEveryPrime.β, form, GF.frm, map_sum, map_mul, GF.zp, RingHom.comp_apply, mul_comm]

theorem gt_g2_atEveryPrime (h : InAtEveryPrime p) (h23 : ClassHasFormOfTowerZeroAtEveryPrime p) (hef : PointFormValueAtZeroAtEveryPrime p) (hd : UltrafilterTowerDatumConstantAtEveryPrime p) (hr : ThirdPartStatementAtEveryPrime p)
    (h3 : PointClassEigensectionValuesAtEveryPrime p) (hls : LimitClassHasPlaceCocycleAtEveryPrime p) (hcv : DepthZeroStepCuspValuesAtEveryPrime p) (hlev : LevelStatementAtEveryPrime p) (hei : VanishingCuspClassAtEveryPrime p) : PlaceOverCuspClassAtEveryPrime p := by
  classical
  intro X A hn hns
  obtain ⟨N1, hN1, hch⟩ := h23 X A hn hns
  refine ⟨N1, hN1, fun c t y U M z hle hB => ?_⟩
  obtain ⟨M', z', s, hk, hf, ha, hv⟩ := hcv X A M z hn hB.2.1
  have hU : (hyperfilter ℕ : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have hL := (hlev X A c t y U M M' z z' s hn hB hk hf).filter_mono hU
  have hV := Cm.step_V_eq_of_depth_zero_atEveryPrime s hk
  refine ⟨⟨M', s.pt hL.exists.choose, hV, hf, hL.exists.choose_spec, algebraic_point_scale_atEveryPrime z' _ _ ha⟩, ?_⟩
  obtain ⟨μ0, C, h0, hF0⟩ := Cm.cm_fine_atEveryPrime h.h.step s
  have hF := fun μ a b => (hF0 μ a b).filter_mono hU
  obtain ⟨α0, H0, -, hm0⟩ := hB.2.2.2.2.1
  have h1 : ∀ᶠ N in (hyperfilter ℕ : Filter ℕ), ∃ y : z'.G.CC, (s.scale N).Clu y (linAtEveryPrime z α0) ∧
      (s.pt N).Cl y ∧ (s.pt N).eta y ≠ 0 ∧ ∃ T : PreAtEveryPrime A, T.Tower ∧ MxAtEveryPrime T.toPre0AtEveryPrime ⊤ ∧
      ∃ (io : T.KK →+* z'.G.CC) (q : z'.G.De → X.F), IsPtAtEveryPrime T.toPre0AtEveryPrime M'.V z'.G io q ∧
        ∀ j k, EptAtEveryPrime (s.pt N) q j k = - (s.pt N).E y j k := by
    filter_upwards [hL, hF μ0 h0 le_rfl] with N a b
    obtain ⟨x', a1, a2⟩ := Cm.cm_child_atEveryPrime h.h.cl (s.scale N) b (κ := linAtEveryPrime z α0) (by unfold GaussPoint₂AtEveryPrime.Cl; omega)
    exact ⟨x', a2, a1, a x' a1, hch M' (s.pt N) ((Cm.cm_le_atEveryPrime s).trans (hB.1.2.1.trans hle)) hf a
      (algebraic_point_scale_atEveryPrime z' _ N ha) x' a1⟩
  obtain ⟨y1, hy1⟩ := h1.choice
  obtain ⟨T, hT, hM, io, q, hq⟩ := gt_data_atEveryPrime h hef hd s hf ha _ y1 (hy1.mono fun N a => a.2)
  obtain ⟨g, hg⟩ := Cm.exists_omZ_of_alg_atEveryPrime h T z' ha
  have hda := fun N => Cm.cm_dat_atEveryPrime h T ha hg (s.pt N) _ (Cm.cm_scale_c_atEveryPrime z' (Set.range s.ι) N)
  have h2 := (hq.and hy1).mono fun N a => sum_theta_mul_eq_zero_and_ne_zero_atEveryPrime h hef T (onAtEveryPrime z' (s.pt N)) (hda N).1 a.1.1 a.2.2.1
    (Cm.cm_E_ne_atEveryPrime h _ hf a.2.2.1 a.2.2.2.1) a.1.2 (hda N).2.1
  obtain ⟨B, U1, hD⟩ := Cm.cm_dat_ex_atEveryPrime h T ha hg fun e => h2.exists.choose_spec.2.1 (funext fun j => by simp [e])
  have h4 := (hq.and h2).mono fun N a =>
    Cm.exists_isZeroWithClass_scaled_atEveryPrime h h3 T hD (s.pt N) _ (Cm.cm_scale_c_atEveryPrime z' (Set.range s.ι) N) (io N) a.1.1.1 a.2.1
  obtain ⟨x, hx⟩ := Eventually.choice (β := z'.G.CC) h4
  obtain ⟨q1, hz⟩ := Eventually.choice (β := z'.G.De → X.F) hx
  have h5 : ∀ᶠ N in (hyperfilter ℕ : Filter ℕ), (onAtEveryPrime z' (s.pt N)).eta (x N) = (onAtEveryPrime z' (s.pt N)).eta (y1 N) := by
    filter_upwards [hz, hq, h2, hy1] with N a b c d
    refine Cm.cm_eta_of_E_atEveryPrime h _ hf a.2.1 d.2.1 fun j k => neg_injective ?_
    rw [← b.2, ← Cm.ept_eq_neg_E_atEveryPrime _ a.2.2.2.1]
    exact Cm.ept_eq_of_zero_atEveryPrime h hef T _ (hda N).1 (hda N).2.1 c.2.1 a.2.2.1 b.1 c.1 j k
  obtain ⟨κ, k1, k2, k3⟩ := Cm.exists_limit_class_eventually_clu_atEveryPrime h.h.cl s h0 (hyperfilter ℕ) id hF x (hz.mono fun N a => a.2.1)
  have h6 : ∀ᶠ N in (hyperfilter ℕ : Filter ℕ), (s.pt N).Cl (y1 N) ∧ ∃ κ, (s.scale N).Par (y1 N) κ ∧ z.eta κ = 0 :=
    hy1.mono fun N a => ⟨a.2.1, _, Cm.cm_par_atEveryPrime _ a.1, Cm.cm_eta_lin_atEveryPrime h z α0⟩
  have h7 : ∀ᶠ N in (hyperfilter ℕ : Filter ℕ), (s.pt N).Cl (x N) ∧ ∃ κ', (s.scale N).Par (x N) κ' ∧
      z.eta κ' = z.eta κ := (hz.and k3).mono fun N a => ⟨a.1.2.1, κ, Cm.cm_par_atEveryPrime _ a.2, rfl⟩
  have k4 : z.eta κ = 0 := funext fun i => funext fun j => s.φ.injective (tendsto_nhds_unique
    (Cm.cm_eta_lim_atEveryPrime s h0 _ id hF x _ h7 i j)
    ((Cm.cm_eta_lim_atEveryPrime s h0 _ id hF y1 _ h6 i j).congr' (h5.mono fun N a => by simp only [id, a])))
  obtain ⟨f, hfU, α, H, b1, b2, b, hb⟩ := hB.2.2.2.2.2 κ k1 k4
  have hY := Cm.cuspY_conj_of_base_atEveryPrime hB hfU
  have hy0 : M'.ab (f * y * f⁻¹) ≠ 0 := fun e =>
    (Cm.cm_y_ne_atEveryPrime h hY).1 (h.perf X A M' hn hf _ (hV ▸ hY.2.2.2.1) (Cm.cm_y_ne_atEveryPrime h hY).2 e)
  have hold := exists_form_step_ne_zero_atEveryPrime h hef T s hk ha hg b2 _ hy0 io x q1 (by
    filter_upwards [hF μ0 h0 le_rfl, k3, hL, hz] with N a1 a2 a3 a4
    exact ⟨a1, Cm.clu_of_eqv_of_depth_zero_atEveryPrime _ hk a2 (eqv_beta_symm₂_atEveryPrime z ⟨b, hb⟩), a3 _ a4.2.1, a4⟩) (hv c _ _ U α H hY b1)
  have hw := (h.span X A M' z' ha).1
  have hfm : ∀ j, ∀ v ∈ M'.V, fmAtEveryPrime z' (s.ι j) v = fmAtEveryPrime z j v := fun j v hv => by
    simp only [fmAtEveryPrime]; rw [s.hc, ← s.hπ v hv]
  rcases hr X A T M M' z z' s g _ io q1 hB.2.1 ha hg hold hU (hz.mono fun N a => ⟨a.2.2.1,
    (((hef X A T M').2 _ _ _ _ (hda N).1 (hda N).2.1 a.2.2.1).1.mp a.1)⟩) with ⟨io0, q0, -, ⟨j, k, c1⟩, c2⟩ | ⟨-, O, c1, l, c2⟩
  · have c3 := (Cm.cm_E_lim_atEveryPrime s h0 _ id hF x _ h7 j k).neg
    rw [k4] at c3
    have c4 := tendsto_nhds_unique (c2 j k) (c3.congr' (hz.mono fun N a => (Cm.ept_eq_neg_E_atEveryPrime _ a.2.2.2.1 _ _).symm))
    exact absurd (by simpa [GF.frm] using c4) c1
  refine ⟨T, O, f, hfU, α, H, b, hT, hM, b1, b2, ?_, ?_, fmAtEveryPrime z' l, hV ▸ hw l, g l, hV ▸ hg l, fun j γ hγ => ?_⟩
  · obtain ⟨H1, d1, d2⟩ := (hls X A T M' z' s.pt _ (Finset.univ.map s.ι) _ g B U1 io x q1 (s.φ κ) O
      (Function.extend s.ι (fun j => α j + form (z.c j) b) 0) hD (Cm.cm_scale_c_atEveryPrime z' _ · ·)
      (fun j => ⟨fun e N => if_pos (by simpa using e), fun e => by
        simp only [Cm.cm_ex, if_neg (show j ∉ Set.range s.ι by simpa using e)]; exact hU⟩) c1 k2 hz).1 (by
      rw [Finset.sum_map, hb, linAtEveryPrime, GaussPoint₂AtEveryPrime.β, ← Finset.sum_add_distrib, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [s.ι.injective.extend_apply, ← mul_add, ← map_add, map_mul, s.φ_θ, s.mapCompEmbedding])
    refine ⟨H1, d1, fun u hu => ?_⟩
    obtain ⟨e, e1, e2, e3, e4⟩ := d2 u hu
    refine ⟨e, hV ▸ e1, e2, e3, fun j => ?_⟩
    have := e4 (s.ι j) (Finset.mem_map_of_mem _ (Finset.mem_univ j))
    rw [s.ι.injective.extend_apply] at this
    exact (hfm j _ e1).symm.trans this
  · obtain ⟨j, hj⟩ := hold
    exact ⟨j, _, hV ▸ isDifferential_congr_atEveryPrime _ (hg (s.ι j)) (hfm j), hj⟩
  · have e1 : γ = g (s.ι j) := isDifferential_unique_atEveryPrime h.h.gal h.h.om T M'.ex.1 (weight_one_congr_atEveryPrime (hw _) (hfm j))
      (by rw [hV]; exact hγ) (isDifferential_congr_atEveryPrime _ (hg (s.ι j)) (hfm j))
    rw [e1]
    exact c2 j

end

end AbsoluteGrothendieck.WeakMarkings.U.W82.CommonTower

end
