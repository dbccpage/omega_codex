import Gln.AnabelianGeometry.TeichmullerForms.Hecke.DiscCharts
import Gln.AnabelianGeometry.TeichmullerForms.Hecke.WeaklySpecial

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Hecke
open SiegelZilberPink Filter Topology Matrix Metric
open scoped Matrix.Norms.Elementwise ComplexConjugate

variable {X : Type} [TopologicalSpace X] {g : ℕ}

namespace Extremal
variable {𝒟 : Set DiscChart} {D : DiscChart} {R : ℝ} {s : ℂ}

def sizes (𝒟 : Set DiscChart) (R : ℝ) (s : ℂ) : Set ℝ :=
  {a | ∃ D ∈ 𝒟, s ∈ D.domain ∧ ∃ w ∈ D.pairs R, ∃ i, ∃ u ∈ ball (0 : ℂ) 2,
    derivSnd (abelianIntegral w.1 w.2 (D.z i)) (s, u) = 0 ∧ defectAt w.1 w.2 (D.z i) (s, u) ≠ 0 ∧
      ‖defectAt w.1 w.2 (D.z i) (s, u)‖ ^ 4 / rho s = a}

theorem exists_larger_size {a : ℝ} (h : a ∈ sizes 𝒟 R s) : ∃ t, ∃ b ∈ sizes 𝒟 R t, a < b := by
  obtain ⟨D, hD, hs, w, hw, i, u, hu, hcrit, h0, rfl⟩ := h
  have hz := D.analyticAt_z hs hu i
  obtain ⟨y, ⟨hy, hlt⟩, ht, hv⟩ := ((frequently_critical_and_lt (H := defectAt w.1 w.2 (D.z i))
    (analyticAt_abelianIntegral _ _ hz) (analyticAt_abelianIntegral (star w.2) (star w.1) hz) (D.subset hs) hcrit
    (hw.1.isolated hs hu (hw.1.ne_zero_of_defectAt hs hu h0) i) (fun _ => rfl) h0).and_eventually
      ((D.isOpen.eventually_mem hs).prod_nhds (isOpen_ball.eventually_mem hu))).exists
  refine ⟨y.1, _, ⟨D, hD, ht, w, hw, i, y.2, hv, hy, fun h => hlt.not_ge ?_, rfl⟩, hlt⟩
  rw [show defectAt w.1 w.2 (D.z i) y = 0 from h, norm_zero, zero_pow four_ne_zero, zero_div]
  exact div_nonneg (by positivity) (rho_pos (D.subset hs)).le

theorem eventually_size_le (h𝒟 : ∀ D' ∈ 𝒟, D'.Compatible D) (hs : s ∈ D.domain) {M : ℝ}
    (hM : ∀ w ∈ D.pairs R, ∀ i, ∀ u ∈ closedBall (0 : ℂ) 1, derivSnd (abelianIntegral w.1 w.2 (D.z i)) (s, u) = 0 →
      ‖defectAt w.1 w.2 (D.z i) (s, u)‖ ^ 4 / rho s < M) :
    ∀ᶠ x : ℝ × ℂ in 𝓝 (M, s), ∀ a ∈ sizes 𝒟 R x.2, a ≤ x.1 := by
  have key (i) : ∀ᶠ x : ℝ × ℂ in 𝓝 (M, s), ∀ w ∈ D.pairs R ×ˢ closedBall (0 : ℂ) 1,
      derivSnd (abelianIntegral w.1.1 w.1.2 (D.z i)) (x.2, w.2) = 0 →
        ‖defectAt w.1.1 w.1.2 (D.z i) (x.2, w.2)‖ ^ 4 / rho x.2 < x.1 := by
    refine ((D.isCompact_pairs hs R).prod (isCompact_closedBall _ _)).eventually_forall_of_forall_eventually
      fun w hw => ?_
    have t := (continuousAt_derivSnd_and_defectAt w.1.1 w.1.2 (D.analyticAt_z hs (mem_ball_two hw.2) i)).tendsto.comp
      ((continuous_snd.fst.prodMk (continuous_fst.snd.prodMk continuous_snd.snd)).tendsto ((M, s), w))
    by_cases hcrit : derivSnd (abelianIntegral w.1.1 w.1.2 (D.z i)) (s, w.2) = 0
    · exact (((t.snd_nhds.norm.pow 4).div ((continuous_rho.comp continuous_fst.snd).tendsto ((M, s), w))
        (rho_pos (D.subset hs)).ne').eventually_lt (continuous_fst.fst.tendsto ((M, s), w))
          (hM _ hw.1 i _ hw.2 hcrit)).mono fun _ h _ => h
    · exact (t.fst_nhds.eventually_ne hcrit).mono fun _ h h' => (h h').elim
  filter_upwards [(eventually_all.2 key).eventually_nhds, (D.isOpen.eventually_mem hs).prod_inr_nhds M]
  rintro ⟨b, t⟩ hx ht _ ⟨D', hD', ht', w, hw, i, u, hu, hcrit, h0, rfl⟩
  by_contra! hlt
  have hc := (continuousAt_derivSnd_and_defectAt w.1 w.2 (D'.analyticAt_z ht' hu i)).tendsto.comp
    ((Continuous.prodMk_right w).tendsto (t, u))
  obtain ⟨y, ⟨h1, h2⟩, w', hw', j, v, hv, hcrit', e⟩ := (h𝒟 D' hD').exists_defectAt_eq hw
    (hw.1.ne_zero_of_defectAt ht' hu h0) ht' ht hu hcrit
    ((((hc.snd_nhds.norm.pow 4).div ((continuous_rho.comp continuous_fst).tendsto (t, u))
      (rho_pos (D.subset ht)).ne').eventually_const_lt hlt).and (hx.curry_nhds.self_of_nhds.prod_inl_nhds u))
  have := h2 j (w', v) ⟨hw', hv⟩ hcrit'
  dsimp only at this
  rw [e] at this
  exact this.not_gt h1

structure IsBoundedAtlas (𝒟 : Set DiscChart) : Prop where
  compatible : ∀ D ∈ 𝒟, ∀ D' ∈ 𝒟, D'.Compatible D
  bounded : ∃ B : ℝ, ∀ s ∈ ball (0 : ℂ) 1, ∃ D ∈ 𝒟, s ∈ D.domain ∧ ∀ i, ∀ u ∈ closedBall (0 : ℂ) 1,
    coefficientBound (D.τ s) * (‖(rho s : ℂ) • fderiv ℂ (D.z i) (s, u) (1, 0)‖ + 2 * ‖D.z i (s, u)‖) ≤ B

theorem IsBoundedAtlas.defectAt_eq_zero (h𝒟 : IsBoundedAtlas 𝒟) (hD : D ∈ 𝒟) {p q} (h : D.IsPair p q)
    (hs : s ∈ D.domain) {i u} (hu : u ∈ ball (0 : ℂ) 2) (hcrit : derivSnd (abelianIntegral p q (D.z i)) (s, u) = 0) :
    defectAt p q (D.z i) (s, u) = 0 := by
  by_contra h0
  obtain ⟨R, a, hpos, ha⟩ : ∃ R a, 0 < a ∧ a ∈ sizes 𝒟 R s := ⟨_, _, div_pos (pow_pos (norm_pos_iff.2 h0) 4)
    (rho_pos (D.subset hs)), D, hD, hs, (p, q), ⟨h, le_rfl⟩, i, u, hu, hcrit, h0, rfl⟩
  obtain ⟨B, hB⟩ := h𝒟.bounded
  have hball {s a} (ha : a ∈ sizes 𝒟 R s) : s ∈ ball (0 : ℂ) 1 := let ⟨D, _, hs, _⟩ := ha; D.subset hs
  have hle {s a} (ha : a ∈ sizes 𝒟 R s) : a ≤ R ^ 2 * B ^ 4 * rho s := le_of_forall_gt_imp_ge_of_dense fun M hM => by
    obtain ⟨D, hD, hs, hB⟩ := hB s (hball ha)
    refine (eventually_size_le (h𝒟.compatible D hD) hs fun w hw i u hu _ => lt_of_le_of_lt ?_ hM).self_of_nhds a ha
    have hρ := rho_pos (hball ha)
    have hn : 0 ≤ hodgeNormSq w.1 := norm_nonneg _
    rw [div_le_iff₀ hρ]
    calc _ ≤ (√(hodgeNormSq w.1 * rho s) * B) ^ 4 := pow_le_pow_left₀ (norm_nonneg _)
          ((hw.1.norm_defectAt_le hs (mem_ball_two hu) i).trans (by grw [hB i u hu])) 4
      _ = (√(hodgeNormSq w.1 * rho s) ^ 2) ^ 2 * B ^ 4 := by ring
      _ ≤ (R * rho s) ^ 2 * B ^ 4 := by grw [Real.sq_sqrt (by positivity), D.hodgeNormSq_le hw]
      _ = _ := by ring
  obtain ⟨M, hM, hleast⟩ := Real.exists_isLUB (s := {a | ∃ s, a ∈ sizes 𝒟 R s}) ⟨a, s, ha⟩
    ⟨R ^ 2 * B ^ 4, fun a ⟨s, ha⟩ => (hle ha).trans (mul_le_of_le_one_right (by positivity) (by simp [rho]))⟩
  replace hpos : 0 < M := hpos.trans_le (hM ⟨s, ha⟩)
  have : ∀ᶠ b in 𝓝 M, ∀ s ∈ closedBall (0 : ℂ) 1, ∀ a ∈ sizes 𝒟 R s, a ≤ b := by
    refine (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun s hs' => ?_
    by_cases hs : s ∈ ball (0 : ℂ) 1
    · obtain ⟨D, hD, hs, -⟩ := hB s hs
      refine eventually_size_le (h𝒟.compatible D hD) hs fun w hw i u hu hcrit => ?_
      by_cases h0 : defectAt w.1 w.2 (D.z i) (s, u) = 0
      · simpa [h0]
      obtain ⟨t, b, hb, hlt⟩ := exists_larger_size ⟨D, hD, hs, w, hw, i, u, mem_ball_two hu, hcrit, h0, rfl⟩
      exact hlt.trans_le (hM ⟨t, hb⟩)
    · have h1 : ‖s‖ = 1 := le_antisymm (by simpa using hs') (by simpa using hs)
      have : ∀ᶠ x : ℝ × ℂ in 𝓝 (M, s), R ^ 2 * B ^ 4 * rho x.2 < x.1 :=
        ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa [rho, h1])
      exact this.mono fun x hx a ha => (hle ha).trans hx.le
  obtain ⟨b, hb, hall⟩ := this.exists_lt
  exact hb.not_ge (hleast fun a ⟨s, ha⟩ => hall s (ball_subset_closedBall (hball ha)) a ha)

theorem IsBoundedAtlas.exists_eq_smul (h𝒟 : IsBoundedAtlas 𝒟) (hD : D ∈ 𝒟) (h0 : 0 ∈ D.domain) {a b}
    (ha0 : a ≠ 0) (ha : D.IsPair a (star a)) (hb : D.IsPair b (star b)) : ∃ t : ℝ, b = (t : ℂ) • a := by
  have hlin {v} (hv : v ∈ ball (0 : ℂ) 2) :=
    derivSnd_and_defectAt_combination a (star a) (D.analyticAt_z h0 hv 0) b (star b)
  obtain ⟨u, hne, hu⟩ := ((ha.isolated h0 (mem_ball_self two_pos) ha0 0).and
    (eventually_nhdsWithin_of_eventually_nhds (isOpen_ball.eventually_mem (mem_ball_self two_pos)))).exists
  have h (a) := analyticAt_abelianIntegral a (star a) (D.analyticAt_z h0 hu 0)
  obtain ⟨t, ht⟩ := exists_real_ratio (h a).curry_right (h b).curry_right
    (analyticAt_derivFst (h a)).curry_right (analyticAt_derivFst (h b)).curry_right hne (by
      filter_upwards [isOpen_ball.eventually_mem hu] with v hv
      obtain ⟨e₁, e₂⟩ := hlin hv (derivSnd (abelianIntegral b (star b) (D.z 0)) (0, v))
        (-derivSnd (abelianIntegral a (star a) (D.z 0)) (0, v))
      rw [h𝒟.defectAt_eq_zero hD (ha.combination hb _ _) h0 hv (e₁.trans (by ring))] at e₂
      simp only [defectAt, star_star, ofReal_rho, map_zero, derivSnd] at e₂
      linear_combination -e₂)
  refine ⟨t, by_contra fun hbt => ?_⟩
  have hp : (t : ℂ) • a + (-1 : ℂ) • b ≠ 0 := fun h => hbt (Eq.symm (by simpa [add_neg_eq_zero] using h))
  obtain ⟨v, hne, e, hv⟩ := (((ha.combination hb t (-1)).isolated h0 hu hp 0).and
    (eventually_nhdsWithin_of_eventually_nhds (ht.and (isOpen_ball.eventually_mem hu)))).exists
  exact hne ((hlin hv _ _).1.trans (by simp only [derivSnd] at e ⊢; linear_combination -e))

theorem exists_isPair_pullback (hs : s ∈ D.domain) {S : ℂ → Pt g} {a : SymplecticIndex g → ℂ}
    (ha : ∀ t ∈ D.domain, (a + t • star a) ᵥ* omR (S t) = 0) {Q : Matrix (SymplecticIndex g) (SymplecticIndex D.dim) ℚ → Prop}
    (h : ∀ t ∈ D.domain, ∃ α, IsRationalHom (D.τ t) (S t) α ∧ Q α) :
    ∃ α, Q α ∧ D.IsPair (pullback α a) (star (pullback α a)) := by
  have : Countable (Matrix (SymplecticIndex g) (SymplecticIndex D.dim) ℚ) := inferInstanceAs (Countable (_ → _ → ℚ))
  obtain ⟨α, w, ⟨ht, -, hQ⟩, hf⟩ := exists_frequently_fst_ne (Y := Unit)
    (fun α w => w.1 ∈ D.domain ∧ IsRationalHom (D.τ w.1) (S w.1) α ∧ Q α)
    ((D.isOpen.eventually_mem hs).mono fun t ht => (h t ht).imp fun α h => ⟨(), ht, h⟩)
  refine ⟨α, hQ, D.isPair_of_frequently ht (frequently_nhdsWithin_iff.2
    ((continuous_fst.tendsto w).frequently (hf.mono fun w hw => ⟨?_, hw.2⟩)))⟩
  rw [star_star, and_self, star_pullback, pullback_add_smul]
  exact pullback_vecMul_periodRight hw.1.2.1 (ha _ hw.1.1)

theorem isRationalHom_of_commute {τ : Pt g} (hτ : τ ∈ siegel g) {A : Mat g ℚ} (h : cx τ * toR A = toR A * cx τ) :
    IsRationalHom τ τ A := by
  obtain ⟨-, hsp, -, -, hcx⟩ := (L1_holds g).1 τ hτ
  have hR : toC (cx τ) * omR τ = Complex.I • omR τ := (hcx _).2 rfl
  have hmul (A B : Mat g ℝ) : toC (A * B) = toC A * toC B := Matrix.map_mul (f := Complex.ofRealHom)
  have hJ : omL τ = (omR τ)ᵀ * toC (J (Fin g) ℝ) := by
    simp [omL, omR, toC, J, fromBlocks_map, Matrix.map_neg, transpose_fromRows, fromCols_mul_fromBlocks, hτ.1.eq]
  have hL : omL τ * toC (cx τ) = -(Complex.I • omL τ) := by
    rw [hJ, Matrix.mul_assoc, ← hmul, eq_neg_of_add_eq_zero_right hsp, toC, Matrix.map_neg _ Complex.ofReal_neg,
      ← toC, hmul, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.smul_mul, ← transpose_smul, ← hR, transpose_mul]
    rfl
  have := congrArg (fun B => omL τ * toC B * omR τ) h
  simp only [hmul, ← Matrix.mul_assoc, hL] at this
  rw [Matrix.mul_assoc _ (toC (cx τ)), hR] at this
  simp only [Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, neg_eq_iff_add_eq_zero, ← add_smul] at this
  exact (smul_eq_zero.1 this).resolve_left (by simp)

theorem eventually_forall_of_isCompact {α Y : Type*} [TopologicalSpace Y] {l : Filter α} {K : Set Y}
    (hK : IsCompact K) {Q : α → Y → Prop} (h : ∀ y ∈ K, ∀ᶠ z in l ×ˢ 𝓝 y, Q z.1 z.2) :
    ∀ᶠ a in l, ∀ y ∈ K, Q a y :=
  (Eventually.curry (hK.mem_prod_nhdsSet_of_forall h)).mono fun _ h => h.self_of_nhdsSet

variable {P : PeriodMap X g}

def chartBound (C : P.AbelChart) (i : Fin (C.count + 1)) (x : Pt g × ℂ) : ℝ :=
  coefficientBound (C.τ x.1) * (ContinuousLinearMap.opNorm (fderiv ℂ (C.z i) x) * (12 * ‖x.1‖) + 2 * ‖C.z i x‖)

theorem exists_chartBound_le {𝒜 : Set P.AbelChart} {K : Set X} (hK : IsCompact K) (h : ∀ x ∈ K, ∃ C ∈ 𝒜, x ∈ C.domain) :
    ∃ B : ℝ, ∀ x ∈ K, ∃ C ∈ 𝒜, x ∈ C.domain ∧ ∀ i, ∀ u ∈ closedBall (0 : ℂ) 1, chartBound C i (C.branch x, u) ≤ B := by
  refine (eventually_forall_of_isCompact (l := atTop) hK fun x hx => ?_).exists
  obtain ⟨C, hC, hx⟩ := h x hx
  refine (((C.isOpen.eventually_mem hx).prod_inr atTop).and (eventually_all.2 fun i =>
    eventually_forall_of_isCompact (isCompact_closedBall _ _) fun u hu => ?_)).mono fun _ h => ⟨C, hC, h⟩
  have hz := C.analyticAt_z x hx i u (mem_ball_two hu)
  have hc : ContinuousAt (chartBound C i) (C.branch x, u) :=
    ((continuousAt_coefficientBound (C.mem x hx)).comp (C.analyticAt_τ x hx).continuousAt).fst'.mul
      ((hz.fderiv.continuousAt.norm.mul (continuousAt_const.mul continuousAt_fst.norm)).add
        (continuousAt_const.mul hz.continuousAt.norm))
  filter_upwards [(hc.tendsto.comp (((C.isBranch x hx).continuousAt.tendsto.comp
    ((tendsto_snd (f := (atTop : Filter ℝ))).comp tendsto_fst)).prodMk_nhds tendsto_snd)).eventually_le_const
      (lt_add_one _), ((eventually_ge_atTop (chartBound C i (C.branch x, u) + 1)).prod_inl (𝓝 x)).prod_inl (𝓝 u)]
    with w a b using a.trans b

structure Restriction (𝒜 : Set P.AbelChart) (φ : ℂ → X) where
  C : P.AbelChart
  S : ℂ → Pt g
  centre : ℂ
  radius : ℝ
  mem : C ∈ 𝒜
  isDisc : IsDisc S
  spec : ∀ {t}, t ∈ ball centre radius → t ∈ ball 0 1 ∧ φ t ∈ C.domain ∧ C.branch (φ t) = S t

@[reducible] def Restriction.chart {𝒜 : Set P.AbelChart} {φ : ℂ → X} (r : Restriction 𝒜 φ) : DiscChart where
  domain := ball r.centre r.radius
  dim := r.C.dim
  weight := r.C.weight
  count := r.C.count
  τ t := r.C.τ (r.S t)
  z i y := r.C.z i (r.S y.1, y.2)
  isOpen := isOpen_ball
  isPreconnected := (convex_ball _ _).isPreconnected
  subset _ h := (r.spec h).1
  weight_pos := r.C.weight_pos
  mem h := (r.spec h).2.2 ▸ r.C.mem _ (r.spec h).2.1
  analyticAt_τ h := (r.C.analyticAt_τ _ (r.spec h).2.1).comp_of_eq (r.isDisc.analyticAt (r.spec h).1) (r.spec h).2.2.symm
  analyticAt_z {s u} h hu i := (r.C.analyticAt_z _ (r.spec h).2.1 i u hu).comp_of_eq
    (((r.isDisc.analyticAt (r.spec h).1).comp_of_eq (analyticAt_fst (p := (s, u))) rfl).prod analyticAt_snd)
    (Prod.ext (r.spec h).2.2.symm rfl)
  generates _ h := by simpa only [(r.spec h).2.2] using r.C.generates _ (r.spec h).2.1

end Extremal

open Extremal in
theorem PeriodMap.IsAbelAtlas.noExtremalDisc {P : PeriodMap X g} {𝒜 : Set P.AbelChart} {U : Set X}
    (h𝒜 : IsAbelAtlas 𝒜 U) : P.NoExtremalDisc U := by
  intro K φ T hK hKU hφ hT hmem a ha
  replace hT : IsDisc T := ⟨hT _, fun hs => mem_siegel (hmem _ hs).2⟩
  obtain ⟨B, hB⟩ := exists_chartBound_le hK fun x hx => h𝒜.exists_mem x (hKU hx)
  have hr (s) (hs : s ∈ ball (0 : ℂ) 1) : ∃ r : Restriction 𝒜 φ, s ∈ r.chart.domain ∧
      (∃ γ : Sp g, ∀ t, r.S t = act γ.1 (T t)) ∧ ∀ i, ∀ u ∈ closedBall (0 : ℂ) 1, chartBound r.C i (r.S s, u) ≤ B := by
    obtain ⟨C, hC, hx, hB⟩ := hB _ (hmem s hs).1
    obtain ⟨γ, hγ, e⟩ := (mem_periods_iff (hmem s hs).2).1 (C.isBranch _ hx).mem
    have hc := hφ.continuousAt (isOpen_ball.mem_nhds hs)
    obtain ⟨ε, hε, h⟩ := eventually_nhds_iff_ball.1 ((isOpen_ball.eventually_mem hs).and
      ((hc.eventually (C.isOpen.eventually_mem hx)).and
        ((hc.prodMk ((hT.act γ).analyticAt hs).continuousAt).eventually (e ▸ (C.isBranch _ hx).eventually_eq))))
    exact ⟨⟨C, _, s, ε, hC, hT.act γ, fun {t} ht => ⟨(h t ht).1, (h t ht).2.1,
      ((h t ht).2.2 ((mem_periods_iff (hmem t (h t ht).1).2).2 ⟨γ, hγ, rfl⟩)).symm⟩⟩, mem_ball_self hε,
      ⟨γ, fun _ => rfl⟩, by rw [e] at hB; exact hB⟩
  have h𝒟 : IsBoundedAtlas (Set.range fun r : Restriction 𝒜 φ => r.chart) := by
    refine ⟨?_, B, fun s hs => ?_⟩
    · rintro _ ⟨r', rfl⟩ _ ⟨r, rfl⟩ s h h'
      have := h𝒜.isCoveredBy _ r.mem _ r'.mem _ (r.spec h).2.1 (r'.spec h').2.1
      rwa [(r.spec h).2.2, (r'.spec h').2.2] at this
    obtain ⟨r, h, -, hB⟩ := hr s hs
    refine ⟨_, ⟨r, rfl⟩, h, fun i u hu => le_trans ?_ (hB i u hu)⟩
    have hz := r.C.analyticAt_z _ (r.spec h).2.1 i u (mem_ball_two hu)
    rw [(r.spec h).2.2] at hz
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
    have h1 := (r.chart.analyticAt_z h (mem_ball_two hu) i).differentiableAt.hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s u))
    have h2 := hz.differentiableAt.hasFDerivAt.comp_hasDerivAt s
      ((r.isDisc.analyticAt hs).differentiableAt.hasDerivAt.prodMk (hasDerivAt_const s u))
    rw [h1.unique h2, ← map_smul]
    exact ContinuousLinearMap.le_opNorm_of_le _ (norm_prod_le_iff.2 ⟨r.isDisc.norm_deriv_le hs, by simp⟩)
  by_contra ha0
  obtain ⟨r, h0, ⟨γ, hγ⟩, -⟩ := hr 0 (mem_ball_self one_pos)
  obtain ⟨α, hb0, hb⟩ := exists_isPair_pullback h0 (S := r.S) (a := transport γ a)
    (Q := fun α => pullback α (transport γ a) ≠ 0)
    (fun t ht => by
      rw [hγ, star_transport, transport_add_smul]
      exact transport_vecMul_periodRight γ (hT.mem (r.spec ht).1) (ha t (r.spec ht).1))
    fun t ht => by
      have := r.C.isPowerQuotient _ (r.spec ht).2.1 _ (transport_ne_zero γ ha0)
      rwa [(r.spec ht).2.2] at this
  obtain ⟨A, hA, hc⟩ := exists_isPair_pullback h0 (fun t ht => (hb t ht).1)
    (Q := fun A => ∀ t : ℝ, (toR A - t • 1).det ≠ 0) fun t ht => by
      obtain ⟨A, h, hA⟩ := r.C.endomorphism _ (r.spec ht).2.1
      rw [(r.spec ht).2.2] at h
      exact ⟨A, isRationalHom_of_commute (r.chart.mem ht) h, hA⟩
  obtain ⟨t, ht⟩ := h𝒟.exists_eq_smul ⟨r, rfl⟩ h0 hb0 hb hc
  refine hb0 (eq_zero_of_vecMul_eq_zero (M := Complex.ofRealHom.mapMatrix (toR A - t • 1))
    (by rw [← RingHom.map_det]; exact Complex.ofReal_ne_zero.2 (hA t)) ?_)
  rw [show Complex.ofRealHom.mapMatrix (toR A - t • 1) = A.map (Rat.cast : ℚ → ℂ) - (t : ℂ) • 1 by
    ext i j; by_cases h : i = j <;> simp [toR, h], vecMul_sub, vecMul_smul, vecMul_one]
  exact sub_eq_zero.2 ht

end MainClauses.AnabelianReciprocity.Forms.Hecke
