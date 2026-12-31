import Gln.ArtinConjecture.GaloisFields.LFunctions.GodementJacquetLocal.LaurentPolynomialValue
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.EpsilonMonomial
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
set_option autoImplicit false
set_option linter.unusedSectionVars false
attribute [-instance] AutomorphicRepresentationsGL.matrixMeasurableSpace
open MeasureTheory Matrix Complex LocalCorrespondence ArtinGalois.AutZ ArtinGalois.SchwartzMatrixEquivariantMap ArtinGalois.Z
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.LaurentPolynomialValue
variable {x : LF} {n : ℕ}

instance localFieldBorelSpace : BorelSpace x.K := ⟨rfl⟩
instance borelSpaceGroup : BorelSpace (x.G n) := ⟨rfl⟩

abbrev P (x : LF) (n : ℕ) : Type := Fin n → Fin n → x.K

abbrev mu (D : Ms x) (n : ℕ) : Measure (P x n) := Measure.pi fun _ => Measure.pi fun _ => D.dx

instance muHaar (D : Ms x) : (mu D n).IsAddHaarMeasure := by
  have := D.haar
  have : SigmaFinite D.dx := inferInstance
  have : (Measure.pi fun _ : Fin n => D.dx).IsAddHaarMeasure := inferInstance
  have : SigmaFinite (Measure.pi fun _ : Fin n => D.dx) := inferInstance
  have : BorelSpace (Fin n → x.K) := inferInstance
  infer_instance

def tr (u l : P x n) : x.K := Matrix.trace (Matrix.of u * Matrix.of l)

theorem tr_eq (u l : P x n) : tr u l = ∑ i, ∑ j, u i j * l j i := by
  simp [tr, Matrix.trace, Matrix.mul_apply]

theorem tr_add (u l l' : P x n) : tr u (l + l') = tr u l + tr u l' := by
  simp [tr_eq, mul_add, Finset.sum_add_distrib]

theorem tr_sub (u v l : P x n) : tr (u - v) l = tr u l - tr v l := by
  simp [tr_eq, sub_mul, Finset.sum_sub_distrib]

theorem tr_cont (u : P x n) : Continuous (tr u) := by
  have : tr u = fun l => ∑ i, ∑ j, u i j * l j i := funext (tr_eq u)
  rw [this]; fun_prop

def box (x : LF) (n : ℕ) (R : ℝ) : Set (P x n) :=
  Set.univ.pi fun _ => Set.univ.pi fun _ => Metric.closedBall 0 R

theorem mem_box {R : ℝ} {l : P x n} : l ∈ box x n R ↔ ∀ i j, ‖l i j‖ ≤ R := by simp [box]

theorem box_compact (R : ℝ) : IsCompact (box x n R) :=
  isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _

theorem box_open {R : ℝ} (hR : 0 < R) : IsOpen (box x n R) :=
  isOpen_set_pi Set.finite_univ fun _ _ => isOpen_set_pi Set.finite_univ fun _ _ =>
    IsUltrametricDist.isOpen_closedBall _ hR.ne'

theorem box_add {R : ℝ} {l l' : P x n} (h : l ∈ box x n R) (h' : l' ∈ box x n R) : l + l' ∈ box x n R :=
  mem_box.2 fun i j => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (mem_box.1 h i j) (mem_box.1 h' i j))

theorem box_neg {R : ℝ} {l : P x n} (h : l ∈ box x n R) : -l ∈ box x n R :=
  mem_box.2 fun i j => by simpa using mem_box.1 h i j

theorem psi_lc (D : Ms x) : IsLocallyConstant fun a => (D.ψ a : ℂ) := by
  obtain ⟨c, hc, -⟩ := SymplecticTransfer.exists_conductor (F := x.F) (v := x.v) D.ψ D.cont D.ne
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun a => ?_
  filter_upwards [Metric.closedBall_mem_nhds a (zpow_pos (SymplecticTransfer.residueCard_pos₃ x.v) c)] with b hb
  have : D.ψ (b - a) = 1 := hc _ (by simpa [dist_eq_norm] using hb)
  have e := AddChar.map_add_eq_mul D.ψ (b - a) a
  rw [sub_add_cancel, this, one_mul] at e
  rw [e]

def ann (D : Ms x) (R : ℝ) : Set (P x n) := {w | ∀ l ∈ box x n R, D.ψ (tr w l) = 1}

theorem ann_open (D : Ms x) {R : ℝ} (hR : 0 < R) : IsOpen (ann (n := n) D R) := by
  obtain ⟨c, hc, -⟩ := SymplecticTransfer.exists_conductor (F := x.F) (v := x.v) D.ψ D.cont D.ne
  have q0 := zpow_pos (SymplecticTransfer.residueCard_pos₃ x.v) c
  refine isOpen_iff_mem_nhds.2 fun w hw => ?_
  have hb : (fun w' : P x n => w' - w) ⁻¹' box x n (SymplecticTransfer.qv x.v ^ c / R) ∈ 𝓝 w :=
    ((box_open (div_pos q0 hR)).preimage (continuous_id.sub continuous_const)).mem_nhds
      (mem_box.2 fun i j => by simp [(div_pos q0 hR).le])
  filter_upwards [hb] with w' hw' l hl
  have h1 : D.ψ (tr (w' - w) l) = 1 := hc _ (by
    rw [tr_eq]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg q0.le fun i _ =>
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg q0.le fun j _ => ?_
    rw [norm_mul]
    refine (mul_le_mul (mem_box.1 hw' i j) (mem_box.1 hl j i) (norm_nonneg _) (div_pos q0 hR).le).trans_eq ?_
    field_simp)
  have e : tr w' l = tr (w' - w) l + tr w l := by rw [tr_sub, sub_add_cancel]
  rw [e, AddChar.map_add_eq_mul, h1, hw l hl, one_mul]

theorem ann_small (D : Ms x) {δ : ℝ} (hδ : 0 < δ) : ∃ R₀ : ℝ, ∀ R, R₀ ≤ R → ∀ w ∈ ann (n := n) D R, ‖w‖ < δ := by
  obtain ⟨c, -, y, -, hy⟩ := SymplecticTransfer.exists_conductor (F := x.F) (v := x.v) D.ψ D.cont D.ne
  refine ⟨‖y‖ / δ, fun R hR w hw => (pi_norm_lt_iff hδ).2 fun i => (pi_norm_lt_iff hδ).2 fun j => ?_⟩
  by_cases h0 : w i j = 0
  · simpa [h0] using hδ
  let l : P x n := fun a b => if a = j ∧ b = i then y / w i j else 0
  have e : tr w l = y := by
    rw [tr_eq, Finset.sum_eq_single i, Finset.sum_eq_single j]
    · simp [l, mul_div_cancel₀ _ h0]
    · intro b _ hb; simp [l, hb]
    · simp
    · intro a _ ha; simp [l, ha]
    · simp
  have : ¬ l ∈ box x n R := fun hl => hy (by rw [← hw l hl, e])
  have hR0 : 0 ≤ R := le_trans (by positivity) hR
  by_contra hc
  refine this (mem_box.2 fun a b => ?_)
  simp only [l]
  split_ifs with hab
  · rw [norm_div]
    refine le_trans ?_ hR
    exact div_le_div_of_nonneg_left (norm_nonneg _) hδ (not_lt.1 hc)
  · simpa using hR0

def phR (D : Ms x) (g₁ : P x n) (R : ℝ) : P x n → ℂ := fun l => if l ∈ box x n R then (D.ψ (-tr g₁ l) : ℂ) else 0

theorem isSchwartzVanishing_phR (D : Ms x) (g₁ : P x n) {R : ℝ} (hR : 0 < R) : IsSchwartzVanishingIf false (phR D g₁ R) := by
  refine ⟨⟨(IsLocallyConstant.iff_eventually_eq (phR D g₁ R)).2 fun (l : P x n) => ?_, ?_⟩, by simp⟩
  · by_cases hl : l ∈ box x n R
    · filter_upwards [(box_open hR).mem_nhds hl,
        ((psi_lc D).comp_continuous (tr_cont g₁).neg).eventually_eq l] with y hy e
      have e' : (D.ψ (-tr g₁ y) : ℂ) = (D.ψ (-tr g₁ l) : ℂ) := e
      show (if _ then _ else _) = (if _ then _ else _)
      rw [if_pos hy, if_pos hl, e']
    · filter_upwards [(box_compact R).isClosed.isOpen_compl.mem_nhds hl] with y hy
      show (if _ then _ else _) = (if _ then _ else _)
      rw [if_neg (show y ∉ box x n R from hy), if_neg hl]
  · exact HasCompactSupport.intro (box_compact R) fun l hl => if_neg hl

theorem godementJacquetFourier_phR (D : Ms x) (g₁ : P x n) (R : ℝ) (u : P x n) :
    godementJacquetFourier D (phR D g₁ R) u = if u - g₁ ∈ ann D R then ((mu D n).real (box x n R) : ℂ) else 0 := by
  let h : P x n → ℂ := fun l => if l ∈ box x n R then (D.ψ (tr (u - g₁) l) : ℂ) else 0
  have e : godementJacquetFourier D (phR D g₁ R) u = ∫ l, h l ∂mu D n := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun l => ?_)
    show phR D g₁ R l * (D.ψ (tr u l) : ℂ) = h l
    simp only [h, phR]
    by_cases hl : l ∈ box x n R
    · rw [if_pos hl, if_pos hl, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, tr_sub, neg_add_eq_sub]
    · rw [if_neg hl, if_neg hl, zero_mul]
  rw [e]
  split_ifs with hu
  · have : h = (box x n R).indicator fun _ => (1 : ℂ) := funext fun l => by
      by_cases hl : l ∈ box x n R
      · simp [h, hl, hu l hl]
      · simp [h, hl]
    rw [this, integral_indicator_const _ (box_compact R).isClosed.measurableSet]
    simp
  · simp only [ann, Set.mem_ofPred_eq, not_forall] at hu
    obtain ⟨l₀, hl₀, hne⟩ := hu
    have t : ∀ l, h (l₀ + l) = (D.ψ (tr (u - g₁) l₀) : ℂ) * h l := fun l => by
      by_cases hl : l ∈ box x n R
      · simp [h, hl, box_add hl₀ hl, tr_add, AddChar.map_add_eq_mul]
      · have : l₀ + l ∉ box x n R := fun hc => hl (by simpa using box_add (box_neg hl₀) hc)
        simp [h, hl, this]
    have i := integral_add_left_eq_self (μ := mu D n) h l₀
    simp only [t, integral_const_mul] at i
    by_contra hI
    exact hne (Circle.coe_eq_one.1 ((mul_eq_right₀ hI).1 i))

theorem openEmb : Topology.IsOpenEmbedding fun g : x.G n => (g.val : P x n) := by
  refine ⟨Units.isEmbedding_val_mk' (f := Inv.inv) (fun A hA => ?_) (fun u => (Matrix.coe_units_inv u).symm), ?_⟩
  · refine (continuousAt_matrix_inv _ ?_).continuousWithinAt
    exact NormedRing.inverse_continuousAt ((Matrix.isUnit_iff_isUnit_det A).1 hA).unit
  · have : Set.range (fun g : x.G n => (g.val : P x n)) = {M : Matrix (Fin n) (Fin n) x.K | M.det ≠ 0} := by
      ext M
      exact ⟨by rintro ⟨g, rfl⟩; exact GeneralLinearGroup.det_ne_zero g,
        fun h => ⟨GeneralLinearGroup.mkOfDetNeZero M h, rfl⟩⟩
    rw [this]
    exact isOpen_ne.preimage continuous_id.matrix_det

abbrev toP (g : x.G n) : P x n := g.val

abbrev nd (g : x.G n) : ℝ := ‖g.val.det‖

theorem normDet_pos₄ (g : x.G n) : 0 < nd g := norm_pos_iff.2 (GeneralLinearGroup.det_ne_zero g)

theorem isLocallyConstant_nd : IsLocallyConstant (nd : x.G n → ℝ) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun g => ?_
  have c : Continuous fun h : x.G n => h.val.det := Units.continuous_val.matrix_det
  filter_upwards [c.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ (normDet_pos₄ g))] with h hh
  have hh' : ‖h.val.det - g.val.det‖ < ‖g.val.det‖ := by simpa [dist_eq_norm] using hh
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hh'.ne
  rw [sub_add_cancel, max_eq_right hh'.le] at this
  exact this

variable {L : LL} {σ τ : Irr x n} {B : σ.V →ₗ[ℂ] τ.V →ₗ[ℂ] ℂ} {μ : Measure (x.G n)} {Φ : x.W}

theorem orbit_lc (σ : Irr x n) (a : σ.V) : IsLocallyConstant fun g => σ.π g a := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun g => ?_
  filter_upwards [((σ.smooth a).preimage (continuous_const_mul g⁻¹)).mem_nhds (by simp)] with h hh
  have e : σ.π g (σ.π (g⁻¹ * h) a) = σ.π g a := congrArg _ hh
  rwa [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left] at e

def itg (φ : Fn x n) (f : x.G n → ℂ) (s : ℂ) (g : x.G n) : ℂ := φ g.val * f g * (nd g : ℂ) ^ (s + ((n : ℂ) - 1) / 2)

theorem godementJacquetZeta_eq_integral_itg (φ : Fn x n) (f : x.G n → ℂ) (s : ℂ) : godementJacquetZeta₂ μ φ f s = ∫ g, itg φ f s g ∂μ := rfl

abbrev co (B : σ.V →ₗ[ℂ] τ.V →ₗ[ℂ] ℂ) (a : σ.V) (b : τ.V) (g : x.G n) : ℂ := B (σ.π g a) b

theorem co_lc (a : σ.V) (b : τ.V) : IsLocallyConstant (co B a b) := (orbit_lc σ a).comp fun v => B v b

theorem continuous_itg_co {φ : Fn x n} (hφ : IsLocallyConstant φ) (a : σ.V) (b : τ.V) (s : ℂ) :
    Continuous (itg φ (co B a b) s) :=
  ((hφ.continuous.comp Units.continuous_val).mul (co_lc a b).continuous).mul
    (isLocallyConstant_nd.comp fun t : ℝ => (t : ℂ) ^ (s + ((n : ℂ) - 1) / 2)).continuous

theorem Hyp.boxInt (H : Hyp L x n σ τ B μ Φ) (D : Ms x) (a : σ.V) (b : τ.V) (R₀ : ℝ) :
    ∃ R, R₀ ≤ R ∧ ∃ (g₁ : P x n) (s : ℂ), Integrable (itg (phR D g₁ R) (co B a b) s) μ := by
  by_cases hf : ∀ g, co B a b g = 0
  · refine ⟨R₀, le_rfl, 0, 0, ?_⟩
    have : itg (phR D 0 R₀) (co B a b) 0 = fun _ => 0 := funext fun g => by simp [itg, hf]
    rw [this]; exact integrable_zero _ _ _
  push Not at hf
  obtain ⟨g₀, hg₀⟩ := hf
  have := H.haar
  obtain ⟨K₀, hK₀, hK₀'⟩ := exists_compact_mem_nhds (g₀⁻¹)
  let U : Set (x.G n) := interior K₀ ∩ {g | co B a b g⁻¹ = co B a b g₀} ∩ {g | nd g = nd g₀⁻¹}
  have hU : IsOpen U :=
    (isOpen_interior.inter (((co_lc a b).comp_continuous continuous_inv).isOpen_fiber _)).inter (isLocallyConstant_nd.isOpen_fiber _)
  have hgU : g₀⁻¹ ∈ U := ⟨⟨mem_interior_iff_mem_nhds.2 hK₀', by simp⟩, rfl⟩
  let g₁ : P x n := toP g₀⁻¹
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (openEmb.isOpenMap U hU) g₁
    (show g₁ ∈ toP '' U from ⟨_, hgU, rfl⟩)
  obtain ⟨R₁, hR₁⟩ := ann_small (n := n) D hδ
  let R := max (max R₀ R₁) 1
  have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨R, (le_max_left _ _).trans (le_max_left _ _), g₁, ?_⟩
  let S : Set (x.G n) := {g | toP g - g₁ ∈ ann D R}
  have hSo : IsOpen S := (ann_open D hR).preimage (openEmb.continuous.sub continuous_const)
  have hgS : g₀⁻¹ ∈ S := fun l _ => by
    show D.ψ (tr (g₁ - g₁) l) = 1
    rw [tr_sub, sub_self, AddChar.map_zero_eq_one]
  have hSU : S ⊆ U := fun g hg => by
    have h1 : toP g ∈ Metric.ball g₁ δ := by
      rw [mem_ball_iff_norm]
      exact hR₁ R ((le_max_right _ _).trans (le_max_left _ _)) _ hg
    obtain ⟨g', hg', e⟩ := hball h1
    exact openEmb.injective e ▸ hg'
  have hSf : μ S ≠ ⊤ :=
    ((measure_mono (hSU.trans fun g hg => interior_subset hg.1.1)).trans_lt hK₀.measure_lt_top).ne
  have hSp : μ.real S ≠ 0 := by
    rw [measureReal_def, ENNReal.toReal_ne_zero]
    exact ⟨(hSo.measure_pos μ ⟨_, hgS⟩).ne', hSf⟩
  let V : ℂ := ((mu D n).real (box x n R) : ℂ)
  have hV : V ≠ 0 := by
    simp only [V, ne_eq, ofReal_eq_zero, measureReal_def, ENNReal.toReal_eq_zero_iff, not_or]
    exact ⟨((box_open hR).measure_pos _ ⟨0, mem_box.2 fun i j => by simp [hR.le]⟩).ne', (box_compact R).measure_lt_top.ne⟩
  have h2 : ∀ s, godementJacquetZeta₂ μ (godementJacquetFourier D (phR D g₁ R)) (fun g => B (σ.π g⁻¹ a) b) s ≠ 0 := fun s => by
    have e : itg (godementJacquetFourier D (phR D g₁ R)) (fun g => B (σ.π g⁻¹ a) b) s =
        S.indicator fun _ => V * co B a b g₀ * (nd g₀⁻¹ : ℂ) ^ (s + ((n : ℂ) - 1) / 2) := funext fun g => by
      show godementJacquetFourier D (phR D g₁ R) (toP g) * B (σ.π g⁻¹ a) b * _ = _
      rw [godementJacquetFourier_phR]
      by_cases hg : g ∈ S
      · have hu := hSU hg
        rw [Set.indicator_of_mem hg, if_pos (show toP g - g₁ ∈ ann D R from hg), show B (σ.π g⁻¹ a) b = co B a b g₀ from hu.1.2, hu.2]
      · rw [Set.indicator_of_notMem hg, if_neg (show toP g - g₁ ∉ ann D R from hg)]; simp
    show (∫ g, itg (godementJacquetFourier D (phR D g₁ R)) (fun g => B (σ.π g⁻¹ a) b) s g ∂μ) ≠ 0
    rw [e, integral_indicator_const _ hSo.measurableSet, Complex.real_smul]
    exact mul_ne_zero (ofReal_ne_zero.2 hSp)
      (mul_ne_zero (mul_ne_zero hV hg₀) (by simp [cpow_eq_zero_iff, (normDet_pos₄ g₀⁻¹).ne']))
  obtain ⟨E, E', ⟨c, hE⟩, hE', hfe⟩ := H.fe D (isSchwartzVanishing_phR D g₁ hR) a b
  by_contra hno
  push Not at hno
  have E0 : E = 0 := ev_uniq ⟨c, fun s hs => by
    show ev x E s = _
    unfold ev
    rw [← hE s hs]
    show (∫ g, itg (phR D g₁ R) (co B a b) s g ∂μ) * _ = _
    rw [integral_undef (hno s)]
    simp⟩
  obtain ⟨-, ⟨Ψ, -, -, c₂, hP⟩, -⟩ := H.gj L x n σ τ B μ Φ H.pos H.gen H.haar H.ne H.inv H.dg D _ H.dual
  obtain ⟨c', hc'⟩ := hE'
  let t : ℂ := ((max c' c₂ + 1 : ℝ) : ℂ)
  have ht : c' < t.re ∧ c₂ < t.re := by
    constructor <;> simp only [t, ofReal_re] <;> linarith [le_max_left c' c₂, le_max_right c' c₂]
  have h3 := hc' t ht.1
  rw [H.flip_eq] at h3
  have h4 : ev x E' t = 0 := by
    have h := hfe (1 - t)
    rw [sub_sub_cancel] at h
    rw [h, E0]
    simp [ev]
  have h5 : (L.r x n τ).WeilDeligneLFactorInv Φ t ≠ 0 := fun h => by
    have := hP t ht.2
    rw [h, mul_zero] at this
    exact one_ne_zero this
  exact mul_ne_zero (h2 t) h5 (h3.trans h4)

theorem Hyp.intble (H : Hyp L x n σ τ B μ Φ) {φ : Fn x n} (hφ : φ ∈ MatrixSchwartzSpace x n) (a : σ.V) (b : τ.V) :
    ∃ c : ℝ, ∀ s : ℂ, c < s.re → Integrable (itg φ (co B a b) s) μ := by
  obtain ⟨D⟩ := H.ms
  have := H.haar
  obtain ⟨R₀, hR₀⟩ := hφ.2.isCompact.exists_bound_of_continuousOn (f := fun l : P x n => l) continuous_id.continuousOn
  obtain ⟨M, hM⟩ := hφ.2.exists_bound_of_continuous hφ.1.continuous
  obtain ⟨R, hR, g₁, s₀, h₀⟩ := H.boxInt D a b R₀
  obtain ⟨C, hC⟩ := (box_compact (x := x) (n := n) R).exists_bound_of_continuousOn
    (f := fun l : P x n => Matrix.det (Matrix.of l)) (by fun_prop : Continuous _).continuousOn
  refine ⟨s₀.re, fun s hs => (h₀.norm.const_mul (M * max C 1 ^ (s.re - s₀.re))).mono'
    (continuous_itg_co hφ.1 a b s).aestronglyMeasurable (Filter.Eventually.of_forall fun g => ?_)⟩
  simp only [itg, norm_mul, norm_cpow_eq_rpow_re_of_pos (normDet_pos₄ g)]
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM g.val)
  by_cases hg : (g.val : P x n) ∈ box x n R
  · have n1 : ‖phR D g₁ R g.val‖ = 1 := (congrArg norm (if_pos hg)).trans (Circle.norm_coe _)
    rw [n1, one_mul]
    have key : nd g ^ (s + ((n : ℂ) - 1) / 2).re ≤
        max C 1 ^ (s.re - s₀.re) * nd g ^ (s₀ + ((n : ℂ) - 1) / 2).re := by
      rw [show (s + ((n : ℂ) - 1) / 2).re = (s.re - s₀.re) + (s₀ + ((n : ℂ) - 1) / 2).re by simp only [add_re]; ring,
        Real.rpow_add (normDet_pos₄ g)]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (normDet_pos₄ g).le ((hC g.val hg).trans (le_max_left _ _))
        (by linarith)) (Real.rpow_nonneg (normDet_pos₄ g).le _)
    refine (mul_le_mul (mul_le_mul_of_nonneg_right (hM g.val) (norm_nonneg _)) key (Real.rpow_nonneg (normDet_pos₄ g).le _)
      (mul_nonneg hM0 (norm_nonneg _))).trans_eq ?_
    ring
  · have : φ g.val = 0 := by
      by_contra hne
      refine hg (mem_box.2 fun i j => ?_)
      have := hR₀ g.val (subset_tsupport _ hne)
      exact ((norm_le_pi_norm _ j).trans (norm_le_pi_norm (g.val : P x n) i)).trans (this.trans hR)
    rw [this, norm_zero, zero_mul, zero_mul]
    positivity

end ArtinGaloisProofs.LaurentPolynomialValue
