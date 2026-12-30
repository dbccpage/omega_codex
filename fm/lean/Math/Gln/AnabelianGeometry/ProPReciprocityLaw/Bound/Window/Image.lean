import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Window.Frame
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.CoverFamilies.JoinsOfFiltrations

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Topology Fintype NumberField

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Bound.Window

open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems TranscendenceDegreeOne TranscendenceDegreeOne.E ValLat PP

variable {b : PeriodBoundConeSystems.Base} {A : Arith} {dg : Degree A} {K : Type} [Field K] [NumberField K] {p : ℕ}
  [Fact p.Prime] {W : BoundedHeightWordSystem dg b (cF K)} {io : K →+* ℂ_[p]} {r : ℕ → ℕ} {m : LevelwiseModuleStructure W.L} {o : Pw io r}
  {w : FixedPlaceWindow m o} {ι κ : ExponentialSizeIndexSets b}

theorem step_of_img {C : ℝ} (hC : 0 < C)
    (hcard : ∀ᶠ j in (b.U : Filter ℕ), (card (ι.ι j) : ℝ) ≤ C * card (κ.ι j))
    {t : PeriodBoundConeSystems.Mat o.O κ ι} {x y} (h : Img w.S t x y) {c s} (hs : (w.S.U ι).cls s = x.step c) :
    y.step c = (w.S.U κ).cls fun j => w.S.mp (t j) (s j) := by
  refine le_antisymm (le_rel (le_of_forall_pos_le_add fun ε hε => ?_))
    (y.left c ▸ le_iInf₂ fun c' l => (h c' c l s).1 hs.le)
  obtain ⟨c', l, near⟩ := left_near x c (div_pos hε hC)
  obtain ⟨s', hs'⟩ := (w.S.U ι).surj (x.step c')
  refine (rel_mono_left ((h c' c l s').2 hs'.ge) _).trans ((rel_cls hcard t s' s).trans ?_)
  rwa [hs, hs', zero_add, ← le_div_iff₀' hC]

theorem NearlyUnit.one_sub_mul_card_le_rank_of_nearlyUnit {j : ℕ} {η : ℝ} {z : o.O j} (h : NearlyUnit η z)
    (hO : 0 < Real.log (Nat.card (o.O j))) (Ω : Type) [Fintype Ω] [DecidableEq Ω] :
    (1 - η) * card Ω ≤
      lg ((⊤ : (w.S.M j).Sub Ω).map (z • 1 : Matrix Ω Ω (o.O j)) : (w.S.M j).Sub Ω) := by
  rw [← w.S.rk_eq, w.rk, le_div_iff₀ hO]
  refine (h Ω).trans_eq (congrArg (fun n : ℕ => Real.log n)
    (Nat.card_congr (Equiv.subtypeEquivRight fun v => ?_)))
  simp only [Set.mem_range, LinearMap.mem_range, Matrix.mulVecLin_apply, Matrix.smul_mulVec,
    Matrix.one_mulVec]

structure Presents (F : Frame w) (t : Bool → PeriodBoundConeSystems.Mat o.O κ ι) where
  matrix : PeriodBoundConeSystems.Mat (fun _ => 𝓞 K) (κ.mul F.J) (ι.mul F.J)
  boundary : ∀ j, Finset (F.J.ι j)
  denominator : ∀ j, o.O j
  C : ℝ
  C_pos : 0 < C
  card_le : ∀ᶠ j in (b.U : Filter ℕ), (card (ι.ι j) : ℝ) ≤ C * card (κ.ι j)
  le_card : ∀ᶠ j in (b.U : Filter ℕ), (card (κ.ι j) : ℝ) ≤ C * card (ι.ι j)
  house : ∀ᶠ j in (b.U : Filter ℕ), HasEntriesOfHouseLe (1 * F.H j) (matrix j)
  small : ∀ ε > (0 : ℝ), ∀ᶠ j in (b.U : Filter ℕ), (boundary j).card ≤ ε * card (F.J.ι j) ∧
    0 < Real.log (Nat.card (o.O j)) ∧ NearlyUnit ε (denominator j)
  mul_basis : ∀ᶠ j in (b.U : Filter ℕ), ∀ i k x, ∀ a ∉ boundary j,
    denominator j * t i j k x * F.basis i j a =
      ∑ a', o.ρ₀ j (matrix j (k, a') (x, a)) * F.basis i j a'

def IsLow (H : ℕ → ℝ) (U : ∀ j, W.L.T ι j) : Prop :=
  ∃ C, ∀ᶠ j in (b.U : Filter ℕ), U j ∈ (W.g H ι).Low C j

theorem IsLow.map {H : ℕ → ℝ} {U : ∀ j, W.L.T ι j} (h : IsLow H U) {P : ℕ → Type}
    {f : ∀ j, P j → W.L.T ι j → W.L.T κ j} (hf : W.Lw H f) (q : ∀ j, P j) :
    IsLow H fun j => f j (q j) (U j) :=
  let ⟨C, h⟩ := h
  (hf C).imp fun _ k => (k.and h).mono fun _ a => a.1 _ _ a.2

theorem IsLow.inf_ker (m : LevelwiseModuleStructure W.L) {H : ℕ → ℝ} {U : ∀ j, W.L.T ι j} (h : IsLow H U)
    (bud : PeriodBoundConeSystems.Bud b H) (θ : PeriodBoundConeSystems.Mat (fun _ => 𝓞 K) κ ι) {C C₀ : ℝ}
    (hθ : ∀ᶠ j in (b.U : Filter ℕ), (card (κ.ι j) : ℝ) ≤ C * card (ι.ι j) ∧ HasEntriesOfHouseLe (C₀ * H j) (θ j)) :
    IsLow H fun j => U j ⊓ cmT m.ms (PeriodBoundConeSystems.up (θ j)) ⊥ := by
  have bot : IsLow H fun j => (⊥ : W.L.T κ j) := (W.g H κ).ends.imp fun _ h => h.mono fun _ a => a.2
  obtain ⟨D', h'⟩ := bot.map (low_of_eventually_height_le m (P := fun _ => Unit) (fun j _ => θ j) C₀ C bud
    (hθ.mono fun _ a => ⟨a.1, fun _ => a.2⟩)) fun _ => ()
  obtain ⟨D, h⟩ := h
  refine ((W.g H ι).lat D D').imp fun _ k => ?_
  filter_upwards [h, h', k] with j h h' k using (k _ h _ h').2

theorem card_mul_le {C : ℝ} (J : ExponentialSizeIndexSets b)
    (h : ∀ᶠ j in (b.U : Filter ℕ), (card (ι.ι j) : ℝ) ≤ C * card (κ.ι j)) :
    ∀ᶠ j in (b.U : Filter ℕ), (card ((ι.mul J).ι j) : ℝ) ≤ C * card ((κ.mul J).ι j) :=
  h.mono fun j h => by
    rw [card_prod, card_prod, Nat.cast_mul, Nat.cast_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h (J.pos j).le

variable (w) in
def redImage (t : PeriodBoundConeSystems.Mat o.O κ ι) (U : ∀ j, W.L.T ι j) : w.S.N κ :=
  (w.S.U κ).cls fun j => w.S.mp (t j) ((w.D.v ι j).f (U j))

namespace Presents

variable {F : Frame w} {t : Bool → PeriodBoundConeSystems.Mat o.O κ ι} (P : Presents F t) (U : ∀ j, W.L.T ι j)

def copies (j : ℕ) : W.L.T (ι.mul F.J) j := (W.L.cpV ι F.J j 1).f (U j) ⊓
  cmT m.ms (ι := ι.mul F.J) (κ := ι.mul F.J) (PeriodBoundConeSystems.up (pjR (𝓞 K) fun z => z.2 ∈ P.boundary j)) ⊥

def image (j : ℕ) : W.L.T (κ.mul F.J) j := W.L.mp (PeriodBoundConeSystems.up (P.matrix j)) (P.copies U j)

def kernel (j : ℕ) : W.L.T (ι.mul F.J) j := P.copies U j ⊓ cmT m.ms (PeriodBoundConeSystems.up (P.matrix j)) ⊥

theorem e_copies (j : ℕ) : m.e (P.copies U j) =
    (Sub.pi fun _ : F.J.ι j => m.e (U j)) ⊓ vanishingOnSubmodule _ fun z : ι.ι j × F.J.ι j => z.2 ∈ P.boundary j :=
  (m.e.map_inf _ _).trans <| congrArg₂ _ (m.ms.embed_copies_one_eq_pi (ν := F.J) (U j)) <|
    (equiv_levelComap_eq_comap m.ms _ _).trans (congrArg₂ _ (Ww.coordinateProjection_map _ _) m.e.map_bot)

theorem e_kernel (j : ℕ) :
    m.e (P.kernel U j) = m.e (P.copies U j) ⊓ Sub.comap (PeriodBoundConeSystems.up (P.matrix j)) ⊥ :=
  (m.e.map_inf _ _).trans (congrArg _ ((equiv_levelComap_eq_comap m.ms _ _).trans (congrArg _ m.e.map_bot)))

theorem eventually_evalSub (i : Bool) : ∀ᶠ j in (b.U : Filter ℕ), ∀ x ≤ P.copies U j,
    evalSub (F.basis i j) (w.D.r j _ (m.e x)) ≤ w.D.r j _ (m.e (U j)) ∧
    evalSub (F.basis i j) ((w.D.r j _ (m.e x)).map ((P.matrix j).map (o.ρ₀ j)) : (w.S.M j).Sub _) =
      (evalSub (F.basis i j) (w.D.r j _ (m.e x))).map (P.denominator j • t i j) := by
  filter_upwards [P.mul_basis] with j h x hx
  obtain ⟨h₁, h₂⟩ := le_inf_iff.1 ((m.e.monotone hx).trans_eq (P.e_copies U j))
  have h₃ := red_ker (j := j) F.wf (pjR (𝓞 K) fun z : ι.ι j × F.J.ι j => z.2 ∈ P.boundary j)
  rw [PeriodBoundConeSystems.up, Ww.coordinateProjection_map, Ww.coordinateProjection_map] at h₃
  exact ⟨(Sub.map_mono _ (((w.D.r j _).monotone h₁).trans (red_pi F.wf _))).trans (evalSub_pi _ _),
    evalSub_map (bd := P.boundary j) (h i) (((w.D.r j _).monotone h₂).trans h₃)⟩

theorem rel_image (U' : ∀ j, W.L.T ι j) :
    rel ((W.L.U _).cls (P.image U)) ((W.L.U _).cls (P.image U')) ≤
      P.C * rel ((W.L.U ι).cls U) ((W.L.U ι).cls U') := by
  refine (rel_cls (S := m.ms) (card_mul_le F.J P.card_le) (fun j => PeriodBoundConeSystems.up (P.matrix j))
    (P.copies U) (P.copies U')).trans (mul_le_mul_of_nonneg_left ?_ P.C_pos.le)
  refine le_of_tendsto_of_tendsto' ((W.L.U _).tendsto_rel _ _) ((W.L.U ι).tendsto_rel _ _)
    fun j => (rel_inf2 _ _ _ _).trans ?_
  rw [rel_of_le le_rfl, add_zero]
  exact rel_map_le (OrderHom.monotone _) (LengthPreservingMonotoneMap.hv _) _ _

theorem rel_redImage (U' : ∀ j, W.L.T ι j) (i : Bool) :
    rel (redImage w (t i) U) (redImage w (t i) U') ≤
      P.C * rel ((W.L.U ι).cls U) ((W.L.U ι).cls U') :=
  (rel_cls P.card_le _ _ _).trans <| mul_le_mul_of_nonneg_left
    (le_of_tendsto_of_tendsto' ((w.S.U _).tendsto_rel _ _) ((W.L.U ι).tendsto_rel _ _)
      fun _ => rel_map_le (OrderHom.monotone _) (LengthPreservingMonotoneMap.hv _) _ _) P.C_pos.le

variable {U}

theorem isLow_copies (h : IsLow F.H U) : IsLow F.H (P.copies U) :=
  (h.map (F.laws.low_copy₂ F.H ι F.J) fun _ => 1).inf_ker (κ := ι.mul F.J) m F.bud
    (fun j => pjR (𝓞 K) fun z => z.2 ∈ P.boundary j)
    (.of_forall fun _ => ⟨(one_mul _).ge, hs_ite (fun _ _ => @ite_eq_or_eq _ _ (_) _ _) _⟩)

theorem isLow_image (h : IsLow F.H U) : IsLow F.H (P.image U) :=
  (P.isLow_copies h).map (low_image_of_card_le (W := W) P.matrix 1 F.bud (card_mul_le F.J P.card_le) P.house)
    fun _ => ()

theorem isLow_kernel (h : IsLow F.H U) : IsLow F.H (P.kernel U) :=
  (P.isLow_copies h).inf_ker m F.bud P.matrix ((card_mul_le F.J P.le_card).and P.house)

theorem evaluation_image_le_redImage (h : IsLow F.H U) (i : Bool) :
    (F.ev κ).cv i (P.image U) ≤ redImage w (t i) U := by
  obtain ⟨D, low⟩ := P.isLow_copies h
  refine NearJoinPreservingMaps.cls_le _ fun ε hε => ?_
  filter_upwards [low, P.eventually_evalSub U i, fine_map F.wf F.bud
    (fun j => mul_nonneg (zero_le_one.trans (F.one_le j)) (F.J.pos j).le) F.fine P.matrix P.C_pos
    (card_mul_le F.J P.card_le) P.house D hε] with j low ev fine
  refine (F.ev κ).wt_le (F.rel_evalRed_le (fine _ low) ?_) hε
  rw [UltrafilterModuleSystem.e_mp, UltrafilterModuleSystem.e_mp, e_red, e_red]
  exact (ev _ le_rfl).2.trans_le ((sub_map_smul_le _ _ _).trans (Sub.map_mono _ (ev _ le_rfl).1))

theorem val_redImage_le (h : IsLow F.H U) (i : Bool) :
    val (redImage w (t i) U) ≤ val ((W.L.U _).cls (P.image U)) := by
  obtain ⟨D, low⟩ := P.isLow_kernel h
  have hC := P.C_pos
  refine le_of_forall_pos_le_add fun ε' hε' => ?_
  obtain ⟨ε, hε, rfl⟩ : ∃ ε, 0 < ε ∧ ε' = (2 * P.C + 1) * ε :=
    ⟨ε' / (2 * P.C + 1), by positivity, by field_simp⟩
  refine le_of_tendsto_of_tendsto ((w.S.U κ).tendsto_val _) (((W.L.U _).tendsto_val _).add_const _) ?_
  filter_upwards [low, P.eventually_evalSub U i, F.length i ι D ε hε, P.small ε hε, P.card_le]
    with j low ev len ⟨bd, hO, unit⟩ hcard
  obtain ⟨e₁, e₂⟩ := ev (P.kernel U j) inf_le_left
  have h₁ := window_lemma2 (w.S.mass j) e₁ <| e₂.ge.trans <| (Sub.map_mono _ <| Sub.map_le_iff.2 <|
    ((w.D.r j _).monotone ((P.e_kernel U j).trans_le inf_le_right)).trans
      (red_ker F.wf _)).trans_eq (Sub.map_bot _)
  have h₂ := unit.one_sub_mul_card_le_rank_of_nearlyUnit (w := w) hO (κ.ι j)
  have h₃ := window_lemma1 (m.mo j).mass (P.boundary j) (m.e (U j))
  have h₄ := (F.ev ι).wt_le (len _ low) hε
  rw [w.D.preserves_length] at h₁
  rw [← e_copies, length_eq_map_add_ker (PeriodBoundConeSystems.up (P.matrix j)) (m.e (P.copies U j)), ← e_kernel] at h₃
  rw [m.val_e, UltrafilterModuleSystem.val_e, e_evalRed, card_prod, Nat.cast_mul] at h₄
  rw [m.val_e, UltrafilterModuleSystem.val_e, UltrafilterModuleSystem.e_mp, e_red, image, m.e_mp, card_prod, Nat.cast_mul]
  exact length_le_of_rank_nullity (ι.pos j) (κ.pos j) (F.J.pos j) hε.le hcard bd h₁ h₂ h₃ h₄

theorem tt_image (h : (W.L.U ι).cls U ∈ ValLat.cl ((W.g F.H ι).K (W.L.U ι) : Set (W.L.N ι))) :
    (F.ev κ).JointLawSecondRelation ((W.L.U _).cls (P.image U)) fun i => redImage w (t i) U := by
  have near : ∀ ε > 0, ∃ U', IsLow F.H U' ∧ P.C * rel ((W.L.U ι).cls U) ((W.L.U ι).cls U') ≤ ε ∧
      P.C * rel ((W.L.U ι).cls U') ((W.L.U ι).cls U) ≤ ε := fun ε hε => by
    obtain ⟨_, ⟨U', D, rfl, low⟩, k⟩ := h _ (div_pos hε P.C_pos)
    rw [d1_eq] at k
    refine ⟨U', ⟨D, low⟩, ?_, ?_⟩ <;> rw [← le_div_iff₀' P.C_pos] <;>
      linarith [rel_nonneg ((W.L.U ι).cls U) ((W.L.U ι).cls U'),
        rel_nonneg ((W.L.U ι).cls U') ((W.L.U ι).cls U)]
  refine ⟨fun ε hε => ?_, .of_forall fun i => le_of_forall_pos_le_add fun ε hε => ?_⟩
  · obtain ⟨U', low, h₁, h₂⟩ := near ε hε
    exact ⟨P.image U', P.isLow_image low, (P.rel_image U U').trans h₁, .of_forall fun i =>
      (rel_mono_left (P.evaluation_image_le_redImage low i) _).trans ((P.rel_redImage U' U i).trans h₂)⟩
  · obtain ⟨U', low, h₁, h₂⟩ := near _ (half_pos hε)
    change val (redImage w (t i) U) ≤ val ((W.L.U _).cls (P.image U)) + ε
    linarith [P.val_redImage_le low i, P.rel_image U' U, P.rel_redImage U U' i,
      val_le_rel (redImage w (t i) U) (redImage w (t i) U'),
      val_le_rel ((W.L.U _).cls (P.image U')) ((W.L.U _).cls (P.image U))]

include P in
theorem related {u} (hu : u ∈ W.K F.H ι) (y : Bool → w.S.X κ)
    (hy : ∀ i, Img w.S (t i) (w.D.red u) (y i)) : F.Related (y false) (y true) := by
  choose s hs using fun c => (W.L.U ι).surj (u.step c)
  have step : ∀ c i, (y i).step c = redImage w (t i) (s c) := fun c i =>
    step_of_img P.C_pos P.card_le (hy i)
      ((ultraproductMap_class (m.ms.U ι) _ (w.D.v ι) (s c)).symm.trans (congrArg _ (hs c)))
  have tt : ∀ c, (F.ev κ).JointLawSecondRelation ((W.L.U _).cls (P.image (s c))) fun i => (y i).step c := fun c => by
    simp only [step]
    exact P.tt_image (Set.mem_of_eq_of_mem (hs c) (hu c))
  obtain ⟨x, hx⟩ := fil_ex (u := y true) (s := fun c => (W.L.U _).cls (P.image (s c)))
    ((F.ev κ).mass true)
    (fun c c' l => le_rel ((P.rel_image _ _).trans (by rw [hs, hs, rel_of_le (u.anti l), mul_zero])))
    fun c => Eq.symm ((tt c).eq true)
  exact ⟨x, y, fun c => hx ▸ tt c, rfl, rfl⟩

end Presents

end MainClauses.AnabelianReciprocity.ProP.Bound.Window
