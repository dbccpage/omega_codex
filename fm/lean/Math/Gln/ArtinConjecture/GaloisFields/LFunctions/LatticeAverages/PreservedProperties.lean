import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.InertMean
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.EpsilonMonomial
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.IwasawaDecomposition
set_option autoImplicit false
set_option linter.unusedSectionVars false
attribute [-instance] AutomorphicRepresentationsGL.matrixMeasurableSpace SymplecticTransfer.fvMeas
open MeasureTheory Matrix Filter ArtinGalois.EllipticWhittakerLocal
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.a5x_avg

local instance bK (x : LocalCorrespondence.LF) : BorelSpace x.K := ⟨rfl⟩

variable {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {n r : ℕ}

abbrev mu (r : ℕ) : Measure (Fin r → x.K) := Measure.pi fun _ => D.dx

abbrev box (x : LocalCorrespondence.LF) (r : ℕ) (l : ℕ) : Set (Fin r → x.K) := {z | ∀ i, ‖z i‖ ≤ (x.q : ℝ) ^ l}

theorem box_compact (l : ℕ) : IsCompact (box x r l) := by
  have : box x r l = Set.univ.pi fun _ => Metric.closedBall 0 ((x.q : ℝ) ^ l) := by
    ext z; simp [box, Set.mem_pi]
  rw [this]; exact isCompact_univ_pi fun _ => isCompact_closedBall _ _

theorem box_fin (l : ℕ) : mu D r (box x r l) < ⊤ := by
  have := D.haar
  exact (box_compact l).measure_lt_top

theorem nCol_cont (n r j : ℕ) : Continuous fun z : Fin r → x.K => upperUnipotentColumn (x := x) n r j z := by
  refine continuous_matrix fun i c => ?_
  simp only [upperUnipotentColumn, of_apply]
  split_ifs <;> fun_prop

theorem nCol_zero (n r j : ℕ) : upperUnipotentColumn (x := x) n r j 0 = 1 := by
  ext i c
  simp only [upperUnipotentColumn, of_apply, one_apply]
  split_ifs <;> simp

theorem nCol_mul (n r j : ℕ) (h : r ≤ j) (z w : Fin r → x.K) :
    upperUnipotentColumn (x := x) n r j z * upperUnipotentColumn n r j w = upperUnipotentColumn n r j (z + w) := by
  ext i c
  simp only [Matrix.mul_apply]
  by_cases hc : c.val = j
  · by_cases hi : i.val < r
    · have hic : i ≠ c := fun e => by subst e; omega
      rw [Finset.sum_eq_add i c hic]
      · simp [upperUnipotentColumn, hc, hi, hic, add_comm]
      · rintro k - ⟨hk, hk'⟩
        have : k.val ≠ j := fun e => hk' (Fin.ext (e.trans hc.symm))
        simp [upperUnipotentColumn, hk.symm, this]
      all_goals simp
    · rw [Finset.sum_eq_single i]
      · simp [upperUnipotentColumn, hi]
      · intro k _ hk
        simp [upperUnipotentColumn, hk.symm, hi]
      · simp
  · rw [Finset.sum_eq_single c]
    · simp [upperUnipotentColumn, hc]
    · intro k _ hk
      simp [upperUnipotentColumn, hk, hc]
    · simp

def nG (n r j : ℕ) (h : r ≤ j) (z : Fin r → x.K) : x.G n where
  val := upperUnipotentColumn n r j z
  inv := upperUnipotentColumn n r j (-z)
  val_inv := by rw [nCol_mul n r j h, add_neg_cancel, nCol_zero]
  inv_val := by rw [nCol_mul n r j h, neg_add_cancel, nCol_zero]

theorem ev_unit (W : x.G n → ℂ) (g : x.G n) : LocalCorrespondence.ev W g.val = W g := by
  unfold LocalCorrespondence.ev
  rw [dif_pos g.det_ne_zero]
  congr 1
  exact Units.ext rfl

def T (n r j : ℕ) (h : r ≤ j) (l : ℕ) (w : (Fin r → x.K) → ℂ) (W : x.G n → ℂ) (g : x.G n) : ℂ :=
  ∫ z in box x r l, w z * W (g * nG n r j h z) ∂mu D r

def Good {Ω : Type} [MeasurableSpace Ω] (W : Ω → x.G n → ℂ) : Prop :=
  GaugeW D W ∧ LeftPsi D.ψ W ∧ LevelW W ∧ ∀ g, Measurable fun o => W o g

variable {D} {j : ℕ} {h : r ≤ j} {l : ℕ} {w : (Fin r → x.K) → ℂ}

theorem gauge (G : UniformGaugeCompactTranslate) {Ω : Type} {W : Ω → x.G n → ℂ} (hg : GaugeW D W) (hp : LeftPsi D.ψ W)
    (hw : ∀ z, ‖w z‖ ≤ 1) : GaugeW D fun o => T D n r j h l w (W o) := by
  have k1 : IsCompact ((fun a : x.G n => a.val) '' (nG n r j h '' box x r l)) := by
    rw [Set.image_image]; exact (box_compact l).image (nCol_cont n r j)
  have k2 : IsCompact ((fun a : x.G n => (a⁻¹).val) '' (nG n r j h '' box x r l)) := by
    rw [Set.image_image]; exact (box_compact l).image ((nCol_cont n r j).comp continuous_neg)
  obtain ⟨c, C, A, hA, hb⟩ := G x D n Ω W hg hp _ k1 k2
  refine ⟨c, C * (mu D r).real (box x r l), A, hA, fun o μ k => ?_⟩
  set M := diagonal (fun i => (D.ϖ ^ μ i).val) * k.1.val
  by_cases hM : M.det ≠ 0
  · have e : ∀ V : x.G n → ℂ, LocalCorrespondence.ev V M = V (GeneralLinearGroup.mkOfDetNeZero M hM) := fun V => dif_pos hM
    set g := GeneralLinearGroup.mkOfDetNeZero M hM
    constructor
    · intro hne
      by_cases hz : ∃ z ∈ box x r l, W o (g * nG n r j h z) ≠ 0
      · obtain ⟨z, hzS, hz⟩ := hz
        exact (hb (o, ⟨_, z, hzS, rfl⟩) μ k).1 (by rw [e]; exact hz)
      · push_neg at hz
        refine absurd ?_ hne
        rw [e]
        refine setIntegral_eq_zero_of_forall_eq_zero fun z hzS => ?_
        rw [hz z hzS, mul_zero]
    · rw [e]
      refine (norm_setIntegral_le_of_norm_le_const (box_fin D l) (C := C * A ^ ∑ i, (μ i).natAbs) ?_).trans_eq (by ring)
      intro z hzS
      rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (hw z)).trans ?_
      have := (hb (o, ⟨_, z, hzS, rfl⟩) μ k).2
      rwa [e] at this
  · have e : ∀ V : x.G n → ℂ, LocalCorrespondence.ev V M = 0 := fun V => dif_neg hM
    refine ⟨fun hne => absurd (e _) hne, ?_⟩
    rw [e, norm_zero]
    have := (hb (o, ⟨_, 0, by intro i; simp, rfl⟩) μ k).2
    rw [e, norm_zero] at this
    calc (0 : ℝ) ≤ (C * A ^ ∑ i, (μ i).natAbs) * (mu D r).real (box x r l) := mul_nonneg this measureReal_nonneg
      _ = _ := by ring

theorem left {Ω : Type} {W : Ω → x.G n → ℂ} (hp : LeftPsi D.ψ W) :
    LeftPsi D.ψ fun o => T D n r j h l w (W o) := by
  intro o u g h1 h2
  simp only [T]
  rw [← integral_const_mul]
  congr 1
  funext z
  rw [mul_assoc u, hp o u (g * nG n r j h z) h1 h2]
  ring

theorem level {Ω : Type} {W : Ω → x.G n → ℂ} (hl : LevelW W) :
    LevelW fun o => T D n r j h l w (W o) := by
  obtain ⟨V, hV, hW⟩ := hl
  have hc : Continuous fun p : Matrix (Fin n) (Fin n) x.K × (Fin r → x.K) =>
      upperUnipotentColumn (x := x) n r j (-p.2) * p.1 * upperUnipotentColumn n r j p.2 :=
    ((((nCol_cont n r j).comp continuous_neg).comp continuous_snd).matrix_mul continuous_fst).matrix_mul
      ((nCol_cont n r j).comp continuous_snd)
  have ev1 : ∀ᶠ a in 𝓝 (1 : Matrix (Fin n) (Fin n) x.K), ∀ z ∈ box x r l,
      upperUnipotentColumn (x := x) n r j (-z) * a * upperUnipotentColumn n r j z ∈ V := by
    refine (box_compact l).eventually_forall_of_forall_eventually fun z _ => ?_
    refine hc.continuousAt.preimage_mem_nhds ?_
    simpa [nCol_mul n r j h, nCol_zero] using hV
  refine ⟨_, ev1, fun o g a ha => ?_⟩
  refine setIntegral_congr_fun (box_compact l).measurableSet fun z hz => ?_
  have : g * a * nG n r j h z = g * nG n r j h z * ((nG n r j h z)⁻¹ * a * nG n r j h z) := by group
  rw [this, hW o _ _ (ha z hz)]

theorem meas {Ω : Type} [MeasurableSpace Ω] {W : Ω → x.G n → ℂ} (hl : LevelW W)
    (hm : ∀ g, Measurable fun o => W o g) (hw : Continuous w) (g : x.G n) :
    Measurable fun o => T D n r j h l w (W o) g := by
  obtain ⟨V, hV, hW⟩ := hl
  have hloc : ∀ z₀ : Fin r → x.K, ∃ U, IsOpen U ∧ z₀ ∈ U ∧
      ∀ z ∈ U, ∀ o, W o (g * nG n r j h z) = W o (g * nG n r j h z₀) := by
    intro z₀
    have hc : Continuous fun z => upperUnipotentColumn (x := x) n r j (z - z₀) :=
      (nCol_cont n r j).comp (continuous_id.sub continuous_const)
    obtain ⟨U, hU, hUo, hU0⟩ := mem_nhds_iff.1
      (hc.continuousAt.preimage_mem_nhds (x := z₀) (t := V) (by simpa [nCol_zero] using hV))
    refine ⟨U, hUo, hU0, fun z hz o => ?_⟩
    have : nG (x := x) n r j h z = nG n r j h z₀ * nG n r j h (z - z₀) := by
      refine Units.ext ?_
      show upperUnipotentColumn n r j z = upperUnipotentColumn n r j z₀ * upperUnipotentColumn n r j (z - z₀)
      rw [nCol_mul n r j h, add_sub_cancel]
    rw [this, ← mul_assoc]
    exact hW o _ _ (hU hz)
  choose U hUo hU0 hUe using hloc
  obtain ⟨t, ht⟩ := (box_compact (x := x) (r := r) l).elim_finite_subcover U hUo
    fun z _ => Set.mem_iUnion.2 ⟨z, hU0 z⟩
  suffices H : ∀ s : Finset (Fin r → x.K), ∀ A : Set (Fin r → x.K), MeasurableSet A → A ⊆ box x r l →
      (A ⊆ ⋃ i ∈ s, U i) → (Measurable fun o => ∫ z in A, w z * W o (g * nG n r j h z) ∂mu D r) ∧
        ∀ o, IntegrableOn (fun z => w z * W o (g * nG n r j h z)) A (mu D r) from
    (H t _ (box_compact l).measurableSet subset_rfl ht).1
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro A _ _ hA
    obtain rfl : A = ∅ := Set.subset_eq_empty (by simpa using hA) rfl
    simp
  | @insert a s _ ih =>
    intro A hA hAS hsub
    have hma := (hUo a).measurableSet
    obtain ⟨i1, i2⟩ := ih (A \ U a) (hA.diff hma) (Set.diff_subset.trans hAS) fun z hz => by
      simpa [hz.2] using hsub hz.1
    have e : ∀ o, Set.EqOn (fun z => w z * W o (g * nG n r j h z))
        (fun z => w z * W o (g * nG n r j h a)) (A ∩ U a) := fun o z hz => by simp only [hUe a z hz.2 o]
    have hi : ∀ o, IntegrableOn (fun z => w z * W o (g * nG n r j h z)) (A ∩ U a) (mu D r) := fun o => by
      have := D.haar
      refine IntegrableOn.congr_fun ?_ (e o).symm (hA.inter hma)
      exact ((hw.mul continuous_const).continuousOn.integrableOn_compact (box_compact l)).mono_set
        (Set.inter_subset_left.trans hAS)
    refine ⟨?_, fun o => ?_⟩
    · have : (fun o => ∫ z in A, w z * W o (g * nG n r j h z) ∂mu D r) = fun o =>
          (∫ z in A ∩ U a, w z ∂mu D r) * W o (g * nG n r j h a) +
            ∫ z in A \ U a, w z * W o (g * nG n r j h z) ∂mu D r := by
        funext o
        rw [← integral_mul_const, ← setIntegral_congr_fun (hA.inter hma) (e o),
          ← setIntegral_union Set.disjoint_sdiff_inter.symm (hA.diff hma) (hi o) (i2 o), Set.inter_union_diff]
      rw [this]
      exact ((hm _).const_mul _).add i1
    · simpa [Set.inter_union_diff] using (hi o).union (i2 o)

theorem good (G : UniformGaugeCompactTranslate) {Ω : Type} [MeasurableSpace Ω] {W : Ω → x.G n → ℂ} (H : Good D W)
    (hc : Continuous w) (hw : ∀ z, ‖w z‖ ≤ 1) : Good D fun o => T D n r j h l w (W o) :=
  ⟨gauge G H.1 H.2.1 hw, left H.2.1, level H.2.2.1, meas H.2.2.1 H.2.2.2 hc⟩

theorem good_col (G : UniformGaugeCompactTranslate) {Ω : Type} [MeasurableSpace Ω] {W : Ω → x.G n → ℂ} (H : Good D W)
    (c : ℕ) (hrc : r ≤ c) (l : ℕ) : Good D fun o => columnAverage D n r c l (W o) := by
  have := good (h := hrc) (l := l) (w := fun _ => 1) G H continuous_const (by simp)
  convert this using 1
  funext o g
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [one_mul]
  exact ev_unit (W o) (g * nG n r c hrc z)

theorem good_flat (G : UniformGaugeCompactTranslate) {Ω : Type} [MeasurableSpace Ω] {W : Ω → x.G n → ℂ} (H : Good D W)
    (r' L : ℕ) : Good D fun o => twistedColumnAverage D n r' L (W o) := by
  have := good (r := r' + 1) (j := r' + 1) (h := le_rfl) (l := L)
    (w := fun z => (D.ψ (-(z (Fin.last r'))) : ℂ)) G H
    (continuous_subtype_val.comp (D.cont.comp (continuous_apply _).neg)) (fun z => (Circle.norm_coe _).le)
  convert this using 1
  funext o g
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  show _ * LocalCorrespondence.ev (W o) (g * nG n (r' + 1) (r' + 1) le_rfl z).val = _
  rw [ev_unit]

theorem good_nat (G : UniformGaugeCompactTranslate) {Ω : Type} [MeasurableSpace Ω] (r : ℕ) (lv : ℕ → ℕ) :
    ∀ (L : List ℕ) (W : Ω → x.G n → ℂ), Good D W →
      Good D fun o => L.foldl (fun Ψ i => columnAverage D n r (r + 1 + i) (lv i) Ψ) (W o)
  | [], _, H => H
  | a :: L, W, H => good_nat G r lv L _ (good_col G H (r + 1 + a) (by omega) (lv a))

end ArtinGaloisProofs.a5x_avg

theorem ArtinGalois.EllipticWhittakerLocal.x4avg_holds : ArtinGalois.EllipticWhittakerLocal.MeanAverageOfUniformGauge := by
  unfold ArtinGalois.EllipticWhittakerLocal.MeanAverageOfUniformGauge
  intro G x D n r' _ Ω _ W h1 h2 h3 h4 L lv
  exact ArtinGaloisProofs.a5x_avg.good_nat G (r' + 1) lv _ _ (ArtinGaloisProofs.a5x_avg.good_flat G ⟨h1, h2, h3, h4⟩ r' L)
