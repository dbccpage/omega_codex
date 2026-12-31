import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.SplitMean
import Gln.ArtinConjecture.GaloisFields.LFunctions.LatticeAverages.PreservedProperties
set_option autoImplicit false
set_option linter.unusedSectionVars false
attribute [-instance] AutomorphicRepresentationsGL.matrixMeasurableSpace SymplecticTransfer.fvMeas
open MeasureTheory Matrix Filter ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.a5x_avg
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.SplitMeanBound

local instance bK (x : LocalCorrespondence.LF) : BorelSpace x.K := ⟨rfl⟩

variable {x : LocalCorrespondence.LF} {D : LocalCorrespondence.Ms x} {n : ℕ} {Ω : Type} [MeasurableSpace Ω] {W : Ω → x.G n → ℂ}

theorem bd (G : UniformGaugeCompactTranslate) (H : Good D W) (r j : ℕ) (h : r ≤ j) (l : ℕ) (g : x.G n) :
    ∃ C : ℝ, ∀ o, ∀ z ∈ box x r l, ‖W o (g * nG n r j h z)‖ ≤ C := by
  have k1 : IsCompact ((fun a : x.G n => a.val) '' ((fun z => g * nG n r j h z) '' box x r l)) := by
    rw [Set.image_image]; exact (box_compact l).image (continuous_const.matrix_mul (nCol_cont n r j))
  have k2 : IsCompact ((fun a : x.G n => (a⁻¹).val) '' ((fun z => g * nG n r j h z) '' box x r l)) := by
    rw [Set.image_image]
    have hc : Continuous fun z : Fin r → x.K => upperUnipotentColumn (x := x) n r j (-z) * (g⁻¹).val :=
      ((nCol_cont n r j).comp continuous_neg).matrix_mul continuous_const
    refine (box_compact l).image ?_
    simpa [nG] using hc
  obtain ⟨c, C, A, hA, hb⟩ := G x D n Ω W H.1 H.2.1 _ k1 k2
  refine ⟨C, fun o z hz => ?_⟩
  have := (hb (o, ⟨_, z, hz, rfl⟩) 0 1).2
  have e : diagonal (fun i : Fin n => (D.ϖ ^ (0 : Fin n → ℤ) i).val) *
      ((1 : RamanujanSelberg.KO x.v n) : x.G n).val = (1 : x.G n).val := by simp
  rw [e, ev_unit] at this
  simpa using this

theorem bd1 (G : UniformGaugeCompactTranslate) (H : Good D W) (g : x.G n) : ∃ C : ℝ, ∀ o, ‖W o g‖ ≤ C := by
  obtain ⟨C, hC⟩ := bd G H 0 0 le_rfl 0 g
  refine ⟨C, fun o => ?_⟩
  have := hC o 0 (by intro i; exact i.elim0)
  have e : nG (x := x) n 0 0 le_rfl 0 = 1 := Units.ext (nCol_zero n 0 0)
  rwa [e, mul_one] at this

theorem cont (hl : LevelW W) (r j : ℕ) (h : r ≤ j) (g : x.G n) (o : Ω) :
    Continuous fun z => W o (g * nG n r j h z) := by
  obtain ⟨V, hV, hW⟩ := hl
  refine (IsLocallyConstant.iff_eventually_eq _).2 (fun z₀ => ?_) |>.continuous
  have hc : Continuous fun z => upperUnipotentColumn (x := x) n r j (z - z₀) :=
    (nCol_cont n r j).comp (continuous_id.sub continuous_const)
  have ev0 := hc.continuousAt.preimage_mem_nhds (x := z₀) (t := V) (by simpa [nCol_zero] using hV)
  filter_upwards [ev0] with z hz
  have e : nG (x := x) n r j h z = nG n r j h z₀ * nG n r j h (z - z₀) := by
    refine Units.ext ?_
    show upperUnipotentColumn n r j z = upperUnipotentColumn n r j z₀ * upperUnipotentColumn n r j (z - z₀)
    rw [nCol_mul n r j h, add_sub_cancel]
  rw [e, ← mul_assoc]
  exact hW o _ _ hz

theorem swap (G : UniformGaugeCompactTranslate) (H : Good D W) (μ : Measure Ω) [IsFiniteMeasure μ] (c : Ω → ℂ)
    (hc : AEStronglyMeasurable c μ) (hcb : ∃ B : ℝ, ∀ o, ‖c o‖ ≤ B) (r j : ℕ) (h : r ≤ j) (l : ℕ)
    (w : (Fin r → x.K) → ℂ) (hw : Continuous w) (hw1 : ∀ z, ‖w z‖ ≤ 1) (g : x.G n) :
    T D n r j h l w (fun g => ∫ o, c o * W o g ∂μ) g = ∫ o, c o * T D n r j h l w (W o) g ∂μ := by
  obtain ⟨C, hC⟩ := bd G H r j h l g
  obtain ⟨B, hB⟩ := hcb
  have := D.haar
  have : IsFiniteMeasure ((mu D r).restrict (box x r l)) := isFiniteMeasure_restrict.2 (box_fin D l).ne
  have hsm : StronglyMeasurable (Function.uncurry fun (z : Fin r → x.K) (o : Ω) => W o (g * nG n r j h z)) :=
    stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable (fun o => cont H.2.2.1 r j h g o)
      fun z => (H.2.2.2 _).stronglyMeasurable
  have hi : Integrable (Function.uncurry fun (z : Fin r → x.K) (o : Ω) => w z * (c o * W o (g * nG n r j h z)))
      (((mu D r).restrict (box x r l)).prod μ) := by
    refine Integrable.of_bound ?_ (B * C) ?_
    · exact ((hw.stronglyMeasurable.comp_measurable measurable_fst).aestronglyMeasurable).mul
        (hc.comp_snd.mul hsm.aestronglyMeasurable)
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae
        (ae_restrict_mem (μ := mu D r) (box_compact l).measurableSet)] with p hp
      simp only [Function.uncurry, norm_mul]
      refine (mul_le_of_le_one_left (by positivity) (hw1 _)).trans ?_
      exact mul_le_mul (hB _) (hC _ _ hp) (norm_nonneg _) ((norm_nonneg _).trans (hB p.2))
  simp only [T, ← integral_const_mul]
  rw [integral_integral_swap hi]
  refine integral_congr_ae (ae_of_all _ fun o => ?_)
  simp only [mul_left_comm]

theorem colW_eq_average (r c : ℕ) (h : r ≤ c) (l : ℕ) (V : x.G n → ℂ) :
    columnAverage D n r c l V = fun g => T D n r c h l (fun _ => 1) V g := by
  funext g
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [one_mul]
  exact ev_unit V (g * nG n r c h z)

theorem flatW_eq_average (r' L : ℕ) (V : x.G n → ℂ) :
    twistedColumnAverage D n r' L V = fun g => T D n (r' + 1) (r' + 1) le_rfl L
      (fun z => (D.ψ (-(z (Fin.last r'))) : ℂ)) V g := by
  funext g
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  show _ * LocalCorrespondence.ev V (g * nG n (r' + 1) (r' + 1) le_rfl z).val = _
  rw [ev_unit]

theorem fold (G : UniformGaugeCompactTranslate) (μ : Measure Ω) [IsFiniteMeasure μ] (c : Ω → ℂ)
    (hc : AEStronglyMeasurable c μ) (hcb : ∃ B : ℝ, ∀ o, ‖c o‖ ≤ B) (r : ℕ) (lv : ℕ → ℕ) :
    ∀ (L : List ℕ) (W : Ω → x.G n → ℂ), Good D W →
      L.foldl (fun Ψ i => columnAverage D n r (r + 1 + i) (lv i) Ψ) (fun g => ∫ o, c o * W o g ∂μ) =
        fun g => ∫ o, c o * L.foldl (fun Ψ i => columnAverage D n r (r + 1 + i) (lv i) Ψ) (W o) g ∂μ
  | [], _, _ => rfl
  | a :: L, W, H => by
    simp only [List.foldl_cons]
    have e : columnAverage D n r (r + 1 + a) (lv a) (fun g => ∫ o, c o * W o g ∂μ) =
        fun g => ∫ o, c o * columnAverage D n r (r + 1 + a) (lv a) (W o) g ∂μ := by
      funext g
      simp only [colW_eq_average r (r + 1 + a) (by omega : r ≤ r + 1 + a)]
      exact swap G H μ c hc hcb _ _ _ _ _ continuous_const (by simp) g
    rw [e]
    exact fold G μ c hc hcb r lv L _ (good_col G H _ (by omega) _)

abbrev op (D : LocalCorrespondence.Ms x) (n r' L : ℕ) (lv : ℕ → ℕ) (V : x.G n → ℂ) : x.G n → ℂ :=
  iteratedColumnAverage D n (r' + 1) lv (twistedColumnAverage D n r' L V)

theorem good_op (G : UniformGaugeCompactTranslate) (H : Good D W) (r' L : ℕ) (lv : ℕ → ℕ) :
    Good D fun o => op D n r' L lv (W o) :=
  good_nat G (r' + 1) lv _ _ (good_flat G H r' L)

theorem op_mean (G : UniformGaugeCompactTranslate) (H : Good D W) (μ : Measure Ω) [IsFiniteMeasure μ] (c : Ω → ℂ)
    (hc : AEStronglyMeasurable c μ) (hcb : ∃ B : ℝ, ∀ o, ‖c o‖ ≤ B) (r' L : ℕ) (lv : ℕ → ℕ) (g : x.G n) :
    op D n r' L lv (fun g => ∫ o, c o * W o g ∂μ) g = ∫ o, c o * op D n r' L lv (W o) g ∂μ := by
  have e : twistedColumnAverage D n r' L (fun g => ∫ o, c o * W o g ∂μ) = fun g => ∫ o, c o * twistedColumnAverage D n r' L (W o) g ∂μ := by
    funext g
    simp only [flatW_eq_average r' L]
    exact swap G H μ c hc hcb _ _ _ _ _ (continuous_subtype_val.comp (D.cont.comp (continuous_apply _).neg))
      (fun z => (Circle.norm_coe _).le) g
  unfold op iteratedColumnAverage
  rw [e, fold G μ c hc hcb (r' + 1) lv _ _ (good_flat G H r' L)]

theorem leftPsi_of_forall_mem_whittaker {ψ : AddChar x.K Circle} {σ : Ω → LocalCorrespondence.Irr x n} (h : ∀ o, W o ∈ (σ o).Wh ψ) :
    LeftPsi ψ W := by
  intro o u g h1 h2
  obtain ⟨Λ, a, hΛ, e⟩ := h o
  simp only [e, map_mul, Module.End.mul_apply]
  exact hΛ u h1 h2 _

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

theorem main (Gt : UniformGaugeCompactTranslate) : SplitMeanCommutesAverage (F := F) (k := k) := by
  intro G m r' _ Q Φ E g1 g2 L lv a₁ a₂
  obtain ⟨V, hV, hl⟩ := E.level
  have m1 : ∀ g, Measurable fun o => E.W₁ o g := fun g => by simpa [(E.one _).2] using E.meas g 1
  have m2 : ∀ g, Measurable fun o => E.W₂ o g := fun g => by simpa [(E.one _).1] using E.meas 1 g
  let D' : LocalCorrespondence.Ms Q.x := { Q.Dm with ϖ := Q.D.ϖ, unif := Q.D.unif }
  have H1 : Good Q.D E.W₁ := ⟨g1, leftPsi_of_forall_mem_whittaker fun o => (E.wh o).1,
    ⟨V, hV, fun o g h hh => (hl o g h hh).1⟩, m1⟩
  have H2 : Good D' E.W₂ := ⟨g2, by
      show LeftPsi Q.Dm.ψ E.W₂
      rw [Q.hDm.1]
      exact leftPsi_of_forall_mem_whittaker fun o => (E.wh o).2,
    ⟨V, hV, fun o g h hh => (hl o g h hh).2.1⟩, m2⟩
  have := E.prob
  have hf : AEStronglyMeasurable E.f E.μ := by
    simpa [(E.one _).1, (E.one _).2] using (E.integ 1 1).aestronglyMeasurable
  obtain ⟨B, hB⟩ := E.fb
  have inner : ∀ h₁, op D' (m + 1) r' L lv (fun h₂ => Q.SplitWhittakerOfTestFunction Φ h₁ h₂) a₂ =
      ∫ o, E.f o * op D' (m + 1) r' L lv (E.W₂ o) a₂ * E.W₁ o h₁ ∂E.μ := fun h₁ => by
    obtain ⟨C, hC⟩ := bd1 Gt H1 h₁
    simp only [E.mean]
    rw [op_mean Gt H2 E.μ (fun o => E.f o * E.W₁ o h₁) (hf.mul (m1 h₁).aestronglyMeasurable)
      ⟨B * C, fun o => by rw [norm_mul]; exact mul_le_mul (hB o) (hC o) (norm_nonneg _) ((norm_nonneg _).trans (hB o))⟩]
    simp only [mul_right_comm]
  have H2' := good_op Gt H2 r' L lv
  obtain ⟨C, hC⟩ := bd1 Gt H2' a₂
  show op Q.D (m + 1) r' L lv (fun h₁ => op D' (m + 1) r' L lv (fun h₂ => Q.SplitWhittakerOfTestFunction Φ h₁ h₂) a₂) a₁ =
    ∫ o, E.f o * op Q.D (m + 1) r' L lv (E.W₁ o) a₁ * op D' (m + 1) r' L lv (E.W₂ o) a₂ ∂E.μ
  rw [funext inner, op_mean Gt H1 E.μ (fun o => E.f o * op D' (m + 1) r' L lv (E.W₂ o) a₂)
    (hf.mul (H2'.2.2.2 a₂).aestronglyMeasurable)
    ⟨B * C, fun o => by rw [norm_mul]; exact mul_le_mul (hB o) (hC o) (norm_nonneg _) ((norm_nonneg _).trans (hB o))⟩]
  simp only [mul_right_comm]

end ArtinGaloisProofs.SplitMeanBound

theorem ArtinGalois.EllipticWhittakerLocal.xS4mean_holds : ArtinGalois.EllipticWhittakerLocal.SplitMeanAverageOfGauge := by
  unfold ArtinGalois.EllipticWhittakerLocal.SplitMeanAverageOfGauge
  intro F k _ _ _ _ _ G
  exact ArtinGaloisProofs.SplitMeanBound.main G
