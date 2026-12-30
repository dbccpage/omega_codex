import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.RealGroups.JacquetIntegrals.UnipotentCoordinates
section
open MeasureTheory
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.JacquetIntegralInjectivity
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {μ : Measure V}

theorem wd_int {u : V → ℝ} (hu : Integrable u μ) {φ : V → ℂ} :
    ∫ x, φ x ∂(μ.withDensity fun y => ENNReal.ofReal (u y)) = ∫ y, (max (u y) 0 : ℝ) * φ y ∂μ := by
  exact integral_withDensity_eq_integral_smul₀ hu.1.aemeasurable.real_toNNReal _

theorem wd_sub {u : V → ℝ} (hu : Integrable u μ) {φ : V → ℂ} (hφ : Measurable φ) {C : ℝ} (hC : ∀ x, ‖φ x‖ ≤ C) :
    ∫ y, (u y : ℂ) * φ y ∂μ = ∫ x, φ x ∂(μ.withDensity fun y => ENNReal.ofReal (u y)) -
      ∫ x, φ x ∂(μ.withDensity fun y => ENNReal.ofReal ((-u) y)) := by
  have hb : ∀ w : V → ℝ, Integrable w μ → Integrable (fun y => (max (w y) 0 : ℝ) * φ y) μ := fun w hw =>
    hw.pos_part.ofReal.mul_bdd hφ.aestronglyMeasurable (.of_forall fun y => hC _)
  rw [wd_int hu, wd_int hu.neg, ← integral_sub (hb _ hu) (hb _ hu.neg)]
  congr 1; ext y
  rw [← sub_mul, ← Complex.ofReal_sub, Pi.neg_apply, max_zero_sub_max_neg_zero_eq_self]

theorem real_zero {u : V → ℝ} (hu : Integrable u μ)
    (h : ∀ L : StrongDual ℝ V, ∫ z, (u z : ℂ) * Complex.exp (L z * Complex.I) ∂μ = 0) : u =ᵐ[μ] 0 := by
  have := FiniteDimensional.complete ℝ V
  have fin : ∀ w : V → ℝ, Integrable w μ → IsFiniteMeasure (μ.withDensity fun y => ENNReal.ofReal (w y)) :=
    fun w hw => isFiniteMeasure_withDensity_ofReal hw.2
  have := fin _ hu; have := fin _ hu.neg
  have e : (μ.withDensity fun y => ENNReal.ofReal (u y)) = μ.withDensity fun y => ENNReal.ofReal ((-u) y) :=
    Measure.ext_of_charFunDual (funext fun L => by
      rw [charFunDual_apply, charFunDual_apply, ← sub_eq_zero, ← wd_sub hu (C := 1) (by fun_prop)
        fun x => (Complex.norm_exp_ofReal_mul_I _).le, h])
  rw [withDensity_eq_iff hu.1.aemeasurable.ennreal_ofReal hu.neg.1.aemeasurable.ennreal_ofReal
    (by simpa using (fin _ hu).measure_univ_lt_top.ne)] at e
  filter_upwards [e] with y hy
  simp only [Pi.neg_apply, Pi.zero_apply] at hy ⊢
  rcases lt_trichotomy (u y) 0 with h1 | h1 | h1
  · rw [ENNReal.ofReal_of_nonpos h1.le, eq_comm, ENNReal.ofReal_eq_zero] at hy; linarith
  · exact h1
  · rw [ENNReal.ofReal_of_nonpos (by linarith : -u y ≤ 0), ENNReal.ofReal_eq_zero] at hy; linarith

theorem four_ae {φ : V → ℂ} (hi : Integrable φ μ)
    (h : ∀ L : StrongDual ℝ V, ∫ z, φ z * Complex.exp (L z * Complex.I) ∂μ = 0) : φ =ᵐ[μ] 0 := by
  have hm : ∀ L : StrongDual ℝ V, Integrable (fun z => φ z * Complex.exp (L z * Complex.I)) μ := fun L =>
    hi.mul_bdd (by fun_prop) (.of_forall fun z => (Complex.norm_exp_ofReal_mul_I _).le)
  have hmc : ∀ L : StrongDual ℝ V, Integrable (fun z => conj (φ z) * Complex.exp (L z * Complex.I)) μ := fun L =>
    (hi.mono (Complex.continuous_conj.comp_aestronglyMeasurable hi.1) (.of_forall fun z => by simp)).mul_bdd (by fun_prop) (.of_forall fun z => (Complex.norm_exp_ofReal_mul_I _).le)
  have hc : ∀ L : StrongDual ℝ V, ∫ z, conj (φ z) * Complex.exp (L z * Complex.I) ∂μ = 0 := fun L => by
    have e : ∀ z, conj (φ z) * Complex.exp (L z * Complex.I) = conj (φ z * Complex.exp ((-L) z * Complex.I)) := fun z => by
      rw [map_mul, ← Complex.exp_conj]; congr 2; simp [Complex.conj_ofReal]
    simp_rw [e, integral_conj, h (-L), map_zero]
  have hre : (fun z => (φ z).re) =ᵐ[μ] 0 := real_zero hi.re fun L => by
    have e : ∀ z, ((φ z).re : ℂ) * Complex.exp (L z * Complex.I) =
        (φ z * Complex.exp (L z * Complex.I) + conj (φ z) * Complex.exp (L z * Complex.I)) / 2 := fun z => by
      rw [← add_mul, Complex.add_conj]; push_cast; ring
    simp_rw [e, integral_div, integral_add (hm L) (hmc L), h L, hc L]; simp
  have him : (fun z => (φ z).im) =ᵐ[μ] 0 := real_zero hi.im fun L => by
    have e : ∀ z, ((φ z).im : ℂ) * Complex.exp (L z * Complex.I) =
        (φ z * Complex.exp (L z * Complex.I) - conj (φ z) * Complex.exp (L z * Complex.I)) / (2 * Complex.I) := fun z => by
      rw [← sub_mul, Complex.sub_conj]; field_simp; push_cast; ring
    simp_rw [e, integral_div, integral_sub (hm L) (hmc L), h L, hc L]; simp
  filter_upwards [hre, him] with z h1 h2
  exact Complex.ext h1 h2

theorem four_zero [μ.IsAddHaarMeasure] {φ : V → ℂ} (hi : Integrable φ μ) (hφ : Continuous φ)
    (h : ∀ L : StrongDual ℝ V, ∫ z, φ z * Complex.exp (L z * Complex.I) ∂μ = 0) : φ = 0 :=
  (hφ.ae_eq_iff_eq μ continuous_const).1 (four_ae hi h)

end ArchimedeanWhittakerTheory.JacquetIntegralInjectivity
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArchimedeanWhittakerTheory.Jac
open AutomorphicRepresentationsGL RankinSelbergTheory
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular)
variable {K : Type} [Field K] [NumberField K] {m n : ℕ}
abbrev ArchimedeanUnipotentCoordinates (K : Type) [Field K] [NumberField K] (m : ℕ) := (RP K → AboveDiagonalIndex₃ m → ℝ) × (CP K → AboveDiagonalIndex₃ m → ℂ)
abbrev ArchimedeanColumn (K : Type) [Field K] [NumberField K] (n : ℕ) := (RP K → Fin n → ℝ) × (CP K → Fin n → ℂ)
def unipotentOfCoordinates₃ (Y : ArchimedeanUnipotentCoordinates K m) : ArchimedeanGL₃ K m := (fun w => uG (Y.1 w), fun w => uG (Y.2 w))
theorem inN_uY (Y : ArchimedeanUnipotentCoordinates K m) : IsArchimedeanUnitriangular (unipotentOfCoordinates₃ Y) := ⟨fun w => unitriangularOf_unipotent _, fun w => unitriangularOf_unipotent _⟩
def eY : ArchimedeanUnipotentCoordinates K m ≃ₜ ArchUnipotent K m where
  toFun Y := ⟨unipotentOfCoordinates₃ Y, L1.mem_archimedeanUnipotent_iff.2 (inN_uY Y)⟩
  invFun u := (fun w => cU (u.1.1 w), fun w => cU (u.1.2 w))
  left_inv Y := Prod.ext (funext fun w => cU_uG_eq_self _) (funext fun w => cU_uG_eq_self _)
  right_inv u := Subtype.ext (Prod.ext (funext fun w => uG_cU_of_uniT ((L1.mem_archimedeanUnipotent_iff.1 u.2).1 w)) (funext fun w => uG_cU_of_uniT ((L1.mem_archimedeanUnipotent_iff.1 u.2).2 w)))
  continuous_toFun := Continuous.subtype_mk (Continuous.prodMk
    (continuous_pi fun w => continuous_unitriangularOf.comp ((continuous_apply w).comp continuous_fst))
    (continuous_pi fun w => continuous_unitriangularOf.comp ((continuous_apply w).comp continuous_snd))) _
  continuous_invFun := Continuous.prodMk
    (continuous_pi fun w => continuous_aboveDiagonalEntries.comp ((continuous_apply w).comp (continuous_fst.comp continuous_subtype_val)))
    (continuous_pi fun w => continuous_aboveDiagonalEntries.comp ((continuous_apply w).comp (continuous_snd.comp continuous_subtype_val)))
theorem eY_val_eq_uY (Y : ArchimedeanUnipotentCoordinates K m) : (eY Y).1 = unipotentOfCoordinates₃ Y := rfl
instance secondCountable_archimedeanUnipotent : SecondCountableTopology (ArchUnipotent K m) := (eY (K := K) (m := m)).symm.isEmbedding.secondCountableTopology
instance volR {ι : Type} [Fintype ι] : (volume : Measure (ι → ℝ)).IsAddHaarMeasure := by
  rw [volume_pi]; exact Measure.pi.isAddHaarMeasure _
instance volC {ι : Type} [Fintype ι] : (volume : Measure (ι → ℂ)).IsAddHaarMeasure := by
  rw [volume_pi]; exact Measure.pi.isAddHaarMeasure _
instance volR2 {ι κ : Type} [Fintype ι] [Fintype κ] : (volume : Measure (ι → κ → ℝ)).IsAddHaarMeasure := by
  rw [volume_pi]; exact Measure.pi.isAddHaarMeasure _
instance volC2 {ι κ : Type} [Fintype ι] [Fintype κ] : (volume : Measure (ι → κ → ℂ)).IsAddHaarMeasure := by
  rw [volume_pi]; exact Measure.pi.isAddHaarMeasure _
instance yBorel : BorelSpace (ArchimedeanUnipotentCoordinates K m) := Prod.borelSpace
instance cBorel : BorelSpace (ArchimedeanColumn K n) := Prod.borelSpace
instance volY : (volume : Measure (ArchimedeanUnipotentCoordinates K m)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; exact Measure.prod.instIsAddHaarMeasure _ _
instance volCc : (volume : Measure (ArchimedeanColumn K n)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; exact Measure.prod.instIsAddHaarMeasure _ _
def lY (K : Type) [Field K] [NumberField K] (m : ℕ) : Measure (ArchUnipotent K m) := Measure.map eY volume
def tY (u : ArchUnipotent K m) (Y : ArchimedeanUnipotentCoordinates K m) : ArchimedeanUnipotentCoordinates K m :=
  (fun w => lT (u.1.1 w).val (Y.1 w) + cU (u.1.1 w), fun w => lT (u.1.2 w).val (Y.2 w) + cU (u.1.2 w))
theorem measurePreserving_tY (u : ArchUnipotent K m) : MeasurePreserving (tY u) (volume : Measure (ArchimedeanUnipotentCoordinates K m)) volume :=
  MeasurePreserving.prod (measurePreserving_pi _ _ fun w => measurePreserving_unipotent_left_translation _ ((L1.mem_archimedeanUnipotent_iff.1 u.2).1 w))
    (measurePreserving_pi _ _ fun w => measurePreserving_unipotent_left_translation _ ((L1.mem_archimedeanUnipotent_iff.1 u.2).2 w))
theorem mul_eY_eq_eY_tY (u : ArchUnipotent K m) (Y : ArchimedeanUnipotentCoordinates K m) : u * eY Y = eY (tY u Y) :=
  Subtype.ext (Prod.ext (funext fun w => mul_uG_eq_uG_lT_add_cU ((L1.mem_archimedeanUnipotent_iff.1 u.2).1 w) _) (funext fun w => mul_uG_eq_uG_lT_add_cU ((L1.mem_archimedeanUnipotent_iff.1 u.2).2 w) _))
instance : (lY K m).IsMulLeftInvariant := ⟨fun u => by
  have : (fun x => u * x) ∘ (eY : ArchimedeanUnipotentCoordinates K m → ArchUnipotent K m) = eY ∘ tY u := funext fun Y => mul_eY_eq_eY_tY u Y
  rw [lY, Measure.map_map (continuous_const_mul u).measurable eY.measurable, this,
    ← Measure.map_map eY.measurable (measurePreserving_tY u).measurable, (measurePreserving_tY u).map_eq]⟩
theorem lY_apply_eq_volume_preimage (s : Set (ArchUnipotent K m)) : lY K m s = volume (eY ⁻¹' s) := eY.measurableEmbedding.map_apply _ s
instance : (lY K m).IsHaarMeasure where
  lt_top_of_isCompact s hs := by
    rw [lY_apply_eq_volume_preimage, ← eY.image_symm]
    exact (hs.image eY.symm.continuous).measure_lt_top
  open_pos s hs ne := by
    rw [lY_apply_eq_volume_preimage]
    exact (hs.preimage eY.continuous).measure_ne_zero _ (ne.preimage eY.surjective)
theorem haar_eq (l : Measure (ArchUnipotent K m)) [l.IsHaarMeasure] : ∃ c : ℝ≥0, c ≠ 0 ∧ l = c • lY K m := by
  have e := Measure.isMulLeftInvariant_eq_smul l (lY K m)
  refine ⟨_, fun h0 => ?_, e⟩
  rw [h0, zero_smul] at e
  have := isOpen_univ.measure_pos l (univ_nonempty (α := ArchUnipotent K m))
  simp [e] at this
theorem lintegral_unipotentCoordinateMeasure (F : ArchUnipotent K m → ℝ≥0∞) : ∫⁻ u, F u ∂lY K m = ∫⁻ Y, F (eY Y) := eY.measurableEmbedding.lintegral_map F
theorem integral_unipotentCoordinateMeasure {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : ArchUnipotent K m → E) : ∫ u, F u ∂lY K m = ∫ Y, F (eY Y) :=
  eY.measurableEmbedding.integral_map F
theorem integrable_unipotentCoordinateMeasure_iff {E : Type} [NormedAddCommGroup E] (F : ArchUnipotent K m → E) :
    Integrable F (lY K m) ↔ Integrable (fun Y => F (eY Y)) := eY.measurableEmbedding.integrable_map_iff
theorem cat_add {𝕜 : Type} [RCLike 𝕜] (y y' : AboveDiagonalIndex₃ n → 𝕜) (z z') : cat (y + y') (z + z') = cat y z + cat y' z' := funext fun p => by
  simp only [cat, Pi.add_apply]; split_ifs <;> rfl
theorem cat_smul {𝕜 : Type} [RCLike 𝕜] (c : ℝ) (y : AboveDiagonalIndex₃ n → 𝕜) (z) : cat (c • y) (c • z) = c • cat y z := funext fun p => by
  simp only [cat, Pi.smul_apply]; split_ifs <;> rfl
def archimedeanAppendColumnEquiv : (ArchimedeanUnipotentCoordinates K n × ArchimedeanColumn K n) ≃ₗ[ℝ] ArchimedeanUnipotentCoordinates K (n + 1) where
  toFun p := (fun w => cat (p.1.1 w) (p.2.1 w), fun w => cat (p.1.2 w) (p.2.2 w))
  invFun y := ((fun w => ct1 (y.1 w), fun w => ct1 (y.2 w)), (fun w => ct2 (y.1 w), fun w => ct2 (y.2 w)))
  map_add' p q := Prod.ext (funext fun w => cat_add (p.1.1 w) (q.1.1 w) (p.2.1 w) (q.2.1 w)) (funext fun w => cat_add (p.1.2 w) (q.1.2 w) (p.2.2 w) (q.2.2 w))
  map_smul' c p := Prod.ext (funext fun w => cat_smul c (p.1.1 w) (p.2.1 w)) (funext fun w => cat_smul c (p.1.2 w) (p.2.2 w))
  left_inv p := Prod.ext (Prod.ext (funext fun w => topBlock_appendColumn _ _) (funext fun w => topBlock_appendColumn _ _))
    (Prod.ext (funext fun w => lastColumn_appendColumn _ _) (funext fun w => lastColumn_appendColumn _ _))
  right_inv y := Prod.ext (funext fun w => appendColumn_topBlock_lastColumn _) (funext fun w => appendColumn_topBlock_lastColumn _)
def aC (x : ArchimedeanGL₃ K n) (z : ArchimedeanColumn K n) : ArchimedeanColumn K n := (fun w => (x.1 w).val *ᵥ z.1 w, fun w => (x.2 w).val *ᵥ z.2 w)
theorem aC_mp {x : ArchimedeanGL₃ K n} (hx : IsArchimedeanUnitriangular x) : MeasurePreserving (aC x) (volume : Measure (ArchimedeanColumn K n)) volume :=
  MeasurePreserving.prod (measurePreserving_pi _ _ fun w => mv_mp _ (hx.1 w))
    (measurePreserving_pi _ _ fun w => mv_mp _ (hx.2 w))
theorem aC_inv (x : ArchimedeanGL₃ K n) (z : ArchimedeanColumn K n) : aC x⁻¹ (aC x z) = z := Prod.ext
  (funext fun w => by
    show ((x.1 w)⁻¹).val *ᵥ ((x.1 w).val *ᵥ z.1 w) = z.1 w
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel]; simp)
  (funext fun w => by
    show ((x.2 w)⁻¹).val *ᵥ ((x.2 w).val *ᵥ z.2 w) = z.2 w
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel]; simp)
theorem aC_inv' (x : ArchimedeanGL₃ K n) (z : ArchimedeanColumn K n) : aC x (aC x⁻¹ z) = z := by
  simpa using aC_inv x⁻¹ z
theorem continuous_uY : Continuous (unipotentOfCoordinates₃ : ArchimedeanUnipotentCoordinates K n → ArchimedeanGL₃ K n) := Continuous.prodMk
  (continuous_pi fun w => continuous_unitriangularOf.comp ((continuous_apply w).comp continuous_fst))
  (continuous_pi fun w => continuous_unitriangularOf.comp ((continuous_apply w).comp continuous_snd))
theorem aC_cont {X : Type} [TopologicalSpace X] {x : X → ArchimedeanGL₃ K n} {z : X → ArchimedeanColumn K n} (hx : Continuous x) (hz : Continuous z) :
    Continuous fun p => aC (x p) (z p) := Continuous.prodMk
  (continuous_pi fun w => Continuous.matrix_mulVec (Units.continuous_val.comp ((continuous_apply w).comp (continuous_fst.comp hx)))
    ((continuous_apply w).comp (continuous_fst.comp hz)))
  (continuous_pi fun w => Continuous.matrix_mulVec (Units.continuous_val.comp ((continuous_apply w).comp (continuous_snd.comp hx)))
    ((continuous_apply w).comp (continuous_snd.comp hz)))
def uC (z : ArchimedeanColumn K n) : ArchUnipotent K (n + 1) := eY (fun w => cat 0 (z.1 w), fun w => cat 0 (z.2 w))
def eN (v : ArchUnipotent K n) : ArchUnipotent K (n + 1) := ⟨archimedeanEmbedding (Nat.le_succ n) v.1, L1.mem_archimedeanUnipotent_iff.2 (LocalIntegrandEulerProduct.archimedeanEmbedding_unipotent _ (L1.mem_archimedeanUnipotent_iff.1 v.2))⟩
theorem archimedeanColumnUnipotent_val (z : ArchimedeanColumn K n) : (uC z).1 = (fun w => uG (cat 0 (z.1 w)), fun w => uG (cat 0 (z.2 w))) := rfl
theorem archimedeanEmbedding_mul_columnUnipotent (x : ArchimedeanGL₃ K n) (z : ArchimedeanColumn K n) :
    archimedeanEmbedding (Nat.le_succ n) x * (uC z).1 = (uC (aC x z)).1 * archimedeanEmbedding (Nat.le_succ n) x := Prod.ext
  (funext fun w => by
    show (archimedeanEmbedding _ x).1 w * uG (cat 0 (z.1 w)) = uG (cat 0 ((x.1 w).val *ᵥ z.1 w)) * (archimedeanEmbedding _ x).1 w
    rw [LocalIntegrandEulerProduct.archimedeanEmbedding_fst, emb_conj])
  (funext fun w => by
    show (archimedeanEmbedding _ x).2 w * uG (cat 0 (z.2 w)) = uG (cat 0 ((x.2 w).val *ᵥ z.2 w)) * (archimedeanEmbedding _ x).2 w
    rw [LocalIntegrandEulerProduct.archimedeanEmbedding_snd, emb_conj])
theorem eN_eY_mul_uC (Y : ArchimedeanUnipotentCoordinates K n) (z : ArchimedeanColumn K n) : eN (eY Y) * uC z = eY (archimedeanAppendColumnEquiv (Y, aC (unipotentOfCoordinates₃ Y) z)) := Subtype.ext (Prod.ext
  (funext fun w => by
    show (archimedeanEmbedding _ (unipotentOfCoordinates₃ Y)).1 w * uG (cat 0 (z.1 w)) = uG (cat (Y.1 w) ((uG (Y.1 w)).val *ᵥ z.1 w))
    rw [LocalIntegrandEulerProduct.archimedeanEmbedding_fst]; exact embed_unitriangularOf_mul_column _ _ _)
  (funext fun w => by
    show (archimedeanEmbedding _ (unipotentOfCoordinates₃ Y)).2 w * uG (cat 0 (z.2 w)) = uG (cat (Y.2 w) ((uG (Y.2 w)).val *ᵥ z.2 w))
    rw [LocalIntegrandEulerProduct.archimedeanEmbedding_snd]; exact embed_unitriangularOf_mul_column _ _ _))
def sK : (ArchimedeanUnipotentCoordinates K n × ArchimedeanColumn K n) ≃ₜ (ArchimedeanUnipotentCoordinates K n × ArchimedeanColumn K n) where
  toFun p := (p.1, aC (unipotentOfCoordinates₃ p.1) p.2)
  invFun p := (p.1, aC (unipotentOfCoordinates₃ p.1)⁻¹ p.2)
  left_inv p := Prod.ext rfl (aC_inv _ _)
  right_inv p := Prod.ext rfl (aC_inv' _ _)
  continuous_toFun := continuous_fst.prodMk (aC_cont (continuous_uY.comp continuous_fst) continuous_snd)
  continuous_invFun := continuous_fst.prodMk (aC_cont (continuous_uY.comp continuous_fst).inv continuous_snd)
instance borelSpace_triangularCoords_prod_column : BorelSpace (ArchimedeanUnipotentCoordinates K n × ArchimedeanColumn K n) := Prod.borelSpace
instance borelSpace_unipotent_prod_column : BorelSpace (ArchUnipotent K n × ArchimedeanColumn K n) := Prod.borelSpace
theorem measurePreserving_columnShear : MeasurePreserving (sK (K := K) (n := n)) ((volume : Measure (ArchimedeanUnipotentCoordinates K n)).prod (volume : Measure (ArchimedeanColumn K n)))
    ((volume : Measure (ArchimedeanUnipotentCoordinates K n)).prod (volume : Measure (ArchimedeanColumn K n))) :=
  (MeasurePreserving.id volume).skew_product (g := fun Y => aC (unipotentOfCoordinates₃ Y))
    (aC_cont (continuous_uY.comp continuous_fst) continuous_snd).measurable (ae_of_all _ fun Y => (aC_mp (inN_uY Y)).map_eq)
def eS : (ArchUnipotent K n × ArchimedeanColumn K n) ≃ₜ ArchUnipotent K (n + 1) :=
  ((eY.symm.prodCongr (Homeomorph.refl _)).trans sK).trans (archimedeanAppendColumnEquiv.toContinuousLinearEquiv.toHomeomorph.trans eY)
theorem unipotentSplitting_apply (v : ArchUnipotent K n) (z : ArchimedeanColumn K n) : eS (v, z) = eN v * uC z := by
  obtain ⟨Y, rfl⟩ := eY.surjective v
  rw [eN_eY_mul_uC]
  show eY (archimedeanAppendColumnEquiv (sK (eY.symm (eY Y), z))) = _
  rw [eY.symm_apply_apply]; rfl
theorem map_unipotentSplitting_prod_measure : ∃ c : ℝ≥0, c ≠ 0 ∧ ((lY K n).prod (volume : Measure (ArchimedeanColumn K n))).map eS = c • lY K (n + 1) := by
  let M : Measure (ArchimedeanUnipotentCoordinates K (n + 1)) := ((volume : Measure (ArchimedeanUnipotentCoordinates K n)).prod (volume : Measure (ArchimedeanColumn K n))).map archimedeanAppendColumnEquiv
  have hv : ((volume : Measure (ArchimedeanUnipotentCoordinates K n)).prod (volume : Measure (ArchimedeanColumn K n))).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have : M.IsAddHaarMeasure := AddEquiv.isAddHaarMeasure_map _ archimedeanAppendColumnEquiv.toAddEquiv archimedeanAppendColumnEquiv.toContinuousLinearEquiv.continuous
    archimedeanAppendColumnEquiv.toContinuousLinearEquiv.symm.continuous
  obtain ⟨c, e3⟩ : ∃ c : ℝ≥0, M = c • (volume : Measure (ArchimedeanUnipotentCoordinates K (n + 1))) :=
    ⟨_, Measure.isAddLeftInvariant_eq_smul M (volume : Measure (ArchimedeanUnipotentCoordinates K (n + 1)))⟩
  refine ⟨c, fun h0 => ?_, ?_⟩
  swap
  · have hc : Measurable (archimedeanAppendColumnEquiv (K := K) (n := n)) := archimedeanAppendColumnEquiv.toContinuousLinearEquiv.continuous.measurable
    have : (lY K n).prod (volume : Measure (ArchimedeanColumn K n)) =
        Measure.map (Prod.map eY id) ((volume : Measure (ArchimedeanUnipotentCoordinates K n)).prod (volume : Measure (ArchimedeanColumn K n))) := by
      rw [← Measure.map_prod_map _ _ eY.measurable measurable_id, Measure.map_id]; rfl
    rw [this, Measure.map_map eS.measurable (eY.measurable.prodMap measurable_id)]
    have e : eS ∘ Prod.map eY id = eY ∘ (archimedeanAppendColumnEquiv ∘ (sK (K := K) (n := n))) := funext fun p => by
      simp only [Function.comp, Prod.map, id]
      show eY (archimedeanAppendColumnEquiv (sK (eY.symm (eY p.1), p.2))) = _
      rw [eY.symm_apply_apply]
    rw [e, ← Measure.map_map eY.measurable (hc.comp sK.measurable), ← Measure.map_map hc sK.measurable, measurePreserving_columnShear.map_eq]
    show Measure.map eY M = _
    rw [e3, lY, ENNReal.smul_def, Measure.map_smul]; rfl
    all_goals exact (by first | assumption | fun_prop | measurability | exact Measurable.aemeasurable (by first | assumption | fun_prop | measurability | solve_by_elim) | exact Continuous.aestronglyMeasurable (by first | assumption | fun_prop) | (apply MeasureTheory.MemLp.aestronglyMeasurable; assumption) | (apply MeasureTheory.Integrable.aestronglyMeasurable; assumption) | apply MeasureTheory.Lp.aestronglyMeasurable | solve_by_elim)
  · rw [h0, zero_smul] at e3
    have := isOpen_univ.measure_pos M (univ_nonempty (α := ArchimedeanUnipotentCoordinates K (n + 1)))
    simp [e3] at this
theorem split (l' : Measure (ArchUnipotent K n)) [l'.IsHaarMeasure] (l : Measure (ArchUnipotent K (n + 1))) [l.IsHaarMeasure] :
    ∃ c : ℝ≥0, c ≠ 0 ∧ l = c • (l'.prod (volume : Measure (ArchimedeanColumn K n))).map eS := by
  obtain ⟨c1, h1, e1⟩ := haar_eq l'
  obtain ⟨c2, h2, e2⟩ := haar_eq l
  obtain ⟨c3, h3, e3⟩ := map_unipotentSplitting_prod_measure (K := K) (n := n)
  refine ⟨c2 / (c1 * c3), div_ne_zero h2 (mul_ne_zero h1 h3), ?_⟩
  have A : (l'.prod (volume : Measure (ArchimedeanColumn K n))).map eS = (c1 * c3) • lY K (n + 1) := by
    have : l'.prod (volume : Measure (ArchimedeanColumn K n)) = (c1 : ℝ≥0∞) • (lY K n).prod (volume : Measure (ArchimedeanColumn K n)) := by
      rw [e1]; exact Measure.prod_smul_left _
    rw [this, Measure.map_smul, e3, ENNReal.smul_def, mul_smul]
    rfl
    all_goals exact (by first | assumption | fun_prop | measurability | exact Measurable.aemeasurable (by first | assumption | fun_prop | measurability | solve_by_elim) | exact Continuous.aestronglyMeasurable (by first | assumption | fun_prop) | (apply MeasureTheory.MemLp.aestronglyMeasurable; assumption) | (apply MeasureTheory.Integrable.aestronglyMeasurable; assumption) | apply MeasureTheory.Lp.aestronglyMeasurable | solve_by_elim)
  rw [A, smul_smul, div_mul_cancel₀ _ (mul_ne_zero h1 h3), e2]
theorem split_lint {l' : Measure (ArchUnipotent K n)} [l'.IsHaarMeasure] {l : Measure (ArchUnipotent K (n + 1))} {c : ℝ≥0}
    (h : l = c • (l'.prod (volume : Measure (ArchimedeanColumn K n))).map eS) {F : ArchUnipotent K (n + 1) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ u, F u ∂l = c * ∫⁻ v, ∫⁻ z, F (eN v * uC z) ∂volume ∂l' := by
  have e : (fun p => F (eS p)) = fun p : ArchUnipotent K n × ArchimedeanColumn K n => F (eN p.1 * uC p.2) := funext fun p => by rw [← unipotentSplitting_apply]
  have m : AEMeasurable (fun p : ArchUnipotent K n × ArchimedeanColumn K n => F (eN p.1 * uC p.2)) (l'.prod volume) := by
    rw [← e]; exact (hF.comp eS.measurable).aemeasurable
  rw [h, ENNReal.smul_def, lintegral_smul_measure, eS.measurableEmbedding.lintegral_map, e, lintegral_prod _ m]
  rfl
theorem split_integrable {E : Type} [NormedAddCommGroup E] {l' : Measure (ArchUnipotent K n)} [l'.IsHaarMeasure] {l : Measure (ArchUnipotent K (n + 1))} {c : ℝ≥0}
    (hc : c ≠ 0) (h : l = c • (l'.prod (volume : Measure (ArchimedeanColumn K n))).map eS) (F : ArchUnipotent K (n + 1) → E) :
    Integrable F l ↔ Integrable (fun p : ArchUnipotent K n × ArchimedeanColumn K n => F (eN p.1 * uC p.2)) (l'.prod volume) := by
  have e : (fun p : ArchUnipotent K n × ArchimedeanColumn K n => F (eN p.1 * uC p.2)) = F ∘ eS := funext fun p => by
    simp only [Function.comp, ← unipotentSplitting_apply]
  rw [h, e, ENNReal.smul_def, integrable_smul_measure (by simpa using hc) (by simp),
    eS.measurableEmbedding.integrable_map_iff]
theorem split_int {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {l' : Measure (ArchUnipotent K n)} [l'.IsHaarMeasure]
    {l : Measure (ArchUnipotent K (n + 1))} {c : ℝ≥0} (hc : c ≠ 0) (h : l = c • (l'.prod (volume : Measure (ArchimedeanColumn K n))).map eS)
    {F : ArchUnipotent K (n + 1) → E} (hF : Integrable F l) :
    ∫ u, F u ∂l = (c : ℝ) • ∫ v, ∫ z, F (eN v * uC z) ∂volume ∂l' := by
  have hi := (split_integrable hc h F).1 hF
  have e : (fun p => F (eS p)) = fun p : ArchUnipotent K n × ArchimedeanColumn K n => F (eN p.1 * uC p.2) := funext fun p => by rw [← unipotentSplitting_apply]
  rw [h, integral_smul_nnreal_measure, eS.measurableEmbedding.integral_map, e, integral_prod _ hi]
  rfl
end ArchimedeanWhittakerTheory.Jac
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArchimedeanWhittakerTheory.JacquetIntegralInjectivity
open AutomorphicRepresentationsGL RankinSelbergTheory
variable {K : Type} [Field K] [NumberField K] {n m N : ℕ}

theorem archimedeanEmbedding_mul₂ (h : n ≤ m) (x y : ArchimedeanGL₃ K n) : archimedeanEmbedding h (x * y) = archimedeanEmbedding h x * archimedeanEmbedding h y := by
  simp only [archimedeanEmbedding]
  rw [show ((x * y, 1) : G K n) = (x, 1) * (y, 1) by simp, map_mul]; rfl
theorem archimedeanEmbedding_one (h : n ≤ m) : archimedeanEmbedding h (1 : ArchimedeanGL₃ K n) = 1 := by
  simp only [archimedeanEmbedding]; rw [show ((1, 1) : G K n) = 1 from rfl, map_one]; rfl
theorem archimedeanEmbedding_inv (h : n ≤ m) (x : ArchimedeanGL₃ K n) : archimedeanEmbedding h x⁻¹ = (archimedeanEmbedding h x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← archimedeanEmbedding_mul₂, inv_mul_cancel, archimedeanEmbedding_one])
theorem continuous_archimedeanEmbedding₂ (h : n ≤ m) : Continuous (archimedeanEmbedding (K := K) h) :=
  continuous_fst.comp ((RankinSelbergTheory.C2.em_cont h).comp (continuous_id.prodMk continuous_const))

theorem JI_fst_eq_Jn_real (m : ℕ) (w) : (ArchimedeanAntidiagonal K m).1 w = SymplecticTransfer.Jn m ℝ := SymplecticTransfer.map_antidiagonalMatrix _
theorem JI_snd_eq_Jn_complex (m : ℕ) (w) : (ArchimedeanAntidiagonal K m).2 w = SymplecticTransfer.Jn m ℂ := SymplecticTransfer.map_antidiagonalMatrix _

def RelativeLongWeylElement (K : Type) [Field K] [NumberField K] (N : ℕ) : ArchimedeanGL₃ K (N + 1) := ArchimedeanAntidiagonal K (N + 1) * archimedeanEmbedding (Nat.le_succ N) (ArchimedeanAntidiagonal K N)⁻¹
theorem WI_fst_eq_wP_real (w) : (RelativeLongWeylElement K N).1 w = wP N ℝ := by
  simp only [RelativeLongWeylElement, Prod.fst_mul, Pi.mul_apply, RankinSelbergTheory.LocalIntegrandEulerProduct.archimedeanEmbedding_fst, JI_fst_eq_Jn_real, Prod.fst_inv, Pi.inv_apply, wP]
theorem WI_snd_eq_wP_complex (w) : (RelativeLongWeylElement K N).2 w = wP N ℂ := by
  simp only [RelativeLongWeylElement, Prod.snd_mul, Pi.mul_apply, RankinSelbergTheory.LocalIntegrandEulerProduct.archimedeanEmbedding_snd, JI_snd_eq_Jn_complex, Prod.snd_inv, Pi.inv_apply, wP]

def dI (b : ArchimedeanGL₃ K N) : ArchimedeanGL₃ K (N + 1) := RelativeLongWeylElement K N * archimedeanEmbedding (Nat.le_succ N) b * (RelativeLongWeylElement K N)⁻¹
theorem dI_fst_eq_dP (b : ArchimedeanGL₃ K N) (w) : (dI b).1 w = dP (b.1 w) := by
  simp only [dI, Prod.fst_mul, Prod.fst_inv, Pi.mul_apply, Pi.inv_apply, WI_fst_eq_wP_real, RankinSelbergTheory.LocalIntegrandEulerProduct.archimedeanEmbedding_fst, dP]
theorem dI_snd_eq_dP (b : ArchimedeanGL₃ K N) (w) : (dI b).2 w = dP (b.2 w) := by
  simp only [dI, Prod.snd_mul, Prod.snd_inv, Pi.mul_apply, Pi.inv_apply, WI_snd_eq_wP_complex, RankinSelbergTheory.LocalIntegrandEulerProduct.archimedeanEmbedding_snd, dP]
theorem inB_dI_of_inB {b : ArchimedeanGL₃ K N} (hb : ArchimedeanWhittakerTheory.InArchimedeanBorel b) : ArchimedeanWhittakerTheory.InArchimedeanBorel (dI b) :=
  ⟨fun w => by rw [dI_fst_eq_dP]; exact dP_tri (hb.1 w), fun w => by rw [dI_snd_eq_dP]; exact dP_tri (hb.2 w)⟩

theorem kJ (b y : ArchimedeanGL₃ K N) : ArchimedeanAntidiagonal K (N + 1) * archimedeanEmbedding (Nat.le_succ N) ((ArchimedeanAntidiagonal K N)⁻¹ * (b * y)) =
    dI b * (ArchimedeanAntidiagonal K (N + 1) * archimedeanEmbedding (Nat.le_succ N) ((ArchimedeanAntidiagonal K N)⁻¹ * y)) := by
  simp only [dI, RelativeLongWeylElement, archimedeanEmbedding_mul₂, archimedeanEmbedding_inv]; group

def shE (e : RP K → Fin (N + 1) → ℕ) : RP K → Fin N → ℕ := fun w i => e w i.succ
def shL (l : CP K → Fin (N + 1) → ℤ) : CP K → Fin N → ℤ := fun w i => l w i.succ
def shP (μ : ArchimedeanWhittakerTheory.Par K (N + 1)) : ArchimedeanWhittakerTheory.Par K N := (fun w i => μ.1 w i.succ - 1 / 2, fun w i => μ.2 w i.succ - 1 / 2)

theorem realCharacter_one₂ (e : ℕ) (u : ℂ) : chR e u 1 = 1 := by simp [chR]
theorem chC_one (k : ℤ) (u : ℂ) : chC k u 1 = 1 := by simp [chC]
theorem realCharacter_sub_half (e : ℕ) (u : ℂ) {x : ℝ} (hx : x ≠ 0) :
    chR e (u - 1 / 2) x = chR e u x * (‖x‖ : ℂ) ^ (-(Module.finrank ℝ ℝ : ℂ) / 2) := by
  have hn : ((|x| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (abs_ne_zero.2 hx)
  rw [chR, chR, Module.finrank_self, Real.norm_eq_abs, mul_assoc, ← Complex.cpow_add _ _ hn]
  congr 2; push_cast; ring
theorem complexCharacter_sub_half (k : ℤ) (u : ℂ) {x : ℂ} (hx : x ≠ 0) :
    chC k (u - 1 / 2) x = chC k u x * (‖x‖ : ℂ) ^ (-(Module.finrank ℝ ℂ : ℂ) / 2) := by
  have hn : ((‖x‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hx)
  rw [chC, chC, Complex.finrank_real_complex, mul_assoc, ← Complex.cpow_add _ _ hn]
  congr 2; push_cast; ring

theorem borelCharacter_lowerBlockEmbed (e : RP K → Fin (N + 1) → ℕ) (l : CP K → Fin (N + 1) → ℤ) (μ : ArchimedeanWhittakerTheory.Par K (N + 1)) {b : ArchimedeanGL₃ K N}
    (hb : ArchimedeanWhittakerTheory.InArchimedeanBorel b) : ArchimedeanWhittakerTheory.cBI e l μ (dI b) = ArchimedeanWhittakerTheory.cBI (shE e) (shL l) (shP μ) b := by
  unfold ArchimedeanWhittakerTheory.cBI
  congr 1
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [dI_fst_eq_dP]
    exact cB_dP_eq_cB _ _ (realCharacter_one₂ _ _) (fun k x hx => realCharacter_sub_half _ _ hx) (hb.1 w)
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [dI_snd_eq_dP]
    exact cB_dP_eq_cB _ _ (chC_one _ _) (fun k x hx => complexCharacter_sub_half _ _ hx) (hb.2 w)

theorem cone_sh {c : ℝ} {μ : ArchimedeanWhittakerTheory.Par K (N + 1)} (h : ArchimedeanWhittakerTheory.Cone c μ) : ArchimedeanWhittakerTheory.Cone c (shP μ) := fun i j hij => by
  have := h i.succ j.succ (Fin.succ_lt_succ_iff.2 hij)
  refine ⟨fun w => ?_, fun w => ?_⟩
  · simpa [shP] using this.1 w
  · simpa [shP] using this.2 w
theorem cone_mono {c c' : ℝ} {μ : ArchimedeanWhittakerTheory.Par K m} (h : ArchimedeanWhittakerTheory.Cone c' μ) (hc : c ≤ c') : ArchimedeanWhittakerTheory.Cone c μ := fun i j hij =>
  ⟨fun w => hc.trans ((h i j hij).1 w), fun w => hc.trans ((h i j hij).2 w)⟩

end ArchimedeanWhittakerTheory.JacquetIntegralInjectivity
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArchimedeanWhittakerTheory.JacquetIntegralInjectivity
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory.Jac
variable {K : Type} [Field K] [NumberField K] {n N : ℕ}

def pr (ξ z : ArchimedeanColumn K N) : ℝ := ∑ w, ∑ i, ξ.1 w i * z.1 w i + ∑ w, 2 * (∑ i, ξ.2 w i * z.2 w i).re
def lastRow₂ (γ : ArchimedeanGL₃ K (n + 1)) : ArchimedeanColumn K (n + 1) := (fun w => (γ.1 w).val (Fin.last n), fun w => (γ.2 w).val (Fin.last n))

theorem superdiagonalSum_unitriangularOf_column {𝕜 : Type} [RCLike 𝕜] (v : Fin (n + 1) → 𝕜) :
    SymplecticTransfer.supA (uG (cat (0 : AboveDiagonalIndex₃ (n + 1) → 𝕜) v)).val = v (Fin.last n) := by
  rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.superdiagonalSum_eq_sum, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have h1 : ∀ k : Fin n, (if h : (k.castSucc.castSucc : Fin (n + 2)).val + 1 < n + 2 then
      (uG (cat (0 : AboveDiagonalIndex₃ (n + 1) → 𝕜) v)).val k.castSucc.castSucc ⟨k.castSucc.castSucc.val + 1, h⟩ else 0) = 0 := fun k => by
    rw [dif_pos (by simp <;> omega)]
    have : (⟨k.castSucc.castSucc.val + 1, by simp <;> omega⟩ : Fin (n + 2)) = k.succ.castSucc := Fin.ext (by simp)
    rw [this, e11]
    first | done | (rw [uG0]; exact Matrix.one_apply_ne (fun h => by have := congrArg Fin.val h; simp at this))
  have h2 : (if h : ((Fin.last n).castSucc : Fin (n + 2)).val + 1 < n + 2 then
      (uG (cat (0 : AboveDiagonalIndex₃ (n + 1) → 𝕜) v)).val (Fin.last n).castSucc ⟨(Fin.last n).castSucc.val + 1, h⟩ else 0) = v (Fin.last n) := by
    rw [dif_pos (by simp)]
    have : (⟨(Fin.last n).castSucc.val + 1, by simp⟩ : Fin (n + 2)) = Fin.last (n + 1) := Fin.ext (by simp)
    rw [this, e12]
  simp only [h1, Finset.sum_const_zero, zero_add, h2]
  simp

theorem chi_aC (γ : ArchimedeanGL₃ K (n + 1)) (z : ArchimedeanColumn K (n + 1)) :
    LocalHarmonicAnalysis.StrongMultiplicityOne₂.genericUnipotentCharacter (uC (aC γ z)).1 = Circle.exp (2 * Real.pi * pr (lastRow₂ γ) z) := by
  have e1 : ∀ w, ((uC (aC γ z)).1.1 w).val = (uG (cat 0 ((aC γ z).1 w))).val := fun w => rfl
  have e2 : ∀ w, ((uC (aC γ z)).1.2 w).val = (uG (cat 0 ((aC γ z).2 w))).val := fun w => rfl
  simp only [LocalHarmonicAnalysis.StrongMultiplicityOne₂.genericUnipotentCharacter, e1, e2, superdiagonalSum_unitriangularOf_column]
  simp only [aC, Matrix.mulVec, dotProduct, pr, lastRow₂]

theorem aC_one (z : ArchimedeanColumn K N) : aC 1 z = z := by
  simp [aC]

theorem lastRow_one : lastRow₂ (1 : ArchimedeanGL₃ K (n + 1)) = ((fun _ => Pi.single (Fin.last n) 1, fun _ => Pi.single (Fin.last n) 1) : ArchimedeanColumn K (n + 1)) := by
  ext w i <;> simp [lastRow₂, Matrix.one_apply, Pi.single_apply, eq_comm]

theorem character_columnUnipotent (z : ArchimedeanColumn K (n + 1)) : LocalHarmonicAnalysis.StrongMultiplicityOne₂.genericUnipotentCharacter (uC z).1 = Circle.exp (2 * Real.pi * pr (lastRow₂ (1 : ArchimedeanGL₃ K (n + 1))) z) := by
  rw [← chi_aC, aC_one]

end ArchimedeanWhittakerTheory.JacquetIntegralInjectivity
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArchimedeanWhittakerTheory.JacquetIntegralInjectivity
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory.Jac
variable {K : Type} [Field K] [NumberField K] {n N : ℕ}

theorem cc_dec (z : ArchimedeanColumn K N) : z = (∑ w, ∑ i, (z.1 w i • ((Pi.single w (Pi.single i 1), 0) : ArchimedeanColumn K N))) +
    ∑ w, ∑ i, ((z.2 w i).re • ((0, Pi.single w (Pi.single i 1)) : ArchimedeanColumn K N) +
      (z.2 w i).im • ((0, Pi.single w (Pi.single i Complex.I)) : ArchimedeanColumn K N)) := by
  ext w i
  · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
  · simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply, Finset.sum_add_distrib, Complex.real_smul, mul_comm]
    rw [mul_comm Complex.I]; exact (Complex.re_add_im _).symm

theorem exists_dual_eq_two_pi_mul_pairing (L : StrongDual ℝ (ArchimedeanColumn K N)) : ∃ ξ : ArchimedeanColumn K N, ∀ z, L z = 2 * Real.pi * pr ξ z := by
  let a : RP K → Fin N → ℝ := fun w i => L ((Pi.single w (Pi.single i 1) : RP K → Fin N → ℝ), 0)
  let b : CP K → Fin N → ℝ := fun w i => L (0, (Pi.single w (Pi.single i 1) : CP K → Fin N → ℂ))
  let c : CP K → Fin N → ℝ := fun w i => L (0, (Pi.single w (Pi.single i Complex.I) : CP K → Fin N → ℂ))
  refine ⟨(fun w i => a w i / (2 * Real.pi), fun w i => ((b w i / (4 * Real.pi) : ℝ) : ℂ) -
    ((c w i / (4 * Real.pi) : ℝ) : ℂ) * Complex.I), fun z => ?_⟩
  have hp : (0 : ℝ) < Real.pi := Real.pi_pos
  conv_lhs => rw [cc_dec z]
  simp only [map_add, map_sum, map_smul, smul_eq_mul, pr, mul_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun i _ => ?_
    simp only [a]; field_simp
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [Complex.re_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [b, c, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_I_re, Complex.mul_I_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul]
    field_simp
    ring

def aL (γ : ArchimedeanGL₃ K N) : ArchimedeanColumn K N →ₗ[ℝ] ArchimedeanColumn K N where
  toFun := aC γ
  map_add' x y := by ext w i <;> simp [aC, Matrix.mulVec_add]
  map_smul' c x := by ext w i <;> simp [aC, Matrix.mulVec_smul]
theorem det_aL_ne_zero (γ : ArchimedeanGL₃ K N) : LinearMap.det (aL γ) ≠ 0 := by
  have e : aL γ ∘ₗ aL γ⁻¹ = LinearMap.id := LinearMap.ext fun z => aC_inv' γ z
  intro h0
  have := congrArg LinearMap.det e
  rw [LinearMap.det_comp, h0, zero_mul, LinearMap.det_id] at this
  exact zero_ne_one this
def aH (γ : ArchimedeanGL₃ K N) : ArchimedeanColumn K N ≃ₜ ArchimedeanColumn K N where
  toFun := aC γ
  invFun := aC γ⁻¹
  left_inv := aC_inv γ
  right_inv := aC_inv' γ
  continuous_toFun := aC_cont continuous_const continuous_id
  continuous_invFun := aC_cont continuous_const continuous_id

theorem cv (γ : ArchimedeanGL₃ K N) : ∃ c : ℝ, 0 < c ∧ ∀ F : ArchimedeanColumn K N → ℂ, ∫ z, F (aC γ z) = c • ∫ z, F z := by
  refine ⟨|(LinearMap.det (aL γ))⁻¹|, abs_pos.2 (inv_ne_zero (det_aL_ne_zero γ)), fun F => ?_⟩
  have e : Measure.map (aL γ) volume = ENNReal.ofReal |(LinearMap.det (aL γ))⁻¹| • (volume : Measure (ArchimedeanColumn K N)) :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume (det_aL_ne_zero γ)
  have e2 : ∫ z, F (aC γ z) = ∫ y, F y ∂Measure.map (aH γ).toMeasurableEquiv volume :=
    ((aH γ).toMeasurableEquiv.measurableEmbedding.integral_map F).symm
  rw [e2]
  have e3 : Measure.map (aH γ).toMeasurableEquiv (volume : Measure (ArchimedeanColumn K N)) = Measure.map (aL γ) volume := rfl
  rw [e3, e, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _)]

end ArchimedeanWhittakerTheory.JacquetIntegralInjectivity
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArchimedeanWhittakerTheory.JacquetIntegralInjectivity
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory.Jac
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular genericUnipotentCharacter)
variable {K : Type} [Field K] [NumberField K] {N : ℕ}

def SectionDecayAlongBigCell (K : Type) [Field K] [NumberField K] (m : ℕ) : Prop := ∀ M : ℝ, 0 ≤ M → ∀ (e : RP K → Fin m → ℕ)
  (l : CP K → Fin m → ℤ) (μ : ArchimedeanWhittakerTheory.Par K m) (f : ArchimedeanGL₃ K m → ℂ), ArchimedeanWhittakerTheory.Cone M μ → ArchimedeanWhittakerTheory.Sect e l μ f →
    ∃ (C : ℝ) (r : ℕ), 0 ≤ C ∧ ∀ (Y : ArchimedeanUnipotentCoordinates K m) (g : ArchimedeanGL₃ K m), ‖f (ArchimedeanAntidiagonal K m * unipotentOfCoordinates₃ Y * g)‖ ≤ C * ArchimedeanWhittakerTheory.ht g ^ r * (1 + ‖Y‖) ^ (-M)

theorem norm_aC_le (x : ArchimedeanGL₃ K N) (z : ArchimedeanColumn K N) : ‖aC x z‖ ≤ ‖rI x‖ * ‖z‖ := by
  have hx : 0 ≤ ‖rI x‖ * ‖z‖ := by positivity
  refine norm_prod_le_iff.2 ⟨?_, ?_⟩
  · refine (pi_norm_le_iff_of_nonneg hx).2 fun w => ?_
    show ‖(x.1 w).val *ᵥ z.1 w‖ ≤ _
    have a : ‖(x.1 w).val‖ ≤ ‖rI x‖ := (norm_le_pi_norm (rI x).1 w).trans (norm_fst_le (rI x))
    have b : ‖z.1 w‖ ≤ ‖z‖ := (norm_le_pi_norm z.1 w).trans (norm_fst_le z)
    exact (Matrix.linfty_opNorm_mulVec _ _).trans (mul_le_mul a b (norm_nonneg _) (norm_nonneg _))
  · refine (pi_norm_le_iff_of_nonneg hx).2 fun w => ?_
    show ‖(x.2 w).val *ᵥ z.2 w‖ ≤ _
    have a : ‖(x.2 w).val‖ ≤ ‖rI x‖ := (norm_le_pi_norm (rI x).2 w).trans (norm_snd_le (rI x))
    have b : ‖z.2 w‖ ≤ ‖z‖ := (norm_le_pi_norm z.2 w).trans (norm_snd_le z)
    exact (Matrix.linfty_opNorm_mulVec _ _).trans (mul_le_mul a b (norm_nonneg _) (norm_nonneg _))

theorem norm_le_norm_appendColumn_zero (z : ArchimedeanColumn K N) : ‖z‖ ≤ ‖archimedeanAppendColumnEquiv ((0 : ArchimedeanUnipotentCoordinates K N), z)‖ := by
  refine norm_prod_le_iff.2 ⟨(pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun w => ?_,
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun w => ?_⟩
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    have e : z.1 w i = (archimedeanAppendColumnEquiv ((0 : ArchimedeanUnipotentCoordinates K N), z)).1 w ⟨(i.castSucc, Fin.last N), Fin.castSucc_lt_last i⟩ := by
      have := congrFun (lastColumn_appendColumn ((0 : ArchimedeanUnipotentCoordinates K N).1 w) (z.1 w)) i
      exact this.symm
    rw [e]
    exact (norm_le_pi_norm _ _).trans ((norm_le_pi_norm _ w).trans (norm_fst_le _))
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    have e : z.2 w i = (archimedeanAppendColumnEquiv ((0 : ArchimedeanUnipotentCoordinates K N), z)).2 w ⟨(i.castSucc, Fin.last N), Fin.castSucc_lt_last i⟩ := by
      have := congrFun (lastColumn_appendColumn ((0 : ArchimedeanUnipotentCoordinates K N).2 w) (z.2 w)) i
      exact this.symm
    rw [e]
    exact (norm_le_pi_norm _ _).trans ((norm_le_pi_norm _ w).trans (norm_snd_le _))

theorem columnUnipotent_eq_appendColumn_zero (z : ArchimedeanColumn K N) : (uC z).1 = unipotentOfCoordinates₃ (archimedeanAppendColumnEquiv ((0 : ArchimedeanUnipotentCoordinates K N), z)) := rfl
theorem continuous_archimedeanColumnUnipotent : Continuous fun z : ArchimedeanColumn K N => (uC z).1 := by
  have : (fun z : ArchimedeanColumn K N => (uC z).1) = fun z => unipotentOfCoordinates₃ (archimedeanAppendColumnEquiv ((0 : ArchimedeanUnipotentCoordinates K N), z)) := rfl
  rw [this]
  exact continuous_uY.comp ((LinearMap.continuous_of_finiteDimensional archimedeanAppendColumnEquiv.toLinearMap).comp
    (continuous_const.prodMk continuous_id))

theorem continuous_toMatrixAlgebra {m : ℕ} : Continuous (rI : ArchimedeanGL₃ K m → ArchimedeanMatrixAlgebra₂ K m) := (LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (RP K) (CP K) m).emb.continuous
theorem ht_cont' {m : ℕ} : Continuous (ArchimedeanWhittakerTheory.ht : ArchimedeanGL₃ K m → ℝ) := by
  unfold ArchimedeanWhittakerTheory.ht
  exact (continuous_const.add (continuous_norm.comp continuous_toMatrixAlgebra)).add (continuous_norm.comp (continuous_toMatrixAlgebra.comp continuous_inv))

def P (f : ArchimedeanGL₃ K (N + 1) → ℂ) (x : ArchimedeanGL₃ K N) (z : ArchimedeanColumn K N) : ℂ := f (ArchimedeanAntidiagonal K (N + 1) * archimedeanEmbedding (Nat.le_succ N) x * (uC z).1)

theorem P_cont {f : ArchimedeanGL₃ K (N + 1) → ℂ} (hf : Continuous f) : Continuous fun p : ArchimedeanGL₃ K N × ArchimedeanColumn K N => P f p.1 p.2 :=
  hf.comp ((continuous_const.mul ((continuous_archimedeanEmbedding₂ _).comp continuous_fst)).mul (continuous_archimedeanColumnUnipotent.comp continuous_snd))

variable {f : ArchimedeanGL₃ K (N + 1) → ℂ} {C M : ℝ} {r : ℕ}

theorem P_bd (hb : ∀ Y g, ‖f (ArchimedeanAntidiagonal K (N + 1) * unipotentOfCoordinates₃ Y * g)‖ ≤ C * ArchimedeanWhittakerTheory.ht g ^ r * (1 + ‖Y‖) ^ (-M)) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (x : ArchimedeanGL₃ K N) (z : ArchimedeanColumn K N) :
    ‖P f x z‖ ≤ C * ArchimedeanWhittakerTheory.ht (archimedeanEmbedding (Nat.le_succ N) x) ^ r * (max 1 ‖rI x⁻¹‖) ^ M * (1 + ‖z‖) ^ (-M) := by
  have e : ArchimedeanAntidiagonal K (N + 1) * archimedeanEmbedding (Nat.le_succ N) x * (uC z).1 =
      ArchimedeanAntidiagonal K (N + 1) * unipotentOfCoordinates₃ (archimedeanAppendColumnEquiv ((0 : ArchimedeanUnipotentCoordinates K N), aC x z)) * archimedeanEmbedding (Nat.le_succ N) x := by
    rw [mul_assoc, archimedeanEmbedding_mul_columnUnipotent, ← mul_assoc]; rfl
  rw [P, e]
  refine (hb _ _).trans ?_
  set Y := archimedeanAppendColumnEquiv ((0 : ArchimedeanUnipotentCoordinates K N), aC x z)
  set m := max 1 ‖rI x⁻¹‖
  have hm1 : 1 ≤ m := le_max_left _ _
  have h1 : ‖z‖ ≤ ‖rI x⁻¹‖ * ‖Y‖ := by
    have := norm_aC_le x⁻¹ (aC x z)
    rw [aC_inv] at this
    exact this.trans (mul_le_mul_of_nonneg_left (norm_le_norm_appendColumn_zero _) (norm_nonneg _))
  have h2 : 1 + ‖z‖ ≤ m * (1 + ‖Y‖) := by
    have : ‖rI x⁻¹‖ * ‖Y‖ ≤ m * ‖Y‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
    nlinarith
  have hz : 0 < 1 + ‖z‖ := by positivity
  have hmpos : 0 < m := lt_of_lt_of_le one_pos hm1
  have h3 : (1 + ‖Y‖) ^ (-M) ≤ m ^ M * (1 + ‖z‖) ^ (-M) := by
    have := Real.rpow_le_rpow_of_nonpos (div_pos hz hmpos) ((div_le_iff₀ hmpos).2 (by nlinarith : 1 + ‖z‖ ≤ (1 + ‖Y‖) * m)) (neg_nonpos.2 hM)
    refine this.trans (le_of_eq ?_)
    rw [Real.div_rpow hz.le hmpos.le, Real.rpow_neg hmpos.le, div_inv_eq_mul, mul_comm]
  have h4 : 0 ≤ C * ArchimedeanWhittakerTheory.ht (archimedeanEmbedding (Nat.le_succ N) x) ^ r := mul_nonneg hC (pow_nonneg (by unfold ArchimedeanWhittakerTheory.ht; positivity) _)
  calc C * ArchimedeanWhittakerTheory.ht (archimedeanEmbedding (Nat.le_succ N) x) ^ r * (1 + ‖Y‖) ^ (-M)
      ≤ C * ArchimedeanWhittakerTheory.ht (archimedeanEmbedding (Nat.le_succ N) x) ^ r * (m ^ M * (1 + ‖z‖) ^ (-M)) := mul_le_mul_of_nonneg_left h3 h4
    _ = _ := by ring

end ArchimedeanWhittakerTheory.JacquetIntegralInjectivity
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArchimedeanWhittakerTheory.JacquetIntegralInjectivity
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory.Jac
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular genericUnipotentCharacter)
variable {K : Type} [Field K] [NumberField K] {N : ℕ}
variable {f : ArchimedeanGL₃ K (N + 1) → ℂ} {C M : ℝ} {r : ℕ}
  (hf : Continuous f) (hb : ∀ Y g, ‖f (ArchimedeanAntidiagonal K (N + 1) * unipotentOfCoordinates₃ Y * g)‖ ≤ C * ArchimedeanWhittakerTheory.ht g ^ r * (1 + ‖Y‖) ^ (-M))
  (hC : 0 ≤ C) (hM0 : 0 ≤ M) (hM : (Module.finrank ℝ (ArchimedeanColumn K N) : ℝ) < M)
include hf hb hC hM0 hM

theorem P_int (x : ArchimedeanGL₃ K N) : Integrable (P f x) :=
  Integrable.mono' ((integrable_one_add_norm hM).const_mul (C * ArchimedeanWhittakerTheory.ht (archimedeanEmbedding (Nat.le_succ N) x) ^ r * (max 1 ‖rI x⁻¹‖) ^ M))
    ((P_cont hf).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (.of_forall fun z => P_bd hb hC hM0 x z)

theorem Pψ_int (x : ArchimedeanGL₃ K N) {ψ : ArchimedeanColumn K N → ℂ} (hψ : Continuous ψ) (h1 : ∀ z, ‖ψ z‖ ≤ 1) :
    Integrable (fun z => P f x z * ψ z) :=
  (P_int hf hb hC hM0 hM x).mul_bdd hψ.aestronglyMeasurable (.of_forall h1)

theorem continuous_integral_column_mul_bounded {ψ : ArchimedeanColumn K N → ℂ} (hψ : Continuous ψ) (h1 : ∀ z, ‖ψ z‖ ≤ 1) :
    Continuous fun x : ArchimedeanGL₃ K N => ∫ z, P f x z * ψ z := by
  refine continuous_iff_continuousAt.2 fun x0 => ?_
  obtain ⟨H, hH⟩ : ∃ H, H = ArchimedeanWhittakerTheory.ht (archimedeanEmbedding (Nat.le_succ N) x0) + 1 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = ‖rI x0⁻¹‖ + 1 := ⟨_, rfl⟩
  have hht0 : 0 ≤ ArchimedeanWhittakerTheory.ht (archimedeanEmbedding (Nat.le_succ N) x0) := by unfold ArchimedeanWhittakerTheory.ht; positivity
  have hH1 : 1 ≤ H := by rw [hH]; linarith
  have ev1 : ∀ᶠ x in 𝓝 x0, ArchimedeanWhittakerTheory.ht (archimedeanEmbedding (Nat.le_succ N) x) < H :=
    ((ht_cont'.comp (continuous_archimedeanEmbedding₂ _)).tendsto x0).eventually_lt_const (by rw [hH]; exact lt_add_one _)
  have ev2 : ∀ᶠ x in 𝓝 x0, ‖rI x⁻¹‖ < B :=
    ((continuous_norm.comp (continuous_toMatrixAlgebra.comp continuous_inv)).tendsto x0).eventually_lt_const (by rw [hB]; exact lt_add_one _)
  refine continuousAt_of_dominated (bound := fun z => C * H ^ r * (max 1 B) ^ M * (1 + ‖z‖) ^ (-M))
    (.of_forall fun x => (Pψ_int hf hb hC hM0 hM x hψ h1).aestronglyMeasurable) ?_
    ((integrable_one_add_norm hM).const_mul _) (.of_forall fun z => ?_)
  · refine (ev1.and ev2).mono fun x hx => .of_forall fun z => ?_
    have hht : 0 ≤ ArchimedeanWhittakerTheory.ht (archimedeanEmbedding (Nat.le_succ N) x) := by unfold ArchimedeanWhittakerTheory.ht; positivity
    have a1 : ArchimedeanWhittakerTheory.ht (archimedeanEmbedding (Nat.le_succ N) x) ^ r ≤ H ^ r := pow_le_pow_left₀ hht hx.1.le _
    have a2 : (max 1 ‖rI x⁻¹‖) ^ M ≤ (max 1 B) ^ M :=
      Real.rpow_le_rpow (by positivity) (max_le_max le_rfl hx.2.le) hM0
    have a3 : 0 ≤ (1 + ‖z‖) ^ (-M) := Real.rpow_nonneg (by positivity) _
    rw [norm_mul]
    calc ‖P f x z‖ * ‖ψ z‖ ≤ ‖P f x z‖ * 1 := mul_le_mul_of_nonneg_left (h1 z) (norm_nonneg _)
      _ ≤ C * ArchimedeanWhittakerTheory.ht (archimedeanEmbedding (Nat.le_succ N) x) ^ r * (max 1 ‖rI x⁻¹‖) ^ M * (1 + ‖z‖) ^ (-M) := by
          rw [mul_one]; exact P_bd hb hC hM0 x z
      _ ≤ C * H ^ r * (max 1 B) ^ M * (1 + ‖z‖) ^ (-M) := by
          have hH0 : 0 ≤ H := by linarith
          have b1 : C * ArchimedeanWhittakerTheory.ht (archimedeanEmbedding (Nat.le_succ N) x) ^ r ≤ C * H ^ r := mul_le_mul_of_nonneg_left a1 hC
          have b2 : 0 ≤ (max 1 ‖rI x⁻¹‖) ^ M := Real.rpow_nonneg (le_trans zero_le_one (le_max_left _ _)) _
          have b3 : 0 ≤ C * H ^ r := mul_nonneg hC (pow_nonneg hH0 _)
          exact mul_le_mul_of_nonneg_right (mul_le_mul b1 a2 b2 b3) a3
  · exact (((P_cont hf).comp (continuous_id.prodMk continuous_const)).mul continuous_const).continuousAt

omit hf hb hC hM0 hM in
theorem continuous_columnPairing_left (z : ArchimedeanColumn K N) : Continuous fun ξ : ArchimedeanColumn K N => pr ξ z := by
  unfold pr; fun_prop
omit hf hb hC hM0 hM in
theorem continuous_pr_right (ξ : ArchimedeanColumn K N) : Continuous fun z : ArchimedeanColumn K N => pr ξ z := by
  unfold pr; fun_prop

theorem cont_ξ (x : ArchimedeanGL₃ K N) :
    Continuous fun ξ : ArchimedeanColumn K N => ∫ z, P f x z * (Circle.exp (2 * Real.pi * pr ξ z) : ℂ) := by
  refine continuous_of_dominated (bound := fun z => ‖P f x z‖) (fun ξ => ?_) (fun ξ => .of_forall fun z => ?_)
    (P_int hf hb hC hM0 hM x).norm (.of_forall fun z => ?_)
  · have := continuous_pr_right ξ
    exact (P_int hf hb hC hM0 hM x).1.mul (by fun_prop : Continuous fun z => (Circle.exp (2 * Real.pi * pr ξ z) : ℂ)).aestronglyMeasurable
  · rw [norm_mul, Circle.norm_coe, mul_one]
  · have := continuous_columnPairing_left z
    exact continuous_const.mul (by fun_prop : Continuous fun ξ => (Circle.exp (2 * Real.pi * pr ξ z) : ℂ))

theorem P_zero' (x : ArchimedeanGL₃ K N) (L : StrongDual ℝ (ArchimedeanColumn K N)) (h : ∀ ξ, ∫ z, P f x z * (Circle.exp (2 * Real.pi * pr ξ z) : ℂ) = 0) : ∫ z, P f x z * Complex.exp (L z * Complex.I) = 0 := by
  obtain ⟨ξ, hξ⟩ := exists_dual_eq_two_pi_mul_pairing L
  have e : (fun z => P f x z * Complex.exp (L z * Complex.I)) = fun z => P f x z * (Circle.exp (2 * Real.pi * pr ξ z) : ℂ) :=
    funext fun z => by rw [hξ, Circle.coe_exp]
  rw [e]; exact h ξ

theorem P_zero (x : ArchimedeanGL₃ K N) (h : ∀ ξ, ∫ z, P f x z * (Circle.exp (2 * Real.pi * pr ξ z) : ℂ) = 0) : P f x = 0 := by
  have hi : Integrable (P f x) := P_int hf hb hC hM0 hM x
  have hc : Continuous (P f x) := by
    show Continuous fun z : ArchimedeanColumn K N => f (ArchimedeanAntidiagonal K (N + 1) * archimedeanEmbedding (Nat.le_succ N) x * (uC z).1)
    exact hf.comp (continuous_const.mul continuous_archimedeanColumnUnipotent)
  exact four_zero hi hc fun L => P_zero' hf hb hC hM0 hM x L h
end ArchimedeanWhittakerTheory.JacquetIntegralInjectivity
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArchimedeanWhittakerTheory.JacquetIntegralInjectivity
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory.Jac
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

section loc
variable {𝕜 : Type} [RCLike 𝕜]
def mkR (v : Fin (n + 1) → 𝕜) : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜 :=
  of fun i j => if i = Fin.last n then v j else (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) i j
theorem det_withLastRow (v : Fin (n + 1) → 𝕜) : (mkR v).det = v (Fin.last n) := by
  rw [Matrix.det_of_isLowerTriangular]
  · rw [Fin.prod_univ_castSucc]
    simp [mkR, Fin.castSucc_ne_last]
  · intro i j hij
    have hij' : i < j := hij
    have hi : i ≠ Fin.last n := fun h => by rw [h] at hij'; exact absurd hij' (not_lt.2 (Fin.le_last j))
    simp [mkR, hi, Matrix.one_apply_ne hij'.ne]
def gR (v : Fin (n + 1) → 𝕜) (hv : v (Fin.last n) ≠ 0) : GL (Fin (n + 1)) 𝕜 :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (mkR v) (by rw [det_withLastRow]; exact hv)
theorem glWithLastRow_last (v : Fin (n + 1) → 𝕜) (hv) : (gR v hv).val (Fin.last n) = v := funext fun j => by
  simp [gR, mkR, Matrix.GeneralLinearGroup.mkOfDetNeZero]
end loc

theorem exists_lrow_eq_of_last_ne_zero (ξ : ArchimedeanColumn K (n + 1)) (h1 : ∀ w, ξ.1 w (Fin.last n) ≠ 0) (h2 : ∀ w, ξ.2 w (Fin.last n) ≠ 0) :
    ∃ γ : ArchimedeanGL₃ K (n + 1), lastRow₂ γ = ξ :=
  ⟨(fun w => gR (ξ.1 w) (h1 w), fun w => gR (ξ.2 w) (h2 w)),
    Prod.ext (funext fun w => glWithLastRow_last _ (h1 w)) (funext fun w => glWithLastRow_last _ (h2 w))⟩

theorem ev_ne (p : ℝ) : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ≠ p := by
  by_cases hp : p = 0
  · subst hp; exact eventually_mem_nhdsWithin
  · exact (eventually_ne_nhds (Ne.symm hp)).filter_mono nhdsWithin_le_nhds

theorem row_dense {Φ : ArchimedeanColumn K (n + 1) → ℂ} (hΦ : Continuous Φ)
    (h : ∀ ξ : ArchimedeanColumn K (n + 1), (∀ w, ξ.1 w (Fin.last n) ≠ 0) → (∀ w, ξ.2 w (Fin.last n) ≠ 0) → Φ ξ = 0) (ξ : ArchimedeanColumn K (n + 1)) :
    Φ ξ = 0 := by
  let e : ArchimedeanColumn K (n + 1) := lastRow₂ (1 : ArchimedeanGL₃ K (n + 1))
  have e1 : ∀ w, e.1 w (Fin.last n) = 1 := fun w => by simp [e, lastRow₂]
  have e2 : ∀ w, e.2 w (Fin.last n) = 1 := fun w => by simp [e, lastRow₂]
  let g : ℝ → ℂ := fun t => Φ (ξ + t • e)
  have hg : Continuous g := hΦ.comp (continuous_const.add (continuous_id.smul continuous_const))
  have ev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), g t = 0 := by
    have a1 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ w, t ≠ -ξ.1 w (Fin.last n) := eventually_all.2 fun w => ev_ne _
    have a2 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ w, t ≠ (-ξ.2 w (Fin.last n)).re := eventually_all.2 fun w => ev_ne _
    filter_upwards [a1, a2] with t ht1 ht2
    refine h _ (fun w => ?_) (fun w => ?_)
    · show ξ.1 w (Fin.last n) + t * e.1 w (Fin.last n) ≠ 0
      rw [e1, mul_one]; intro h0; exact ht1 w (by linarith)
    · show ξ.2 w (Fin.last n) + t • e.2 w (Fin.last n) ≠ 0
      rw [e2, Complex.real_smul, mul_one]; intro h0
      apply ht2 w
      have : (t : ℂ) = -ξ.2 w (Fin.last n) := by rw [← sub_eq_zero, sub_neg_eq_add, add_comm]; exact h0
      rw [← this, Complex.ofReal_re]
  have t1 : Tendsto g (𝓝[≠] 0) (𝓝 (g 0)) := (hg.tendsto 0).mono_left nhdsWithin_le_nhds
  have t2 : Tendsto g (𝓝[≠] 0) (𝓝 0) := tendsto_const_nhds.congr' (ev.mono fun t ht => ht.symm)
  have := tendsto_nhds_unique t1 t2
  simpa [g] using this

end ArchimedeanWhittakerTheory.JacquetIntegralInjectivity
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArchimedeanWhittakerTheory.JacquetIntegralInjectivity
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory.Jac
open SymplecticTransfer (Jn Jn_val)
variable {K : Type} [Field K] [NumberField K] {N : ℕ}

section loc
variable {𝕜 : Type} [RCLike 𝕜]
def LowerLeftBlock₃ (g : Matrix (Fin (N + 1)) (Fin (N + 1)) 𝕜) : Matrix (Fin N) (Fin N) 𝕜 := of fun k l => g k.succ l.castSucc

theorem rows_tri {g h : GL (Fin (N + 1)) 𝕜} (e : ∀ (k : Fin N) j, g.val k.succ j = h.val k.succ j) :
    (g * h⁻¹).val.BlockTriangular id := by
  intro i j hji
  induction i using Fin.cases with
  | zero => exact absurd hji (Fin.not_lt_zero _)
  | succ k =>
    have : (g * h⁻¹).val k.succ j = (h * h⁻¹).val k.succ j := by
      simp only [Units.val_mul, Matrix.mul_apply, e]
    rw [this, mul_inv_cancel, Units.val_one]
    exact Matrix.one_apply_ne (ne_of_gt hji)

theorem J_mul (M : Matrix (Fin (N + 1)) (Fin (N + 1)) 𝕜) (i j) : ((Jn (N + 1) 𝕜).val * M) i j = M i.rev j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i.rev]
  · rw [Jn_val, if_pos rfl, one_mul]
  · intro b _ hb; rw [Jn_val, if_neg hb, zero_mul]
  · simp

theorem mirabolic_castSucc_castSucc (x : GL (Fin N) 𝕜) (v : Fin N → 𝕜) (r l : Fin N) :
    (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb (Nat.le_succ N) x * uG (cat (0 : AboveDiagonalIndex₃ N → 𝕜) v)).val r.castSucc l.castSucc = x.val r l := by
  simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_castSucc, e11, e12, e21, e22, blockEmbedding_castSucc_castSucc, blockEmbedding_castSucc_last, blockEmbedding_last_castSucc, blockEmbedding_last_last, uG0,
    Matrix.one_apply]
theorem embed_mul_unipotent_last_column (x : GL (Fin N) 𝕜) (v : Fin N → 𝕜) (r : Fin N) :
    (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb (Nat.le_succ N) x * uG (cat (0 : AboveDiagonalIndex₃ N → 𝕜) v)).val r.castSucc (Fin.last N) = (x.val *ᵥ v) r := by
  simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_castSucc, e11, e12, e21, e22, blockEmbedding_castSucc_castSucc, blockEmbedding_castSucc_last, blockEmbedding_last_castSucc, blockEmbedding_last_last, uG0,
    Matrix.one_apply, Matrix.mulVec, dotProduct]

theorem big_loc (g : GL (Fin (N + 1)) 𝕜) (hA : (LowerLeftBlock₃ g.val).det ≠ 0) : ∃ (x : GL (Fin N) 𝕜) (v : Fin N → 𝕜),
    (g * (Jn (N + 1) 𝕜 * LocalHarmonicAnalysis.MirabolicRankinSelberg.emb (Nat.le_succ N) x * uG (cat (0 : AboveDiagonalIndex₃ N → 𝕜) v))⁻¹).val.BlockTriangular id := by
  let A : GL (Fin N) 𝕜 := Matrix.GeneralLinearGroup.mkOfDetNeZero (LowerLeftBlock₃ g.val) hA
  let x : GL (Fin N) 𝕜 := Jn N 𝕜 * A
  let c : Fin N → 𝕜 := fun r => g.val r.rev.succ (Fin.last N)
  refine ⟨x, (x⁻¹).val *ᵥ c, rows_tri fun k j => ?_⟩
  have hx : ∀ r l, x.val r l = g.val r.rev.succ l.castSucc := fun r l => by
    show ((Jn N 𝕜).val * (LowerLeftBlock₃ g.val)) r l = _
    rw [Matrix.mul_apply, Finset.sum_eq_single r.rev]
    · rw [Jn_val, if_pos rfl, one_mul]; rfl
    · intro b _ hb; rw [Jn_val, if_neg hb, zero_mul]
    · simp
  have hxv : x.val *ᵥ ((x⁻¹).val *ᵥ c) = c := by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
  rw [mul_assoc, Units.val_mul, J_mul, Fin.rev_succ]
  induction j using Fin.lastCases with
  | last => rw [embed_mul_unipotent_last_column, hxv]; simp [c]
  | cast l => rw [mirabolic_castSucc_castSucc, hx, Fin.rev_rev]
end loc

theorem antidiagonal_embedding_column_fst (x : ArchimedeanGL₃ K N) (z : ArchimedeanColumn K N) (w) : (ArchimedeanAntidiagonal K (N + 1) * archimedeanEmbedding (Nat.le_succ N) x * (uC z).1).1 w =
    Jn (N + 1) ℝ * LocalHarmonicAnalysis.MirabolicRankinSelberg.emb (Nat.le_succ N) (x.1 w) * uG (cat 0 (z.1 w)) := by
  simp only [Prod.fst_mul, Pi.mul_apply, JI_fst_eq_Jn_real, RankinSelbergTheory.LocalIntegrandEulerProduct.archimedeanEmbedding_fst]; rfl
theorem antidiagonal_embedding_column_snd (x : ArchimedeanGL₃ K N) (z : ArchimedeanColumn K N) (w) : (ArchimedeanAntidiagonal K (N + 1) * archimedeanEmbedding (Nat.le_succ N) x * (uC z).1).2 w =
    Jn (N + 1) ℂ * LocalHarmonicAnalysis.MirabolicRankinSelberg.emb (Nat.le_succ N) (x.2 w) * uG (cat 0 (z.2 w)) := by
  simp only [Prod.snd_mul, Pi.mul_apply, JI_snd_eq_Jn_complex, RankinSelbergTheory.LocalIntegrandEulerProduct.archimedeanEmbedding_snd]; rfl

theorem van_cell {e : RP K → Fin (N + 1) → ℕ} {l : CP K → Fin (N + 1) → ℤ} {μ : ArchimedeanWhittakerTheory.Par K (N + 1)} {f : ArchimedeanGL₃ K (N + 1) → ℂ}
    (hf : ArchimedeanWhittakerTheory.Sect e l μ f) (h0 : ∀ x z, P f x z = 0) (g : ArchimedeanGL₃ K (N + 1))
    (h1 : ∀ w, (LowerLeftBlock₃ (g.1 w).val).det ≠ 0) (h2 : ∀ w, (LowerLeftBlock₃ (g.2 w).val).det ≠ 0) : f g = 0 := by
  choose x1 v1 hb1 using fun w => big_loc (g.1 w) (h1 w)
  choose x2 v2 hb2 using fun w => big_loc (g.2 w) (h2 w)
  let x : ArchimedeanGL₃ K N := (x1, x2)
  let z : ArchimedeanColumn K N := (v1, v2)
  let h := ArchimedeanAntidiagonal K (N + 1) * archimedeanEmbedding (Nat.le_succ N) x * (uC z).1
  have hB : ArchimedeanWhittakerTheory.InArchimedeanBorel (g * h⁻¹) := ⟨fun w => by
      show ((g.1 w) * (h.1 w)⁻¹).val.BlockTriangular id
      rw [antidiagonal_embedding_column_fst]; exact hb1 w, fun w => by
      show ((g.2 w) * (h.2 w)⁻¹).val.BlockTriangular id
      rw [antidiagonal_embedding_column_snd]; exact hb2 w⟩
  have := hf.2 (g * h⁻¹) h hB
  rw [inv_mul_cancel_right] at this
  rw [this]
  have : f h = 0 := h0 x z
  rw [this, mul_zero]

end ArchimedeanWhittakerTheory.JacquetIntegralInjectivity
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArchimedeanWhittakerTheory.JacquetIntegralInjectivity
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory.Jac
variable {K : Type} [Field K] [NumberField K] {N : ℕ}

section loc
variable {𝕜 : Type} [RCLike 𝕜]
def SubdiagonalOnes (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) 𝕜 := of fun i j => if i.val = j.val + 1 then 1 else 0
theorem BL_add_smul_Em (g : Matrix (Fin (N + 1)) (Fin (N + 1)) 𝕜) (t : 𝕜) : LowerLeftBlock₃ (g + t • SubdiagonalOnes N) = LowerLeftBlock₃ g + t • 1 := by
  ext k l
  simp [LowerLeftBlock₃, SubdiagonalOnes, Matrix.one_apply, Fin.ext_iff]

theorem ev_det (A : Matrix (Fin N) (Fin N) 𝕜) : ∀ᶠ t : ℝ in 𝓝[≠] 0, (A + (t : 𝕜) • 1).det ≠ 0 := by
  let p := Matrix.charpoly (-A)
  have hp : p ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have e : ∀ t : 𝕜, (A + t • 1).det = p.eval t := fun t => by
    rw [Matrix.eval_charpoly]
    congr 1
    ext i j
    by_cases h : i = j
    · subst h; simp [Matrix.scalar_apply, add_comm]
    · simp [Matrix.scalar_apply, Matrix.one_apply_ne h, Matrix.diagonal_apply_ne _ h]
  have ev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ s ∈ p.roots.toFinset, t ≠ RCLike.re s :=
    (Filter.eventually_all_finset _).2 fun s _ => ev_ne _
  refine ev.mono fun t ht h0 => ?_
  have hr : (t : 𝕜) ∈ p.roots.toFinset := Multiset.mem_toFinset.2 ((Polynomial.mem_roots hp).2 (by
    rw [Polynomial.IsRoot, ← e]; exact h0))
  exact ht _ hr (by simp)

theorem eventually_det_add_subdiagonalOnes_ne_zero (g : GL (Fin (N + 1)) 𝕜) : ∀ᶠ t : ℝ in 𝓝 0, (g.val + (t : 𝕜) • SubdiagonalOnes N).det ≠ 0 := by
  have h1 : Continuous fun t : ℝ => g.val + (t : 𝕜) • SubdiagonalOnes N :=
    by fun_prop
  have hc : Continuous fun t : ℝ => (g.val + (t : 𝕜) • SubdiagonalOnes N).det := h1.matrix_det
  have h0 : (g.val + ((0 : ℝ) : 𝕜) • SubdiagonalOnes N).det ≠ 0 := by
    simpa using (Matrix.isUnits_det_units g).ne_zero
  exact hc.continuousAt.eventually_ne h0
end loc

def Ok (g : ArchimedeanGL₃ K (N + 1)) (t : ℝ) : Prop :=
  (∀ w, ((g.1 w).val + ((t : ℝ) : ℝ) • SubdiagonalOnes N).det ≠ 0) ∧ ∀ w, ((g.2 w).val + (t : ℂ) • SubdiagonalOnes N).det ≠ 0
open Classical in
def pt (g : ArchimedeanGL₃ K (N + 1)) (t : ℝ) : ArchimedeanGL₃ K (N + 1) :=
  if h : Ok g t then (fun w => Matrix.GeneralLinearGroup.mkOfDetNeZero _ (h.1 w),
    fun w => Matrix.GeneralLinearGroup.mkOfDetNeZero _ (h.2 w)) else g

theorem pt_fst {g : ArchimedeanGL₃ K (N + 1)} {t : ℝ} (h : Ok g t) (w) : ((pt g t).1 w).val = (g.1 w).val + ((t : ℝ) : ℝ) • SubdiagonalOnes N := by
  simp only [pt, dif_pos h]; rfl
theorem pt_snd {g : ArchimedeanGL₃ K (N + 1)} {t : ℝ} (h : Ok g t) (w) : ((pt g t).2 w).val = (g.2 w).val + (t : ℂ) • SubdiagonalOnes N := by
  simp only [pt, dif_pos h]; rfl

theorem van_all {f : ArchimedeanGL₃ K (N + 1) → ℂ} (hf : Continuous f)
    (hc : ∀ g : ArchimedeanGL₃ K (N + 1), (∀ w, (LowerLeftBlock₃ (g.1 w).val).det ≠ 0) → (∀ w, (LowerLeftBlock₃ (g.2 w).val).det ≠ 0) → f g = 0) : f = 0 := by
  funext g
  have ok : ∀ᶠ t in 𝓝[≠] (0 : ℝ), Ok g t ∧ (∀ w, (LowerLeftBlock₃ (g.1 w).val + ((t : ℝ) : ℝ) • 1).det ≠ 0) ∧
      ∀ w, (LowerLeftBlock₃ (g.2 w).val + (t : ℂ) • 1).det ≠ 0 := by
    have a1 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), Ok g t :=
      (Filter.eventually_all.2 (fun w => eventually_det_add_subdiagonalOnes_ne_zero (g.1 w))).and (Filter.eventually_all.2 (fun w => eventually_det_add_subdiagonalOnes_ne_zero (g.2 w)))
        |>.filter_mono nhdsWithin_le_nhds
    exact a1.and ((Filter.eventually_all.2 fun w => ev_det _).and (Filter.eventually_all.2 fun w => ev_det _))
  have z : ∀ᶠ t in 𝓝[≠] (0 : ℝ), f (pt g t) = 0 := ok.mono fun t ht => by
    have c1 : ∀ w, (LowerLeftBlock₃ ((pt g t).1 w).val).det ≠ 0 := fun w => by
      rw [pt_fst ht.1, BL_add_smul_Em]; exact ht.2.1 w
    have c2 : ∀ w, (LowerLeftBlock₃ ((pt g t).2 w).val).det ≠ 0 := fun w => by
      rw [pt_snd ht.1, BL_add_smul_Em]; exact ht.2.2 w
    exact hc (pt g t) c1 c2
  have M : Continuous fun t : ℝ => ((fun w => (g.1 w).val + ((t : ℝ) : ℝ) • SubdiagonalOnes N,
      fun w => (g.2 w).val + (t : ℂ) • SubdiagonalOnes N) : ArchimedeanMatrixAlgebra₂ K (N + 1)) :=
    Continuous.prodMk (continuous_pi fun w => continuous_const.add (continuous_id.smul continuous_const))
      (continuous_pi fun w => continuous_const.add (Complex.continuous_ofReal.smul continuous_const))
  have tr : Tendsto (fun t => rI (pt g t)) (𝓝[≠] 0) (𝓝 (rI g)) := by
    have h0 : ((fun w => (g.1 w).val + (((0 : ℝ)) : ℝ) • SubdiagonalOnes N, fun w => (g.2 w).val + ((0 : ℝ) : ℂ) • SubdiagonalOnes N) :
        ArchimedeanMatrixAlgebra₂ K (N + 1)) = rI g := by
      simp only [Complex.ofReal_zero, zero_smul, add_zero]; rfl
    refine ((M.tendsto 0).mono_left nhdsWithin_le_nhds).congr' ?_ |>.trans (le_of_eq (by rw [h0]))
    exact ok.mono fun t ht => Prod.ext (funext fun w => (pt_fst ht.1 w).symm) (funext fun w => (pt_snd ht.1 w).symm)
  have tg : Tendsto (pt g) (𝓝[≠] 0) (𝓝 g) := (LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (RP K) (CP K) (N + 1)).emb.tendsto_nhds_iff.2 tr
  have t1 : Tendsto (fun t => f (pt g t)) (𝓝[≠] 0) (𝓝 (f g)) := (hf.tendsto g).comp tg
  have t2 : Tendsto (fun t => f (pt g t)) (𝓝[≠] 0) (𝓝 0) := tendsto_const_nhds.congr' (z.mono fun t ht => ht.symm)
  exact tendsto_nhds_unique t1 t2

end ArchimedeanWhittakerTheory.JacquetIntegralInjectivity
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.Operator ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArchimedeanWhittakerTheory.JacquetIntegralInjectivity
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory.Jac
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular genericUnipotentCharacter)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def auxChoiceValue (z : ArchimedeanColumn K (n + 1)) : ℂ := conj (cb false (uC z).1)
theorem chz_eq_circle_exp (z : ArchimedeanColumn K (n + 1)) : auxChoiceValue z = (Circle.exp (2 * Real.pi * pr (lastRow₂ (1 : ArchimedeanGL₃ K (n + 1))) z) : ℂ) := by
  simp only [auxChoiceValue, cb, Bool.false_eq_true, if_false, Complex.conj_conj, character_columnUnipotent]
theorem continuous_chz : Continuous (auxChoiceValue : ArchimedeanColumn K (n + 1) → ℂ) := by
  have := continuous_pr_right (lastRow₂ (1 : ArchimedeanGL₃ K (n + 1)))
  have e : (auxChoiceValue : ArchimedeanColumn K (n + 1) → ℂ) = fun z => (Circle.exp (2 * Real.pi * pr (lastRow₂ (1 : ArchimedeanGL₃ K (n + 1))) z) : ℂ) :=
    funext chz_eq_circle_exp
  rw [e]; fun_prop
theorem norm_chz_le_one (z : ArchimedeanColumn K (n + 1)) : ‖auxChoiceValue z‖ ≤ 1 := by rw [chz_eq_circle_exp, Circle.norm_coe]

def Phi (f : ArchimedeanGL₃ K (n + 1 + 1) → ℂ) (x : ArchimedeanGL₃ K (n + 1)) : ℂ := ∫ z, P f x z * auxChoiceValue z
def AntidiagonalTranslatedSection (f : ArchimedeanGL₃ K (n + 1 + 1) → ℂ) (y : ArchimedeanGL₃ K (n + 1)) : ℂ := Phi f ((ArchimedeanAntidiagonal K (n + 1))⁻¹ * y)
def rt (f : ArchimedeanGL₃ K (n + 1 + 1) → ℂ) (γ : ArchimedeanGL₃ K (n + 1)) (g : ArchimedeanGL₃ K (n + 1 + 1)) : ℂ := f (g * archimedeanEmbedding (Nat.le_succ (n + 1)) γ)

theorem sect_rt_of_sect {e l} {μ : ArchimedeanWhittakerTheory.Par K (n + 1 + 1)} {f : ArchimedeanGL₃ K (n + 1 + 1) → ℂ} (hf : ArchimedeanWhittakerTheory.Sect e l μ f) (γ : ArchimedeanGL₃ K (n + 1)) :
    ArchimedeanWhittakerTheory.Sect e l μ (rt f γ) :=
  ⟨hf.1.comp (continuous_mul_const _), fun b g hb => by simp only [rt, mul_assoc]; exact hf.2 _ _ hb⟩

theorem jacquetIntegral_rightTranslate_embedding (lN : Measure (ArchUnipotent K (n + 1 + 1))) (f : ArchimedeanGL₃ K (n + 1 + 1) → ℂ) (γ : ArchimedeanGL₃ K (n + 1)) (g) :
    ArchimedeanWhittakerTheory.Jac lN (rt f γ) g = ArchimedeanWhittakerTheory.Jac lN f (g * archimedeanEmbedding (Nat.le_succ (n + 1)) γ) := by
  simp only [ArchimedeanWhittakerTheory.Jac, rt, mul_assoc]

theorem antidiagonalTranslatedSection_borel_mul {e l} {μ : ArchimedeanWhittakerTheory.Par K (n + 1 + 1)} {f : ArchimedeanGL₃ K (n + 1 + 1) → ℂ} (hf : ArchimedeanWhittakerTheory.Sect e l μ f) {b : ArchimedeanGL₃ K (n + 1)}
    (hb : ArchimedeanWhittakerTheory.InArchimedeanBorel b) (y : ArchimedeanGL₃ K (n + 1)) : AntidiagonalTranslatedSection f (b * y) = ArchimedeanWhittakerTheory.cBI (shE e) (shL l) (shP μ) b * AntidiagonalTranslatedSection f y := by
  have e1 : ∀ z, P f ((ArchimedeanAntidiagonal K (n + 1))⁻¹ * (b * y)) z * auxChoiceValue z =
      ArchimedeanWhittakerTheory.cBI (shE e) (shL l) (shP μ) b * (P f ((ArchimedeanAntidiagonal K (n + 1))⁻¹ * y) z * auxChoiceValue z) := fun z => by
    have := hf.2 (dI b) (ArchimedeanAntidiagonal K (n + 1 + 1) * archimedeanEmbedding (Nat.le_succ (n + 1)) ((ArchimedeanAntidiagonal K (n + 1))⁻¹ * y) * (uC z).1) (inB_dI_of_inB hb)
    rw [borelCharacter_lowerBlockEmbed _ _ _ hb] at this
    simp only [P]
    rw [kJ, mul_assoc (dI b), this, mul_assoc]
  simp only [AntidiagonalTranslatedSection, Phi, e1, integral_const_mul]

variable {f : ArchimedeanGL₃ K (n + 1 + 1) → ℂ} {C M : ℝ} {r : ℕ}
  (hb : ∀ Y g, ‖f (ArchimedeanAntidiagonal K (n + 1 + 1) * unipotentOfCoordinates₃ Y * g)‖ ≤ C * ArchimedeanWhittakerTheory.ht g ^ r * (1 + ‖Y‖) ^ (-M))
  (hC : 0 ≤ C) (hM0 : 0 ≤ M) (hM : (Module.finrank ℝ (ArchimedeanColumn K (n + 1)) : ℝ) < M)
include hb hC hM0 hM

theorem sect_Gs_of_sect {e l} {μ : ArchimedeanWhittakerTheory.Par K (n + 1 + 1)} (hf : ArchimedeanWhittakerTheory.Sect e l μ f) : ArchimedeanWhittakerTheory.Sect (shE e) (shL l) (shP μ) (AntidiagonalTranslatedSection f) :=
  ⟨(continuous_integral_column_mul_bounded hf.1 hb hC hM0 hM continuous_chz norm_chz_le_one).comp (continuous_const.mul continuous_id),
    fun b y hb' => antidiagonalTranslatedSection_borel_mul hf hb' y⟩

end ArchimedeanWhittakerTheory.JacquetIntegralInjectivity
end
end
