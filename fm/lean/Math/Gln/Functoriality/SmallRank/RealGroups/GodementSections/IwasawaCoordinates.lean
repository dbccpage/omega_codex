import Gln.Functoriality.SmallRank.RealGroups.GodementSections.HaarMeasureGLn
section
open Matrix MeasureTheory MeasureTheory.Measure Filter Topology Set
open scoped Classical ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.GodementSections.G1
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.Jac
variable {𝕜 : Type} [RCLike 𝕜] {n m : ℕ}
def rT (A : Matrix (Fin m) (Fin m) 𝕜) : (AboveDiagonalIndex₃ m → 𝕜) →ₗ[ℝ] (AboveDiagonalIndex₃ m → 𝕜) where
  toFun y p := (sU y * A) p.1.1 p.1.2
  map_add' x y := by
    have : sU (x + y) = sU x + sU y := by
      ext a b; simp only [sU, Matrix.add_apply]; split_ifs <;> simp
    ext p; simp [this, Matrix.add_mul]
  map_smul' c y := by
    have : sU (c • y) = c • sU y := by
      ext a b; simp only [sU, Matrix.smul_apply]; split_ifs <;> simp
    ext p; simp [this]
theorem rightMulCoord_apply (A : Matrix (Fin m) (Fin m) 𝕜) (y p) : rT A y p = (sU y * A) p.1.1 p.1.2 := rfl
theorem strictUpper_rightMulCoord {A : Matrix (Fin m) (Fin m) 𝕜} (hA : A.BlockTriangular id) (y : AboveDiagonalIndex₃ m → 𝕜) : sU (rT A y) = sU y * A := by
  ext a b
  by_cases hab : a < b
  · simp only [sU, hab, dif_pos, rightMulCoord_apply]
  · rw [St_sU _ a b (not_lt.1 hab), Matrix.mul_apply]
    symm
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hc : c ≤ a
    · rw [St_sU y a c hc, zero_mul]
    · rw [hA (show b < c from lt_of_le_of_lt (not_lt.1 hab) (not_le.1 hc)), mul_zero]
theorem rightMulCoord_mul {A : Matrix (Fin m) (Fin m) 𝕜} (hA : A.BlockTriangular id) (B : Matrix (Fin m) (Fin m) 𝕜) (y : AboveDiagonalIndex₃ m → 𝕜) :
    rT (A * B) y = rT B (rT A y) := by
  ext p; simp only [rightMulCoord_apply, strictUpper_rightMulCoord hA, Matrix.mul_assoc]
theorem rightMulCoord_pow {Z : Matrix (Fin m) (Fin m) 𝕜} (hZ : Z.BlockTriangular id) (k : ℕ) : rT Z ^ k = rT (Z ^ k) := by
  induction k with
  | zero => ext y p; simp [rightMulCoord_apply, strictUpper_apply]
  | succ k ih =>
    refine LinearMap.ext fun y => ?_
    rw [pow_succ, pow_succ', Module.End.mul_apply, ih, rightMulCoord_mul hZ]
theorem isNilpotent_rightMulCoord_sub_one {u : GL (Fin m) 𝕜} (h : SymplecticTransfer.UniT u) : IsNilpotent (rT u.val - 1) := by
  have e : rT u.val - 1 = rT (u.val - 1) := by
    ext y p
    simp [rightMulCoord_apply, Matrix.mul_sub, strictUpper_apply]
  rw [e]
  exact ⟨m, by rw [rightMulCoord_pow (blockTriangular_of_strictUpper (uni_st h)), st_nil (uni_st h)]; ext y p; simp [rightMulCoord_apply]⟩
theorem unitriangular_mul_right {u : GL (Fin m) 𝕜} (h : SymplecticTransfer.UniT u) (y : AboveDiagonalIndex₃ m → 𝕜) : uG y * u = uG (rT u.val y + cU u) := by
  apply Units.ext
  have e : sU (rT u.val y + cU u) = sU (rT u.val y) + sU (cU u) := by
    ext a b; simp only [sU, Matrix.add_apply]; split_ifs <;> simp
  have hb : u.val.BlockTriangular id := fun a b hb => by
    rw [h a b (le_of_lt hb)]; exact Matrix.one_apply_ne (ne_of_gt hb)
  rw [Units.val_mul, unitriangularOf_val, unitriangularOf_val, e, strictUpper_rightMulCoord hb, sU_cU_eq_sub_one h, Matrix.add_mul, Matrix.one_mul]
  abel
theorem tR_mp (μ : Measure (AboveDiagonalIndex₃ m → 𝕜)) [μ.IsAddHaarMeasure] {u : GL (Fin m) 𝕜} (h : SymplecticTransfer.UniT u) :
    MeasurePreserving (fun y => rT u.val y + cU u) μ μ :=
  (measurePreserving_add_right μ (cU u)).comp (unip_mp μ _ (isNilpotent_rightMulCoord_sub_one h))
abbrev IwasawaCoordinateSpace (𝕜 : Type) [RCLike 𝕜] (n : ℕ) := (AboveDiagonalIndex₃ n → 𝕜) × ((Fin n → ℝ) × MaximalCompactGL 𝕜 n)
def io (p : IwasawaCoordinateSpace 𝕜 n) : G 𝕜 n := uG p.1 * (ExpDiagonalMatrix p.2.1 * p.2.2.1)
theorem continuous_iwasawaMap : Continuous (io : IwasawaCoordinateSpace 𝕜 n → G 𝕜 n) :=
  (continuous_unitriangularOf.comp continuous_fst).mul ((continuous_Dt.comp (continuous_fst.comp continuous_snd)).mul
    (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))
theorem iwasawaMap_injective : Function.Injective (io : IwasawaCoordinateSpace 𝕜 n → G 𝕜 n) := by
  rintro ⟨y, t, k⟩ ⟨y', t', k'⟩ h
  have h' : (eS (y, t) : UnipotentTorusSubgroup 𝕜 n).1 * k.1 = (eS (y', t') : UnipotentTorusSubgroup 𝕜 n).1 * k'.1 := by
    show uG y * ExpDiagonalMatrix t * k.1 = uG y' * ExpDiagonalMatrix t' * k'.1
    rw [mul_assoc, mul_assoc]; exact h
  set s := (eS (y, t) : UnipotentTorusSubgroup 𝕜 n) with hs
  set s' := (eS (y', t') : UnipotentTorusSubgroup 𝕜 n) with hs'
  have hm : s'.1⁻¹ * s.1 = k'.1 * k.1⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, mul_assoc, h', inv_mul_cancel_left]
  have one : s'.1⁻¹ * s.1 = 1 := S_K_inter (mul_mem (inv_mem s'.2) s.2) (hm ▸ mul_mem k'.2 (inv_mem k.2))
  have es : s = s' := Subtype.ext (inv_mul_eq_one.1 one).symm
  have ek : k = k' := Subtype.ext (mul_inv_eq_one.1 (hm.symm.trans one)).symm
  have ep := eS.injective es
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj ep
  rw [ek]
theorem iwasawaMap_surjective : Function.Surjective (io : IwasawaCoordinateSpace 𝕜 n → G 𝕜 n) := fun g => by
  obtain ⟨s, hs, k, hk, rfl⟩ := S_K_mul g
  obtain ⟨p, hp⟩ := eS.surjective (⟨s, hs⟩ : UnipotentTorusSubgroup 𝕜 n)
  have e : uG p.1 * ExpDiagonalMatrix p.2 = s := congrArg Subtype.val hp
  exact ⟨(p.1, p.2, ⟨k, hk⟩), by
    show uG p.1 * (ExpDiagonalMatrix p.2 * k) = _
    rw [← mul_assoc, e]⟩
instance kPolish : PolishSpace (MaximalCompactGL 𝕜 n) :=
  (Continuous.isClosedEmbedding (f := fun k : MaximalCompactGL 𝕜 n => LocalHarmonicAnalysis.Lr.A.eG k.1)
    (LocalHarmonicAnalysis.Lr.A.isOpenEmbedding_eG.continuous.comp continuous_subtype_val)
    (LocalHarmonicAnalysis.Lr.A.isOpenEmbedding_eG.injective.comp Subtype.val_injective)).polishSpace
def iE : IwasawaCoordinateSpace 𝕜 n ≃ G 𝕜 n := Equiv.ofBijective io ⟨iwasawaMap_injective, iwasawaMap_surjective⟩
theorem iE_eq_io (p : IwasawaCoordinateSpace 𝕜 n) : iE p = io p := rfl
theorem measurable_iE_symm : Measurable (iE.symm : G 𝕜 n → IwasawaCoordinateSpace 𝕜 n) := fun s hs => by
  have hE := (continuous_iwasawaMap (𝕜 := 𝕜) (n := n)).measurable.measurableEmbedding iwasawaMap_injective
  rw [← Equiv.image_eq_preimage_symm]
  exact hE.measurableSet_image.2 hs
def yc (g : G 𝕜 n) : AboveDiagonalIndex₃ n → 𝕜 := (iE.symm g).1
def zc (g : G 𝕜 n) : G 𝕜 n := ExpDiagonalMatrix (iE.symm g).2.1 * (iE.symm g).2.2.1
theorem measurable_yc : Measurable (yc : G 𝕜 n → _) := measurable_fst.comp measurable_iE_symm
theorem measurable_zc : Measurable (zc : G 𝕜 n → _) := by
  have : Continuous fun p : IwasawaCoordinateSpace 𝕜 n => (ExpDiagonalMatrix p.2.1 * p.2.2.1 : G 𝕜 n) :=
    (continuous_Dt.comp (continuous_fst.comp continuous_snd)).mul (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
  exact this.measurable.comp measurable_iE_symm
theorem g_eq (g : G 𝕜 n) : uG (yc g) * zc g = g := iE.apply_symm_apply g
theorem mul_eq {u : G 𝕜 n} (h : SymplecticTransfer.UniT u) (g : G 𝕜 n) : u * g = iE (cU (u * uG (yc g)), (iE.symm g).2) := by
  show _ = uG (cU (u * uG (yc g))) * zc g
  rw [uG_cU_of_uniT (h.mul (unitriangularOf_unipotent _)), mul_assoc, g_eq]
theorem unipotentCoord_unitriangular_mul {u : G 𝕜 n} (h : SymplecticTransfer.UniT u) (g : G 𝕜 n) : yc (u * g) = cU (u * uG (yc g)) := by
  rw [yc, mul_eq h, Equiv.symm_apply_apply]
theorem torusCompactCoord_unitriangular_mul {u : G 𝕜 n} (h : SymplecticTransfer.UniT u) (g : G 𝕜 n) : zc (u * g) = zc g := by
  rw [zc, mul_eq h, Equiv.symm_apply_apply]; rfl
theorem star_eq (a : G 𝕜 n) : SymplecticTransfer.starGL a = SymplecticTransfer.Jn n 𝕜 * tr a * SymplecticTransfer.Jn n 𝕜 := by
  rw [SymplecticTransfer.starGL_eq]; rfl
theorem sig_mul (u z : G 𝕜 n) : SymplecticTransfer.Jn n 𝕜 * tr (u * z) = SymplecticTransfer.starGL u * (SymplecticTransfer.Jn n 𝕜 * tr z) := by
  rw [tr_mul, star_eq, mul_assoc, mul_assoc, ← mul_assoc (SymplecticTransfer.Jn n 𝕜) (SymplecticTransfer.Jn n 𝕜) (tr z), SymplecticTransfer.Jn_mul_self_eq_one, one_mul]
theorem star_cont : Continuous (SymplecticTransfer.starGL : G 𝕜 n → G 𝕜 n) := by
  have : (SymplecticTransfer.starGL : G 𝕜 n → G 𝕜 n) = fun a => SymplecticTransfer.Jn n 𝕜 * tr a * SymplecticTransfer.Jn n 𝕜 := funext star_eq
  rw [this]
  exact (continuous_const.mul tr_cont).mul continuous_const
def th (y : AboveDiagonalIndex₃ n → 𝕜) : AboveDiagonalIndex₃ n → 𝕜 := cU (SymplecticTransfer.starGL (uG y))
theorem th_cont : Continuous (th : (AboveDiagonalIndex₃ n → 𝕜) → _) := continuous_aboveDiagonalEntries.comp (star_cont.comp continuous_unitriangularOf)
theorem th_th (y : AboveDiagonalIndex₃ n → 𝕜) : th (th y) = y := by
  rw [th, th, uG_cU_of_uniT (unitriangularOf_unipotent y).star, SymplecticTransfer.starGL_starGL, cU_uG_eq_self]
theorem involution_unitriangularCoord {v : G 𝕜 n} (h : SymplecticTransfer.UniT v) : th (cU v) = cU (SymplecticTransfer.starGL v) := by rw [th, uG_cU_of_uniT h]
end ArchimedeanWhittakerTheory.GodementSections.G1
end
end
section
open Matrix MeasureTheory MeasureTheory.Measure Filter Topology Set
open scoped Classical ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.GodementSections.G1
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.Jac
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
def InvolutionStableCompact (𝕜 : Type) [RCLike 𝕜] (n : ℕ) : Set (AboveDiagonalIndex₃ n → 𝕜) := Metric.closedBall 0 1 ∪ th '' Metric.closedBall 0 1
theorem Ab_compact : IsCompact (InvolutionStableCompact 𝕜 n) :=
  (isCompact_closedBall 0 1).union ((isCompact_closedBall 0 1).image th_cont)
theorem Ab_th {y : AboveDiagonalIndex₃ n → 𝕜} (h : y ∈ InvolutionStableCompact 𝕜 n) : th y ∈ InvolutionStableCompact 𝕜 n := by
  rcases h with h | ⟨z, hz, rfl⟩
  · exact Or.inr ⟨y, h, rfl⟩
  · rw [th_th]; exact Or.inl hz
theorem Ab_th_iff (y : AboveDiagonalIndex₃ n → 𝕜) : th y ∈ InvolutionStableCompact 𝕜 n ↔ y ∈ InvolutionStableCompact 𝕜 n :=
  ⟨fun h => by simpa [th_th] using Ab_th h, Ab_th⟩
theorem Ab_ne : volume (InvolutionStableCompact 𝕜 n) ≠ 0 := by
  have : 0 < volume (Metric.closedBall (0 : AboveDiagonalIndex₃ n → 𝕜) 1) := Metric.measure_closedBall_pos _ _ one_pos
  exact (lt_of_lt_of_le this (measure_mono subset_union_left)).ne'
theorem Ab_top : volume (InvolutionStableCompact 𝕜 n) ≠ ∞ := Ab_compact.measure_lt_top.ne
def hh (y : AboveDiagonalIndex₃ n → 𝕜) : ℝ≥0∞ := (InvolutionStableCompact 𝕜 n).indicator (fun _ => (volume (InvolutionStableCompact 𝕜 n))⁻¹) y
theorem measurable_unipotentDensity : Measurable (hh : (AboveDiagonalIndex₃ n → 𝕜) → _) := measurable_const.indicator Ab_compact.measurableSet
theorem hh_th_eq_hh (y : AboveDiagonalIndex₃ n → 𝕜) : hh (th y) = hh y := by
  by_cases h : y ∈ InvolutionStableCompact 𝕜 n
  · rw [hh, hh, indicator_of_mem h, indicator_of_mem (Ab_th h)]
  · rw [hh, hh, indicator_of_notMem h, indicator_of_notMem (fun e => h ((Ab_th_iff y).1 e))]
theorem lintegral_unipotentDensity : ∫⁻ y : AboveDiagonalIndex₃ n → 𝕜, hh y = 1 := by
  simp only [hh]
  rw [lintegral_indicator Ab_compact.measurableSet, setLIntegral_const, ENNReal.inv_mul_cancel Ab_ne Ab_top]
theorem I1 {u : G 𝕜 n} (h : SymplecticTransfer.UniT u) : ∫⁻ Y : AboveDiagonalIndex₃ n → 𝕜, hh (cU (uG Y * u)) = 1 := by
  have e (Y : AboveDiagonalIndex₃ n → 𝕜) : cU (uG Y * u) = rT u.val Y + cU u := by rw [unitriangular_mul_right h, cU_uG_eq_self]
  simp only [e]
  rw [(tR_mp volume h).lintegral_comp measurable_unipotentDensity, lintegral_unipotentDensity]
theorem I2 (w : G 𝕜 n) : ∫⁻ Y : AboveDiagonalIndex₃ n → 𝕜, hh (yc (uG Y * w)) = 1 := by
  simp only [unipotentCoord_unitriangular_mul (unitriangularOf_unipotent _)]
  exact I1 (unitriangularOf_unipotent _)
theorem I3 (w : G 𝕜 n) : ∫⁻ Y : AboveDiagonalIndex₃ n → 𝕜, hh (yc (SymplecticTransfer.starGL (uG Y) * w)) = 1 := by
  have e (Y : AboveDiagonalIndex₃ n → 𝕜) : hh (yc (SymplecticTransfer.starGL (uG Y) * w)) = hh (cU (uG Y * SymplecticTransfer.starGL (uG (yc w)))) := by
    have hv : SymplecticTransfer.UniT (uG Y * SymplecticTransfer.starGL (uG (yc w))) := (unitriangularOf_unipotent Y).mul (unitriangularOf_unipotent _).star
    rw [unipotentCoord_unitriangular_mul (unitriangularOf_unipotent Y).star, ← hh_th_eq_hh, involution_unitriangularCoord ((unitriangularOf_unipotent Y).star.mul (unitriangularOf_unipotent _))]
    rw [SymplecticTransfer.starGL_mul, SymplecticTransfer.starGL_starGL]
  simp only [e]
  exact I1 (unitriangularOf_unipotent _).star
theorem step {F : G 𝕜 n → ℝ≥0∞} (hF : ArchimedeanWhittakerTheory.GodementSections.IsMeasurableUnipotentInvariant F) (T : G 𝕜 n → G 𝕜 n) (hT : Measurable T)
    (hc : ∀ f : G 𝕜 n → ℝ≥0∞, Measurable f → ∫⁻ g, f (T g) ∂μG 𝕜 n = ∫⁻ g, f g ∂μG 𝕜 n)
    (h1 : ∀ (Y : AboveDiagonalIndex₃ n → 𝕜) (w : G 𝕜 n), F (T (uG Y * w)) = F (T w))
    (h2 : ∀ w : G 𝕜 n, ∫⁻ Y : AboveDiagonalIndex₃ n → 𝕜, hh (yc (T (uG Y * w))) = 1) :
    ∫⁻ g, F (T g) ∂νS 𝕜 n = ∫⁻ g, F g ∂νS 𝕜 n := by
  obtain ⟨c, c0, c1, H⟩ := iw2 (𝕜 := 𝕜) (n := n)
  have mf : Measurable fun g : G 𝕜 n => F g * hh (yc g) := hF.1.mul (measurable_unipotentDensity.comp measurable_yc)
  have a1 := H _ (mf.comp hT)
  have a2 := H _ mf
  have mu (w : G 𝕜 n) : Measurable fun Y : AboveDiagonalIndex₃ n → 𝕜 => uG Y * w := (continuous_unitriangularOf.mul continuous_const).measurable
  have i1 (x : G 𝕜 n) : ∫⁻ Y : NP n → 𝕜, ((fun g => F g * hh (yc g)) ∘ T) (uN Y * x) = F (T x) := by
    simp only [unipotentChart_eq_unitriangular, Function.comp_apply, h1]
    refine (lintegral_const_mul _ (measurable_unipotentDensity.comp (measurable_yc.comp (hT.comp (mu x))))).trans ?_
    show F (T x) * ∫⁻ Y : AboveDiagonalIndex₃ n → 𝕜, hh (yc (T (uG Y * x))) = _
    rw [h2, mul_one]
  have i2 (x : G 𝕜 n) : ∫⁻ Y : NP n → 𝕜, F (uN Y * x) * hh (yc (uN Y * x)) = F x := by
    simp only [unipotentChart_eq_unitriangular, hF.2 _ (unitriangularOf_unipotent _)]
    refine (lintegral_const_mul _ (measurable_unipotentDensity.comp (measurable_yc.comp (mu x)))).trans ?_
    show F x * ∫⁻ Y : AboveDiagonalIndex₃ n → 𝕜, hh (yc (uG Y * x)) = _
    rw [I2, mul_one]
  simp only [i1] at a1
  simp only [i2] at a2
  have := hc _ mf
  simp only [Function.comp_apply] at a1
  exact (ENNReal.mul_right_inj c0 c1).1 (by rw [← a1, ← a2, this])
theorem inv_right {F : G 𝕜 n → ℝ≥0∞} (hF : ArchimedeanWhittakerTheory.GodementSections.IsMeasurableUnipotentInvariant F) (x : G 𝕜 n) : ∫⁻ g, F (g * x) ∂νS 𝕜 n = ∫⁻ g, F g ∂νS 𝕜 n :=
  step hF (· * x) (measurable_mul_const x) (fun f hf => lintegral_mul_right_eq_self f x)
    (fun Y w => by simp only [mul_assoc]; exact hF.2 _ (unitriangularOf_unipotent Y) _)
    fun w => by simp only [mul_assoc]; exact I2 _
theorem sig_meas : Measurable fun g : G 𝕜 n => SymplecticTransfer.Jn n 𝕜 * tr g := (continuous_const.mul tr_cont).measurable
theorem inv_sig {F : G 𝕜 n → ℝ≥0∞} (hF : ArchimedeanWhittakerTheory.GodementSections.IsMeasurableUnipotentInvariant F) : ∫⁻ g, F (SymplecticTransfer.Jn n 𝕜 * tr g) ∂νS 𝕜 n = ∫⁻ g, F g ∂νS 𝕜 n :=
  step hF (fun g => SymplecticTransfer.Jn n 𝕜 * tr g) sig_meas (fun f hf => by
      have := lintegral_map (μ := μG 𝕜 n) (f := fun g => f (SymplecticTransfer.Jn n 𝕜 * g)) (hf.comp (measurable_const_mul _))
        tr_cont.measurable
      rw [map_tr] at this
      exact this.symm.trans (lintegral_mul_left_eq_self f _))
    (fun Y w => by rw [sig_mul]; exact hF.2 _ (unitriangularOf_unipotent Y).star _)
    fun w => by simp only [sig_mul]; exact I3 _
theorem cx {F : G 𝕜 n → ℂ} (hF : Measurable F) (hN : ∀ u, SymplecticTransfer.UniT u → ∀ g, F (u * g) = F g) (T : G 𝕜 n → G 𝕜 n)
    (hT : Measurable T) (hI : ∀ F' : G 𝕜 n → ℝ≥0∞, ArchimedeanWhittakerTheory.GodementSections.IsMeasurableUnipotentInvariant F' → ∫⁻ g, F' (T g) ∂νS 𝕜 n = ∫⁻ g, F' g ∂νS 𝕜 n) :
    ∫ g, F (T g) ∂νS 𝕜 n = ∫ g, F g ∂νS 𝕜 n := by
  have e : (νS 𝕜 n).map (zc ∘ T) = (νS 𝕜 n).map zc := Measure.ext fun s hs => by
    have ms := measurable_zc hs
    have := hI ((zc ⁻¹' s).indicator 1) ⟨measurable_one.indicator ms, fun u hu g => by
      simp only [indicator, mem_preimage, torusCompactCoord_unitriangular_mul hu, Pi.one_apply]⟩
    rw [lintegral_indicator_one ms] at this
    rw [map_apply (measurable_zc.comp hT) hs, map_apply measurable_zc hs, ← this, ← lintegral_indicator_one ((measurable_zc.comp hT) hs)]
    rfl
  have z (g : G 𝕜 n) : F (zc g) = F g := by
    conv_rhs => rw [← g_eq g]
    exact (hN _ (unitriangularOf_unipotent _) _).symm
  calc ∫ g, F (T g) ∂νS 𝕜 n = ∫ g, F ((zc ∘ T) g) ∂νS 𝕜 n := by simp only [Function.comp_apply, z]
    _ = ∫ g, F g ∂(νS 𝕜 n).map (zc ∘ T) := (integral_map (measurable_zc.comp hT).aemeasurable hF.aestronglyMeasurable).symm
    _ = ∫ g, F g ∂(νS 𝕜 n).map zc := by rw [e]
    _ = ∫ g, F (zc g) ∂νS 𝕜 n := integral_map measurable_zc.aemeasurable hF.aestronglyMeasurable
    _ = ∫ g, F g ∂νS 𝕜 n := by simp only [z]
end ArchimedeanWhittakerTheory.GodementSections.G1
end
end
section
open MeasureTheory
noncomputable section
namespace ArchimedeanWhittakerTheory.GodementSections
open LocalHarmonicAnalysis.Lr G1
theorem iwasawaMeasureFormula_holds : IwasawaMeasureFormula := fun 𝕜 _ n => ⟨sfin, iw2, lebesgue, inferInstance, inferInstance, map_tr,
  fun F hF => ⟨inv_right hF, inv_sig hF⟩,
  fun F hF hN => ⟨fun x => cx hF hN (· * x) (measurable_mul_const x) fun F' h' => inv_right h' x,
    cx hF hN (fun g => SymplecticTransfer.Jn n 𝕜 * tr g) sig_meas fun F' h' => inv_sig h'⟩⟩
end ArchimedeanWhittakerTheory.GodementSections
end
end
