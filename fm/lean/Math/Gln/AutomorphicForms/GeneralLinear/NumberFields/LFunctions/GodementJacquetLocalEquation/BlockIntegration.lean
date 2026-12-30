import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.CuspidalSupport.BlockNorms

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical NNReal ENNReal TensorProduct Topology

noncomputable section
namespace GeneralLinearForms.LocalBijection.StepLc
open GeneralLinearForms.GodementJacquetLocalFactors GeneralLinearForms.Main.Top
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.GodementJacquet (Mx TsF muM ex0)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.Pairs (Place extendByZero_val)
open WeightedShifting (mx)

section
variable {A X Z B Y : Type} [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace B] [MeasurableSpace Y]
  {α : Measure A} {ξ : Measure X} {ζ : Measure Z} {β : Measure B} {η : Measure Y}
theorem back {f : X → Y} {g : Y → X} (h : MeasurePreserving f ξ η) (hg : Measurable g) (e : ∀ x, g (f x) = x) : MeasurePreserving g η ξ :=
  ⟨hg, by rw [← h.map_eq, Measure.map_map hg h.measurable, show g ∘ f = id from funext e, Measure.map_id]⟩
variable [SFinite α] [SFinite ξ] [SFinite ζ] [SFinite β]
theorem middle : MeasurePreserving (fun p : (B × X) × Z × A => ((p.1.1, p.2.1), p.1.2, p.2.2)) ((β.prod ξ).prod (ζ.prod α)) ((β.prod ζ).prod (ξ.prod α)) :=
  (measurePreserving_prodAssoc β ζ _).symm.comp <| (((MeasurePreserving.id β).prod <| (measurePreserving_prodAssoc ζ ξ α).comp <|
    (Measure.measurePreserving_swap.prod (.id α)).comp (measurePreserving_prodAssoc ξ ζ α).symm)).comp (measurePreserving_prodAssoc β ξ _)
variable {T : B → Z → Z} (hT : Measurable (Function.uncurry T)) {J : B → ℝ≥0} (hJ : Measurable J) (h : ∀ᵐ b ∂β, J b ≠ 0 ∧ ζ.map (T b) = (J b : ℝ≥0∞) • ζ)
include hT hJ h
omit [SFinite β] in
theorem scale : MeasurePreserving (fun p : B × Z => (p.1, T p.1 p.2)) (β.prod ζ) ((β.withDensity fun b => J b).prod ζ) := by
  have m : Measurable fun p : B × Z => (p.1, T p.1 p.2) := measurable_fst.prodMk hT
  refine ⟨m, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply m hs, Measure.prod_apply (m hs), Measure.prod_apply hs, lintegral_withDensity_eq_lintegral_mul _ hJ.coe_nnreal_ennreal (measurable_measure_prodMk_left hs)]
  refine lintegral_congr_ae (h.mono fun b hb => ?_)
  have := congrArg (fun ν : Measure Z => ν (Prod.mk b ⁻¹' s)) hb.2
  simp only [Measure.map_apply hT.of_uncurry_left (measurable_prodMk_left hs)] at this
  exact this
theorem four [AddGroup A] [MeasurableAdd₂ A] [α.IsAddRightInvariant] {S : X → Z → A} (hS : Measurable (Function.uncurry S)) {u : Y → (B × Z) × X × A}
    (hu : MeasurePreserving u η ((β.prod ζ).prod (ξ.prod α))) {W : Y → ℂ} {a x z b} (ia : Integrable a α) (ix : Integrable x ξ) (iz : Integrable z ζ) (ib : Integrable b β)
    (hW : ∀ᵐ y ∂η, W y = b (u y).1.1 / (J (u y).1.1 : ℝ) * z (T (u y).1.1 (u y).1.2) * (x (u y).2.1 * a ((u y).2.2 + S (u y).2.1 (T (u y).1.1 (u y).1.2)))) :
    Integrable W η ∧ ∫ y, W y ∂η = (∫ y, b y ∂β) * (∫ y, z y ∂ζ) * ((∫ y, x y ∂ξ) * ∫ y, a y ∂α) := by
  have m : Measurable (Function.uncurry fun (p : B × Z) (r : X × A) => (r.1, r.2 + S r.1 (T p.1 p.2))) :=
    measurable_snd.fst.prodMk (measurable_snd.snd.add (hS.comp (measurable_snd.fst.prodMk (hT.comp measurable_fst))))
  have mp := ((scale hT hJ h).skew_product (μc := ξ.prod α) (μd := ξ.prod α) m (.of_forall fun p => ((MeasurePreserving.id ξ).skew_product
    (g := fun x' a' => a' + S x' (T p.1 p.2)) (m.of_uncurry_left (x := p)).snd (.of_forall fun _ => map_add_right_eq_self α _)).map_eq)).comp hu
  have e : (fun y => J y • (b y / (J y : ℝ))) =ᵐ[β] b := h.mono fun y hy => by
    have : ((J y : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hy.1
    simp only [NNReal.smul_def, real_smul]; field_simp
  have i := (((integrable_withDensity_iff_integrable_smul hJ).2 (ib.congr e.symm)).mul_prod iz).mul_prod (ix.mul_prod ia)
  refine ⟨(mp.integrable_comp_of_integrable i).congr (.symm hW), ?_⟩
  rw [integral_congr_ae hW, ← integral_congr_ae e, ← integral_withDensity_eq_integral_smul hJ, ← integral_prod_mul, ← integral_prod_mul, ← integral_prod_mul, ← mp.map_eq,
    integral_map mp.aemeasurable (mp.map_eq.symm ▸ i.1)]
  rfl
end

variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n m m' : ℕ} (h : m + m' = n)
def lw (z : Matrix (Fin m') (Fin m) (kv v)) : GLv v n := ⟨blockMatrix₂ h 1 0 z 1, blockMatrix₂ h 1 0 (-z) 1, by simp [blockMatrix_mul₂, blockMatrix_one₂], by simp [blockMatrix_mul₂, blockMatrix_one₂]⟩
theorem lowerUnipotentBlock_val (z : Matrix (Fin m') (Fin m) (kv v)) : (lw h z).val = blockMatrix₂ h 1 0 z 1 := rfl
theorem lowerUnipotentBlock_inv₂ (z : Matrix (Fin m') (Fin m) (kv v)) : (lw h z)⁻¹ = lw h (-z) := Units.ext rfl
theorem det_lowerUnipotentBlock (z : Matrix (Fin m') (Fin m) (kv v)) : (lw h z).val.det = 1 := by simp [lowerUnipotentBlock_val, det_blockMatrix]
theorem right_val (a : GLv v m) (x : Matrix (Fin m) (Fin m') (kv v)) (b : GLv v m') (z : Matrix (Fin m') (Fin m) (kv v)) : (bt h a x b * lw h z).val = blockMatrix₂ h (a.val + x * z) x (b.val * z) b.val := by simp [blockTriangular_val, lowerUnipotentBlock_val, blockMatrix_mul₂]
theorem left_val (a : GLv v m) (x : Matrix (Fin m) (Fin m') (kv v)) (b : GLv v m') (z : Matrix (Fin m') (Fin m) (kv v)) : (lw h z * bt h a x b).val = blockMatrix₂ h a.val x (z * a.val) (z * x + b.val) := by simp [blockTriangular_val, lowerUnipotentBlock_val, blockMatrix_mul₂]
theorem exists_blockTriangular₂ {g : GLv v n} {A B D} (e : g.val = blockMatrix₂ h A B 0 D) : ∃ a x b, g = bt h a x b :=
  have ⟨a, b, H⟩ := exists_blocks h (g := g) ((mem_parab_iff h).2 (by simp [e])); (blocks_iff_exists_blockTriangular.1 H).elim fun x e => ⟨a, x, b, e⟩
theorem exists_right (g : GLv v n) (u : IsUnit (g.val.submatrix (hi h) (hi h))) : ∃ a x b z, g = bt h a x b * lw h z := by
  obtain ⟨b, hb⟩ := u
  obtain ⟨a, x, b', e⟩ := exists_blockTriangular₂ h (g := g * lw h (-(b⁻¹.val * g.val.submatrix (hi h) (lo h)))) (by
    rw [Units.val_mul, lowerUnipotentBlock_val]; nth_rw 1 [eq_blockMatrix h g.val]; rw [blockMatrix_mul₂, ← hb]; congr 1; simp [← Matrix.mul_assoc])
  exact ⟨a, x, b', _, mul_inv_eq_iff_eq_mul.1 (by rwa [← lowerUnipotentBlock_inv₂] at e)⟩
theorem exists_left (g : GLv v n) (u : IsUnit (g.val.submatrix (lo h) (lo h))) : ∃ a x b z, g = lw h z * bt h a x b := by
  obtain ⟨b, hb⟩ := u
  obtain ⟨a, x, b', e⟩ := exists_blockTriangular₂ h (g := lw h (-(g.val.submatrix (hi h) (lo h) * b⁻¹.val)) * g) (by
    rw [Units.val_mul, lowerUnipotentBlock_val]; nth_rw 2 [eq_blockMatrix h g.val]; rw [blockMatrix_mul₂, ← hb]; congr 1; simp [Matrix.mul_assoc])
  exact ⟨a, x, b', _, inv_mul_eq_iff_eq_mul.1 (by rwa [← lowerUnipotentBlock_inv₂] at e)⟩
def un (y : Mx n (kv v)) : (Mx m (kv v) × (Fin m → Fin m' → kv v)) × (Fin m' → Fin m → kv v) × Mx m' (kv v) :=
  ((fun i j => y (lo h i) (lo h j), fun i j => y (lo h i) (hi h j)), fun i j => y (hi h i) (lo h j), fun i j => y (hi h i) (hi h j))
theorem un_mat4_blocks (A B C D) : un h (of.symm (blockMatrix₂ (v := v) h A B C D)) = ((of.symm A, of.symm B), of.symm C, of.symm D) := by simp [un]; exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
theorem continuous_mul' {i j k : ℕ} : Continuous fun p : (Fin i → Fin j → kv v) × (Fin j → Fin k → kv v) => of.symm (of p.1 * of p.2) :=
  Continuous.matrix_mul (A := fun p : (Fin i → Fin j → kv v) × (Fin j → Fin k → kv v) => of p.1) (B := fun p => of p.2) continuous_fst continuous_snd

variable [AdeleTopologyProperties K] (L : Place v)
theorem measurePreserving_blockCoordinates : MeasurePreserving (un h) (muM L.μ n n) (((muM L.μ m m).prod (muM L.μ m m')).prod ((muM L.μ m' m).prod (muM L.μ m' m'))) := by
  subst h
  refine back (Deligne.StandardInductionStep.preserving_blocks L) (by unfold un; fun_prop) fun p => ?_
  rw [show Deligne.StandardInductionStep.blocks p.1.1 p.1.2 p.2.1 p.2.2 = of.symm (blockMatrix₂ rfl (of p.1.1) (of p.1.2) (of p.2.1) (of p.2.2)) from Deligne.StandardInductionStep.of_blocks _ _ _ _, un_mat4_blocks]
  rfl
variable {W : Mx n (kv v) → ℂ} {A : Mx m (kv v) → ℂ} {X : (Fin m → Fin m' → kv v) → ℂ} {Z : (Fin m' → Fin m → kv v) → ℂ} {B : Mx m' (kv v) → ℂ}
  (iA : Integrable A (muM L.μ m m)) (iX : Integrable X (muM L.μ m m')) (iZ : Integrable Z (muM L.μ m' m)) (iB : Integrable B (muM L.μ m' m'))
include iA iX iZ iB
theorem right_cell (hW : ∀ (a : GLv v m) x (b : GLv v m') z, W (mx (bt h a (of x) b * lw h (of z))) = B (mx b) / (‖b.val.det‖ ^ m : ℝ) * Z z * (X x * A (mx a))) :
    Integrable W (muM L.μ n n) ∧ ∫ y, W y ∂muM L.μ n n = (∫ y, B y ∂muM L.μ m' m') * (∫ y, Z y ∂muM L.μ m' m) * ((∫ y, X y ∂muM L.μ m m') * ∫ y, A y ∂muM L.μ m m) := by
  have := (s_GodementJacquet_St_lcF K v).1
  have := Pairs.Cell.haar L
  have lin := (s_GodementJacquet_St_lin _ _ _ _ (s_GodementJacquet_St_lcF2 K v L.μ L.self.haar)).2
  have mp := ((Measure.measurePreserving_swap.prod Measure.measurePreserving_swap).comp Measure.measurePreserving_swap).comp (measurePreserving_blockCoordinates h L)
  refine four (T := fun b z => of.symm (of (WeightedShifting.inv b) * of z)) (continuous_mul'.measurable.comp (WeightedShifting.measurable_inv.prodMap measurable_id)) (J := fun b => ‖(of b).det‖₊ ^ m)
    (WeightedShifting.continuous_det.nnnorm.pow m).measurable ((lin m' m).1.mono fun y ⟨b, hb⟩ => ?_) (S := fun x z => -of.symm (of x * of z)) continuous_mul'.neg.measurable mp iA iX iZ iB ?_
  · obtain rfl : y = mx b := hb.symm
    refine ⟨pow_ne_zero _ (nnnorm_ne_zero_iff.2 (WeightedShifting.det_mx_ne_zero b)), ?_⟩
    rw [← WeightedShifting.toMatrix_inv_eq_inv]
    refine ((lin m' m).2.2.1 b⁻¹).trans ?_
    simp [ENNReal.ofReal_pow, enorm]
  · filter_upwards [(lin n n).1, ((Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_fst).comp mp.quasiMeasurePreserving).ae (lin m' m).1] with y ⟨g, hg⟩ u
    obtain rfl : y = mx g := hg.symm
    obtain ⟨a, x, b, z, rfl⟩ := exists_right h g u
    refine (hW a (of.symm x) b (of.symm z)).trans ?_
    have e : of.symm (a.val + x * z) + -of.symm (x * z) = of.symm a.val := add_neg_cancel_right a.val _
    simp only [mx, right_val, un_mat4_blocks, Function.comp]
    simp [e]
theorem left_cell (hW : ∀ (a : GLv v m) x (b : GLv v m') z, W (mx (lw h (of z) * bt h a (of x) b)) = A (mx a) / (‖a.val.det‖ ^ m' : ℝ) * Z z * (X x * B (mx b))) :
    Integrable W (muM L.μ n n) ∧ ∫ y, W y ∂muM L.μ n n = (∫ y, A y ∂muM L.μ m m) * (∫ y, Z y ∂muM L.μ m' m) * ((∫ y, X y ∂muM L.μ m m') * ∫ y, B y ∂muM L.μ m' m') := by
  have := (s_GodementJacquet_St_lcF K v).1
  have := Pairs.Cell.haar L
  have lin := (s_GodementJacquet_St_lin _ _ _ _ (s_GodementJacquet_St_lcF2 K v L.μ L.self.haar)).2
  have mp := middle.comp (measurePreserving_blockCoordinates h L)
  refine four (T := fun b z => of.symm (of z * of (WeightedShifting.inv b))) (continuous_mul'.measurable.comp (measurable_snd.prodMk (WeightedShifting.measurable_inv.comp measurable_fst))) (J := fun b => ‖(of b).det‖₊ ^ m')
    (WeightedShifting.continuous_det.nnnorm.pow m').measurable ((lin m m').1.mono fun y ⟨b, hb⟩ => ?_) (S := fun x z => -of.symm (of z * of x)) (continuous_mul'.neg.measurable.comp measurable_swap) mp iB iX iZ iA ?_
  · obtain rfl : y = mx b := hb.symm
    refine ⟨pow_ne_zero _ (nnnorm_ne_zero_iff.2 (WeightedShifting.det_mx_ne_zero b)), ?_⟩
    rw [← WeightedShifting.toMatrix_inv_eq_inv]
    refine ((lin m' m).2.2.2 b⁻¹).trans ?_
    simp [ENNReal.ofReal_pow, enorm]
  · filter_upwards [(lin n n).1, ((Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_fst).comp mp.quasiMeasurePreserving).ae (lin m m).1] with y ⟨g, hg⟩ u
    obtain rfl : y = mx g := hg.symm
    obtain ⟨a, x, b, z, rfl⟩ := exists_left h g u
    refine (hW a (of.symm x) b (of.symm z)).trans ?_
    have e : of.symm (z * x + b.val) + -of.symm (z * x) = of.symm b.val := add_neg_cancel_comm _ b.val
    simp only [mx, left_val, un_mat4_blocks, Function.comp]
    simp [e]


end GeneralLinearForms.LocalBijection.StepLc
