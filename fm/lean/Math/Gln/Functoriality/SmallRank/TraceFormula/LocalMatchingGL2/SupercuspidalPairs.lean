import Gln.Functoriality.SmallRank.TraceFormula.LocalMatchingGL2.NormOneUnits
section
open scoped Classical
open MulAction Matrix Polynomial
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open DefiniteUnitaryGroup (Match reducedNorm₂)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
section
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {D : Type} [Ring D] [Algebra (Fv F v) D]
  [FiniteDimensional (Fv F v) D] [TopologicalSpace D] [IsModuleTopology (Fv F v) D]
theorem trD (hd : Module.finrank (Fv F v) D = 2 ^ 2) (x : D) {T d : Fv F v}
    (hq : (X ^ 2 - C T * X + C d) ^ 2 = (LinearMap.mulLeft (Fv F v) x).charpoly) :
    LinearMap.trace (Fv F v) D (LinearMap.mulLeft (Fv F v) x) = 2 * T := by
  let b := Module.finBasis (Fv F v) D
  have e1 : ((LinearMap.toMatrix b b) (LinearMap.mulLeft (Fv F v) x)).charpoly = _ :=
    LinearMap.charpoly_toMatrix _ b
  have : Nonempty (Fin (Module.finrank (Fv F v) D)) := ⟨⟨0, by rw [hd]; norm_num⟩⟩
  have e2 := Matrix.trace_eq_neg_charpoly_coeff ((LinearMap.toMatrix b b) (LinearMap.mulLeft (Fv F v) x))
  rw [e1, ← hq, show Fintype.card (Fin (Module.finrank (Fv F v) D)) - 1 = 3 by simp [hd]] at e2
  have e3 : (X ^ 2 - C T * X + C d) ^ 2 = X ^ 4 - C (2 * T) * X ^ 3 + C (T ^ 2 + 2 * d) * X ^ 2 -
      C (2 * T * d) * X + C (d ^ 2) := by
    simp only [C_add, C_mul, C_pow, map_ofNat]; ring
  rw [LinearMap.trace_eq_matrix_trace _ b, e2, e3]
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num
def comp2 (T d : Fv F v) (hd : d ≠ 0) : GLv (Fin 2) v :=
  ⟨!![0, -d; 1, T], !![T / d, 1; -1 / d, 0], by
    rw [Matrix.mul_fin_two, Matrix.one_fin_two, show 0 * (T / d) + -d * (-1 / d) = 1 by field_simp; ring,
      show 0 * 1 + -d * 0 = 0 by ring, show 1 * (T / d) + T * (-1 / d) = 0 by field_simp; ring,
      show 1 * 1 + T * 0 = 1 by ring], by
    rw [Matrix.mul_fin_two, Matrix.one_fin_two, show T / d * 0 + 1 * 1 = 1 by ring,
      show T / d * -d + 1 * T = 0 by field_simp; ring, show -1 / d * 0 + 0 * 1 = 0 by ring,
      show -1 / d * -d + 0 * T = 1 by field_simp; ring]⟩
def BoundedEntryWindow (c : Fv F v) : Set (GLv (Fin 2) v) :=
  {g | g ∈ SimpleTraceFormula.GLUniformizerDomain v 2 ∧ SymplecticTransfer.IsIntegralMatrix₃ v (c • g.val) ∧ SymplecticTransfer.IsIntegralMatrix₃ v (c • (g⁻¹).val)}
theorem integral_mul_mem_boundedEntryWindow {c : Fv F v} {a g : GLv (Fin 2) v} (ha : a ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin 2)) (hg : g ∈ BoundedEntryWindow c) :
    a * g ∈ BoundedEntryWindow c ∧ g * a ∈ BoundedEntryWindow c := by
  obtain ⟨i1, i2⟩ := SymplecticTransfer.mem_integralGLSubgroup.1 ha
  refine ⟨⟨(memW_l ha).2 hg.1, ?_, ?_⟩, ⟨(memW_r ha).2 hg.1, ?_, ?_⟩⟩
  · rw [Units.val_mul, ← mul_smul_comm]; exact i1.mul hg.2.1
  · rw [_root_.mul_inv_rev, Units.val_mul, ← smul_mul_assoc]; exact hg.2.2.mul i2
  · rw [Units.val_mul, ← smul_mul_assoc]; exact hg.2.1.mul i1
  · rw [_root_.mul_inv_rev, Units.val_mul, ← mul_smul_comm]; exact i2.mul hg.2.2
theorem HFc_indicator_Om {c : Fv F v} (c0 : c ≠ 0) {K' : Subgroup (GLv (Fin 2) v)} (kK : K' ≤ SymplecticTransfer.IntegralGLSubgroup v (Fin 2))
    (ko : IsOpen (K' : Set (GLv (Fin 2) v))) : IsComplexHeckeFunction K' ((BoundedEntryWindow c).indicator (1 : GLv (Fin 2) v → ℂ)) := by
  have i1 : ∀ a ∈ K', ∀ g, a * g ∈ BoundedEntryWindow c ↔ g ∈ BoundedEntryWindow c := fun a ha g =>
    ⟨fun h => by simpa using (integral_mul_mem_boundedEntryWindow (kK (inv_mem ha)) h).1, fun h => (integral_mul_mem_boundedEntryWindow (kK ha) h).1⟩
  have i2 : ∀ a ∈ K', ∀ g, g * a ∈ BoundedEntryWindow c ↔ g ∈ BoundedEntryWindow c := fun a ha g =>
    ⟨fun h => by simpa using (integral_mul_mem_boundedEntryWindow (kK (inv_mem ha)) h).2, fun h => (integral_mul_mem_boundedEntryWindow (kK ha) h).2⟩
  have hB : IsCompact {M : Matrix (Fin 2) (Fin 2) (Fv F v) | SymplecticTransfer.IsIntegralMatrix₃ v (c • M)} := by
    convert (SymplecticTransfer.isCompact_integralMatrices (v := v) (ι := Fin 2) (κ := Fin 2)).image (continuous_const_smul c⁻¹) using 1
    ext M
    exact ⟨fun h => ⟨_, h, by simp [smul_smul, c0]⟩, by rintro ⟨N, hN, rfl⟩; simpa [smul_smul, c0] using hN⟩
  refine ⟨fun a ha g => by simp only [Set.indicator, i1 a ha, i2 a ha, Pi.one_apply, and_self],
    (fin_cpt ko (SymplecticTransfer.gl_closedEmb.isCompact_preimage (hB.prod hB))).subset fun δ h => ?_⟩
  have := Set.mem_of_indicator_ne_zero h
  exact ⟨this.2.1, this.2.2⟩
theorem eq_zero_of_scalarGL_zpow_mem {K' : Subgroup (GLv (Fin 2) v)} (kK : K' ≤ SymplecticTransfer.IntegralGLSubgroup v (Fin 2)) {u : (Fv F v)ˣ}
    (hu : ‖(u : Fv F v)‖ < 1) {n : ℤ} (hn : scG v u ^ n ∈ K') : n = 0 := by
  have e := (SymplecticTransfer.mem_integralGL_iff_norm_det.1 (kK hn)).2
  have e1 : (scG v u ^ n).val.det = ((u ^ n : (Fv F v)ˣ) : Fv F v) ^ 2 := by
    rw [scG, ← map_zpow]
    show (Matrix.scalar (Fin 2) _).det = _
    simp
  rw [e1, norm_pow, Units.val_zpow_eq_zpow_val, norm_zpow] at e
  have p0 : 0 < ‖(u : Fv F v)‖ := norm_pos_iff.2 u.ne_zero
  exact (zpow_eq_one_iff_right₀ p0.le hu.ne).1 ((pow_eq_one_iff_of_nonneg (zpow_pos p0 n).le (by norm_num)).1 e)
theorem omega (h : SimpleTraceFormula.LocalJacquetLanglandsExistence.DivisionAlgebraHypotheses v 2 D) {K' : Subgroup (GLv (Fin 2) v)} (kK : K' ≤ SymplecticTransfer.IntegralGLSubgroup v (Fin 2))
    (ko : IsOpen (K' : Set (GLv (Fin 2) v))) : ∃ Ω : Set (GLv (Fin 2) v), IsComplexHeckeFunction K' (Ω.indicator 1) ∧
      ∀ g g', Match g g' → (∃ y, y⁻¹ * g' * y ∈ SimpleTraceFormula.UniformizerFundamentalDomain v D) → ∃ y, y⁻¹ * g * y ∈ Ω := by
  have := (SimpleTraceFormula.div F v 2 D h.hn h.hu h.hc h.hf).1
  let L : D →ₗ[Fv F v] Fv F v := (LinearMap.trace (Fv F v) D) ∘ₗ (LinearMap.mul (Fv F v) D)
  have cL : Continuous L := IsModuleTopology.continuous_of_linearMap L
  obtain ⟨B, hB⟩ := h.cW.exists_bound_of_continuousOn (f := fun x : Dˣ => L x.val)
    (cL.comp Units.continuous_val).continuousOn
  have hq := SymplecticTransfer.one_lt_residueCard₇ v
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hB 1 h.one)
  set Tb := ‖(2 : Fv F v)⁻¹‖ * B with hTb
  have Tb0 : 0 ≤ Tb := mul_nonneg (norm_nonneg _) B0
  set R := SymplecticTransfer.qv v * (1 + Tb) with hR
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt R hq
  let c : Fv F v := (SymplecticTransfer.unif v ^ m : (Fv F v)ˣ).val
  have hc : ‖c‖ = (SymplecticTransfer.qv v ^ m)⁻¹ := by simp [c, SymplecticTransfer.norm_unif, inv_pow]
  have c0 : c ≠ 0 := Units.ne_zero _
  have bd : ∀ x : Fv F v, ‖x‖ ≤ R → ‖c * x‖ ≤ 1 := fun x hx => by
    rw [norm_mul, hc]
    exact inv_mul_le_one_of_le₀ (hx.trans hm.le) (by positivity)
  refine ⟨BoundedEntryWindow c, HFc_indicator_Om c0 kK ko, fun g g' mt ⟨y, hy⟩ => ?_⟩
  have g'W := (SimpleTraceFormula.LocalJacquetLanglandsExistence.conj_mem_uniformizerFundamentalDomain_iff y g').1 hy
  have gW := (h.m mt).2.2.1.2 g'W
  have vW := (SimpleTraceFormula.SupercuspidalOrbitalVanishing.mem_glUniformizerDomain_iff two_pos).1 gW
  set T := g.val.trace with hT
  set d := g.val.det with hd
  have d0 : d ≠ 0 := SimpleTraceFormula.SupercuspidalOrbitalVanishing.det_ne g
  have cp : g.val.charpoly = X ^ 2 - C T * X + C d := Matrix.charpoly_fin_two _
  have tr2 : L g'.val = 2 * T := trD h.hf g'.val (by rw [← cp]; exact mt.2.2)
  have Tle : ‖T‖ ≤ Tb := by
    have : T = 2⁻¹ * L g'.val := by rw [tr2]; field_simp
    rw [this, norm_mul]
    exact mul_le_mul_of_nonneg_left (hB g' g'W) (norm_nonneg _)
  have dn : ‖d‖ = SymplecticTransfer.qv v ^ (-SimpleTraceFormula.SupercuspidalOrbitalVanishing.vd g) := SimpleTraceFormula.SupercuspidalOrbitalVanishing.norm_det_eq_zpow_detValuation g
  have d1 : ‖d‖ ≤ 1 := by
    rw [dn]; exact zpow_le_one_of_nonpos₀ hq.le (by linarith [vW.1])
  have d2 : ‖d‖⁻¹ ≤ SymplecticTransfer.qv v := by
    rw [dn, ← _root_.zpow_neg, neg_neg]
    calc SymplecticTransfer.qv v ^ SimpleTraceFormula.SupercuspidalOrbitalVanishing.vd g ≤ SymplecticTransfer.qv v ^ (1 : ℤ) := zpow_le_zpow_right₀ hq.le (by have := vW.2; push_cast at this; omega)
      _ = SymplecticTransfer.qv v := zpow_one _
  have dp : 0 < ‖d‖ := norm_pos_iff.2 d0
  have q0 : 0 < SymplecticTransfer.qv v := SymplecticTransfer.residueCard_pos₃ v
  have b1 : 1 ≤ R := by nlinarith
  have bT : ‖T‖ ≤ R := by nlinarith
  have bd' : ‖d‖ ≤ R := d1.trans b1
  have bi : ‖d‖⁻¹ ≤ R := d2.trans (by nlinarith)
  have bTd : ‖T‖ / ‖d‖ ≤ R := by
    rw [div_eq_mul_inv]
    calc ‖T‖ * ‖d‖⁻¹ ≤ Tb * SymplecticTransfer.qv v := mul_le_mul Tle d2 (by positivity) Tb0
      _ ≤ R := by nlinarith
  have b0 : 0 ≤ R := zero_le_one.trans b1
  have cpm : (comp2 T d d0).val.charpoly = g.val.charpoly := by
    rw [cp, Matrix.charpoly_fin_two]
    simp [comp2, Matrix.trace_fin_two, Matrix.det_fin_two]
  obtain ⟨y', e⟩ := isConj_iff.1 (((SimpleTraceFormula.conjugationProperFinitePlace_holds F v 2 two_pos).1 g mt.1).2.2.2 _ cpm)
  refine ⟨y'⁻¹, ?_⟩
  rw [inv_inv, e]
  have vc := SimpleTraceFormula.SupercuspidalOrbitalVanishing.vd_conj_eq y'⁻¹ g
  rw [inv_inv, e] at vc
  refine ⟨(SimpleTraceFormula.SupercuspidalOrbitalVanishing.mem_glUniformizerDomain_iff two_pos).2 (vc ▸ vW), fun i j => bd _ ?_, fun i j => bd _ ?_⟩
  · show ‖(!![0, -d; 1, T] : Matrix (Fin 2) (Fin 2) (Fv F v)) i j‖ ≤ R
    fin_cases i <;> fin_cases j <;> simp <;> assumption
  · show ‖(!![T / d, 1; -1 / d, 0] : Matrix (Fin 2) (Fin 2) (Fv F v)) i j‖ ≤ R
    fin_cases i <;> fin_cases j <;> simp <;> assumption
end
end HilbertGaloisRepresentation
end
end
section
open scoped Classical SimpleTraceFormula Topology
open MulAction Matrix
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open DefiniteUnitaryGroup (Match reducedNorm₂)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
theorem cen_b {Γ : Type} [Group Γ] {p u b : Γ} {m : ℕ} (hp : ∀ g, p * g = g * p) (hu : ∀ g, u * g = g * u)
    (e : u = p ^ m * b) (g : Γ) : b * g = g * b := by
  have c : p ^ m * g = g * p ^ m := Commute.pow_left (show Commute p g from hp g) m
  refine mul_left_cancel (a := p ^ m) ?_
  rw [← mul_assoc, ← e, hu, e, ← mul_assoc, ← mul_assoc, c]
section
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {D : Type} [Ring D] [Algebra (Fv F v) D]
  [FiniteDimensional (Fv F v) D] [TopologicalSpace D] [IsModuleTopology (Fv F v) D]
theorem scalarGL_mul_comm₂ (u : (Fv F v)ˣ) (g : GLv (Fin 2) v) : scG v u * g = g * scG v u :=
  Units.ext (Matrix.scalar_commute (u : Fv F v) (fun _ => Commute.all _ _) g.val)
theorem r_cont (h : SimpleTraceFormula.LocalJacquetLanglandsExistence.DivisionAlgebraHypotheses v 2 D) {d : ℕ} {r : Dˣ →* WeilDeligneTheory.Mat d ℂ} (ir : SimpleTraceFormula.IsIrreducibleSmoothDivisionRep r) :
    Continuous fun x => (r x).trace := by
  have := (SimpleTraceFormula.div F v 2 D h.hn h.hu h.hc h.hf).1
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_)
  have hx : {y : Dˣ | r (x⁻¹ * y) = 1} ∈ 𝓝 x :=
    (ir.1.preimage (continuous_const_mul x⁻¹)).mem_nhds (by show r (x⁻¹ * x) = 1; rw [inv_mul_cancel, map_one])
  filter_upwards [hx] with y hy
  rw [show y = x * (x⁻¹ * y) by group, map_mul, hy, mul_one]
theorem r_cen (h : SimpleTraceFormula.LocalJacquetLanglandsExistence.DivisionAlgebraHypotheses v 2 D) {σ : Rp (GLv (Fin 2) v)} (s : SymplecticTransfer.Smooth σ.π) {d : ℕ} {r : Dˣ →* WeilDeligneTheory.Mat d ℂ}
    (ir : SimpleTraceFormula.IsIrreducibleSmoothDivisionRep r) {a : ℂ} (a0 : a ≠ 0) (ja : ∀ g g', Match g g' → DefiniteUnitaryGroup.HasChar σ g (a * (r g').trace)) {z : ℂ}
    (cv : SimpleTraceFormula.UniformizerActsBy σ z) : r (scD v D (SymplecticTransfer.unif v)) = z • 1 := by
  have := (SimpleTraceFormula.soft F 2).hasCompactOpenSubgroupBasis_local v
  have := (SimpleTraceFormula.div F v 2 D h.hn h.hu h.hc h.hf).1
  have cc : ∀ g, r g * r (scD v D (SymplecticTransfer.unif v)) = r (scD v D (SymplecticTransfer.unif v)) * r g := fun g => by
    rw [← map_mul, ← map_mul, (fdD h (le_refl (K1 v D))).cen]
  obtain ⟨ζ, hζ⟩ := schur_scal ir.2 cc
  have ct := r_cont h ir
  have key := h.ext (a := fun x => a * (r (SimpleTraceFormula.LocalJacquetLanglandsExistence.zD v D * x)).trace) (b := fun x => z * (a * (r x).trace))
    (continuous_const.mul (ct.comp (continuous_const_mul _))) (continuous_const.mul (continuous_const.mul ct))
    fun g g' m => (ja _ _ (h.smul m)).uniq s (SimpleTraceFormula.LocalJacquetLanglandsExistence.has_cen cv (ja _ _ m))
  have k1 := congrFun key 1
  have d0 : (d : ℂ) ≠ 0 := by exact_mod_cast ir.2.1.ne'
  have e : (r (SimpleTraceFormula.LocalJacquetLanglandsExistence.zD v D)).trace = ζ * d := by
    show (r (scD v D (SymplecticTransfer.unif v))).trace = _
    rw [hζ]; simp [Matrix.trace_smul]
  simp only [mul_one, map_one, Matrix.trace_one, Fintype.card_fin, e] at k1
  have : ζ = z := by
    have : a * d * (ζ - z) = 0 := by linear_combination k1
    rcases mul_eq_zero.1 this with i | i
    · exact absurd i (mul_ne_zero a0 d0)
    · exact sub_eq_zero.1 i
  rw [hζ, this]
variable {d : ℕ} (r : Dˣ →* WeilDeligneTheory.Mat d ℂ)
variable (v) in
def KerInfNormOne : Subgroup Dˣ := r.ker ⊓ K1 v D
variable (v) in
def fD : Dˣ → ℂ := (SimpleTraceFormula.UniformizerFundamentalDomain v D).indicator fun g => (r g⁻¹).trace
theorem Kr_le_K1 : KerInfNormOne v r ≤ K1 v D := inf_le_right
theorem apply_eq_one_of_mem_Kr {a : Dˣ} (ha : a ∈ KerInfNormOne v r) : r a = 1 := ha.1
variable {r}
theorem isOpen_kerInfNormOne (h : SimpleTraceFormula.LocalJacquetLanglandsExistence.DivisionAlgebraHypotheses v 2 D) (ir : SimpleTraceFormula.IsIrreducibleSmoothDivisionRep r) : IsOpen (KerInfNormOne v r : Set Dˣ) := ir.1.inter (K1_open h)
theorem isCompact_Kr (h : SimpleTraceFormula.LocalJacquetLanglandsExistence.DivisionAlgebraHypotheses v 2 D) (ir : SimpleTraceFormula.IsIrreducibleSmoothDivisionRep r) : IsCompact (KerInfNormOne v r : Set Dˣ) := by
  have := (SimpleTraceFormula.div F v 2 D h.hn h.hu h.hc h.hf).1
  exact h.cW.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ (isOpen_kerInfNormOne h ir)) fun x hx => K1_subset_Win h hx.2
theorem normal_Kr : (KerInfNormOne v r).Normal := by unfold KerInfNormOne; infer_instance
theorem psi_bi {a : Dˣ} (ha : a ∈ KerInfNormOne v r) (g : Dˣ) :
    (r (a * g)⁻¹).trace = (r g⁻¹).trace ∧ (r (g * a)⁻¹).trace = (r g⁻¹).trace := by
  simp only [_root_.mul_inv_rev, map_mul, apply_eq_one_of_mem_Kr r (inv_mem ha), mul_one, one_mul, and_self]
theorem divisionTestFunction_biinvariant {a : Dˣ} (ha : a ∈ KerInfNormOne v r) (g : Dˣ) : fD v r (a * g) = fD v r g ∧ fD v r (g * a) = fD v r g := by
  simp only [fD, Set.indicator, (mul_mem_normWindow_iff (Kr_le_K1 r ha)).1, (mul_mem_normWindow_iff (Kr_le_K1 r ha)).2, (psi_bi ha g).1, (psi_bi ha g).2, and_self]
theorem divisionTestFunction_conj (x g : Dˣ) : fD v r (x⁻¹ * g * x) = fD v r g := by
  by_cases hg : g ∈ SimpleTraceFormula.UniformizerFundamentalDomain v D
  · simp only [fD, Set.indicator_of_mem hg, Set.indicator_of_mem ((SimpleTraceFormula.LocalJacquetLanglandsExistence.conj_mem_uniformizerFundamentalDomain_iff x g).2 hg)]
    rw [show (x⁻¹ * g * x)⁻¹ = x⁻¹ * g⁻¹ * x by group, map_mul, map_mul, Matrix.trace_mul_comm, ← mul_assoc,
      ← map_mul, mul_inv_cancel, map_one, one_mul]
  · simp only [fD, Set.indicator_of_notMem hg, Set.indicator_of_notMem (fun k => hg ((SimpleTraceFormula.LocalJacquetLanglandsExistence.conj_mem_uniformizerFundamentalDomain_iff x g).1 k))]
theorem isComplexHeckeFunction_divisionTestFunction (h : SimpleTraceFormula.LocalJacquetLanglandsExistence.DivisionAlgebraHypotheses v 2 D) (ir : SimpleTraceFormula.IsIrreducibleSmoothDivisionRep r) : IsComplexHeckeFunction (KerInfNormOne v r) (fD v r) := by
  have := (SimpleTraceFormula.div F v 2 D h.hn h.hu h.hc h.hf).1
  exact ⟨fun a ha g => divisionTestFunction_biinvariant ha g, (fin_cpt (isOpen_kerInfNormOne h ir) h.cW).subset fun δ hδ => by
    have := Set.mem_of_indicator_ne_zero hδ
    exact this⟩
theorem isComplexHeckeFunction_indicator_window (h : SimpleTraceFormula.LocalJacquetLanglandsExistence.DivisionAlgebraHypotheses v 2 D) (ir : SimpleTraceFormula.IsIrreducibleSmoothDivisionRep r) : IsComplexHeckeFunction (KerInfNormOne v r) ((SimpleTraceFormula.UniformizerFundamentalDomain v D).indicator (1 : Dˣ → ℂ)) := by
  have := (SimpleTraceFormula.div F v 2 D h.hn h.hu h.hc h.hf).1
  exact ⟨fun a ha g => by
      simp only [Set.indicator, (mul_mem_normWindow_iff (Kr_le_K1 r ha)).1, (mul_mem_normWindow_iff (Kr_le_K1 r ha)).2, Pi.one_apply, and_self],
    (fin_cpt (isOpen_kerInfNormOne h ir) h.cW).subset fun δ hδ => by
      have := Set.mem_of_indicator_ne_zero hδ
      exact this⟩
theorem Npos (h : SimpleTraceFormula.LocalJacquetLanglandsExistence.DivisionAlgebraHypotheses v 2 D) {J : Subgroup Dˣ} (hJ : J ≤ K1 v D) (Jo : IsOpen (J : Set Dˣ)) :
    (Nat.card (DomainCosets J (SimpleTraceFormula.UniformizerFundamentalDomain v D)) : ℂ) ≠ 0 := by
  have := finite_domainCosets_window h Jo
  have : Nonempty (DomainCosets J (SimpleTraceFormula.UniformizerFundamentalDomain v D)) := ⟨(fdD h hJ).mkW 1⟩
  exact_mod_cast Nat.card_pos.ne'
theorem heckeOperator_divisionTestFunction_sq (h : SimpleTraceFormula.LocalJacquetLanglandsExistence.DivisionAlgebraHypotheses v 2 D) (ir : SimpleTraceFormula.IsIrreducibleSmoothDivisionRep r) {z : ℂ} (z0 : z ≠ 0) (rp : r (scD v D (SymplecticTransfer.unif v)) = z • 1) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : Dˣ →* Module.End ℂ V) (x : V),
      (∀ a ∈ KerInfNormOne v r, ρ a x = x) → ρ (scD v D (SymplecticTransfer.unif v)) x = z • x →
      complexHeckeOperator (KerInfNormOne v r) ρ (fD v r) (complexHeckeOperator (KerInfNormOne v r) ρ (fD v r) x) = c • complexHeckeOperator (KerInfNormOne v r) ρ (fD v r) x := by
  have Ko := isOpen_kerInfNormOne h ir
  have fK := finite_domainCosets_window h Ko
  have d0 : (d : ℂ) ≠ 0 := by exact_mod_cast ir.2.1.ne'
  have FD := fdD h (Kr_le_K1 r)
  have rp' : r (scD v D (SymplecticTransfer.unif v))⁻¹ = z⁻¹ • 1 := by
    have : r (scD v D (SymplecticTransfer.unif v))⁻¹ * r (scD v D (SymplecticTransfer.unif v)) = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    rw [rp, mul_smul_comm, mul_one] at this
    rw [← one_smul ℂ (r (scD v D (SymplecticTransfer.unif v))⁻¹), ← inv_mul_cancel₀ z0, mul_smul, this]
  have hψ : ∀ g, (r (scD v D (SymplecticTransfer.unif v) * g)⁻¹).trace = z⁻¹ * (r g⁻¹).trace := fun g => by
    simp only [_root_.mul_inv_rev, map_mul, rp', mul_smul_comm, mul_one, Matrix.trace_smul, smul_eq_mul]
  exact ⟨_, div_ne_zero (Npos h (Kr_le_K1 r) Ko) d0, fun V _ _ ρ x hx hz =>
    FD.idem (ψ := fun g => (r g⁻¹).trace) (fun a ha g => psi_bi ha g) z0 hψ (Set.toFinite _)
      (fun γ => FD.schur ir.2 (fun a ha => apply_eq_one_of_mem_Kr r ha) z0 rp γ) ρ x hx hz⟩
theorem orbitSum_divisionTestFunction (h : SimpleTraceFormula.LocalJacquetLanglandsExistence.DivisionAlgebraHypotheses v 2 D) {J : Subgroup Dˣ} (JK : J ≤ KerInfNormOne v r) (Jo : IsOpen (J : Set Dˣ))
    {u b : (Dˣ)} {m : ℕ} (m0 : 0 < m) (hb : b ∈ J) (hu : ∀ g, u * g = g * u)
    (e1 : u = scD v D (SymplecticTransfer.unif v) ^ m * b) (g' : Dˣ) :
    orb (Subgroup.zpowers u) J (fD v r) g' = m * (Nat.card (DomainCosets J (SimpleTraceFormula.UniformizerFundamentalDomain v D)) * fD v r g') := by
  have fJ := finite_domainCosets_window h Jo
  have := Fintype.ofFinite (DomainCosets J (SimpleTraceFormula.UniformizerFundamentalDomain v D))
  have FJ := fdD h (JK.trans (Kr_le_K1 r))
  have sD : ∑ᶠ w : DomainCosets J (SimpleTraceFormula.UniformizerFundamentalDomain v D), fD v r (w.1.out⁻¹ * g' * w.1.out) = ∑ᶠ _ : DomainCosets J (SimpleTraceFormula.UniformizerFundamentalDomain v D), fD v r g' :=
    finsum_congr fun w => divisionTestFunction_conj w.1.out g'
  rw [FJ.orb_eq m0 hb (cen_b FJ.cen hu e1) e1 (F := fD v r) (fun a ha g => divisionTestFunction_biinvariant (JK ha) g) g' (Set.toFinite _),
    sD, finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card, nsmul_eq_mul]
end
theorem pairSc : OrbitalVanishingOfConstantTerm → SimpleTraceFormula.LocalJacquetLanglandsTransfer → PairSc := by
  intro hc jl F _ _ v n D _ _ _ _ _ hn hu descentField1 hd n2 σ hσ
  subst n2
  have h : SimpleTraceFormula.LocalJacquetLanglandsExistence.DivisionAlgebraHypotheses v 2 D := ⟨hn, hu, descentField1, hd⟩
  obtain ⟨z, e, K', f', z0, cv, e0, ko, kc, kK, hF, cu, ey, ide, orbitSum_eulerPoincare_of_elliptic⟩ := gSide σ hσ
  obtain ⟨d, r, ir, ⟨a, a1, ja⟩, -⟩ := jl F v 2 D hn hu descentField1 hd σ hσ
  have a0 : a ≠ 0 := fun e => by simp [e] at a1
  have Ko := isOpen_kerInfNormOne h ir
  refine ⟨KerInfNormOne v r, fD v r, SimpleTraceFormula.UniformizerFundamentalDomain v D, K', f', z, e, ⟨⟨Ko, isCompact_Kr h ir, normal_Kr⟩, ⟨ko, kc⟩, isComplexHeckeFunction_divisionTestFunction h ir, hF,
    ⟨isComplexHeckeFunction_indicator_window h ir, fun a ha => by_contra fun n => ha (Set.indicator_of_notMem n _)⟩, omega h kK ko, ?_,
    hyp_of hc ko kK hF cu, heckeOperator_divisionTestFunction_sq h ir z0 (r_cen h hσ.2.1.1 ir a0 ja cv)⟩, cv, e0, ey, ide⟩
  intro J JK Jo _
  have JK1 := JK.trans (Kr_le_K1 r)
  refine ⟨(Nat.card (DomainCosets J (SimpleTraceFormula.UniformizerFundamentalDomain v D)) : ℂ) / (e * a), div_ne_zero (Npos h JK1 Jo) (mul_ne_zero e0 a0), fun u hu =>
    ⟨@finite_quotient_zpowers_sup _ _ _ _ _ _ _ _ _ _ h J JK1 Jo u hu, fun n hn => sc_free JK1 h hu hn, fun n hn => eq_zero_of_scalarGL_zpow_mem kK hu hn, ?_⟩⟩
  rintro ⟨b1, hb1, b2, hb2, m, e1, e2⟩ g g' mt
  have m0 : 0 < m := Nat.pos_of_ne_zero fun m0 => by
    subst m0
    exact one_ne_zero (sc_free JK1 h hu (n := 1) (by rw [zpow_one, e1, pow_zero, one_mul]; exact hb1))
  have M := h.m mt
  obtain ⟨fG, sG⟩ := orbitSum_eulerPoincare_of_elliptic g M.1 (h.m M.2.1).1
  rw [orbitSum_divisionTestFunction h JK Jo m0 hb1 (fun g => by simpa using scalarUnit_zpow_mul_comm u 1 g) e1 g',
    (fdG kK).orb_eq m0 hb2 (cen_b (fdG kK).cen (scalarGL_mul_comm₂ u) e2) e2 hF.1 g fG, sG _ (ja _ _ M.2.1)]
  by_cases hg : g' ∈ SimpleTraceFormula.UniformizerFundamentalDomain v D
  · rw [if_pos (M.2.2.1.2 hg)]
    simp only [fD, Set.indicator_of_mem hg]
    have N0 := Npos h JK1 Jo
    field_simp
  · rw [if_neg fun k => hg (M.2.2.1.1 k)]
    simp [fD, Set.indicator_of_notMem hg]
end HilbertGaloisRepresentation
end
end
