import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.GodementJacquetLocalEquation.ZetaIntegralIdeal

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup spinChar)
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.GodementJacquet (Mx TsF muM ex0)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.Cuspidal (Eff Irred)
open GeneralLinearForms.Deligne (Weil IsArtinMap Constants IsDeligneLanglands)

variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {L : Pairs.Place v} {R : Family} {a : Weil t →ₜ* (kv v)ˣ} {ε : Constants} {par : Map v t}

namespace FirstLc
open scoped TensorProduct
open GeneralLinearForms.Main.Top StandardLc
variable {n m m' : ℕ}
variable (v m m') in
abbrev Rest : Type := (Fin m → Fin m' → kv v) × (Fin m' → Fin m → kv v) × Mx m' (kv v)
variable (L m m') in
abbrev vol : Measure (Rest v m m') := (muM L.μ m m').prod ((muM L.μ m' m).prod (muM L.μ m' m'))
variable (L) in
theorem exists_chart (h : m + m' = n) {s : Rest v m m' → Mx m (kv v)} (hs : Continuous s) : ∃ E : Rest v m m' × Mx m (kv v) ≃ₜ Mx n (kv v),
    MeasurePreserving E ((vol L m m').prod (muM L.μ m m)) (muM L.μ n n) ∧ ∀ y x, of (E (y, x)) = blockMatrix₂ h (of (s y + x)) (of y.1) (of y.2.1) (of y.2.2) := by
  have := (s_GodementJacquet_St_lcF K v).1
  have := Pairs.Cell.haar L
  have sf (j k) : SFinite (muM L.μ j k) := inferInstance
  let r (g : Mx n (kv v)) : Rest v m m' := (fun i j => g (lo h i) (hi h j), fun i j => g (hi h i) (lo h j), fun i j => g (hi h i) (hi h j))
  have hr : Continuous r := by fun_prop
  have e A (y : Rest v m m') : r (of.symm (blockMatrix₂ h A (of y.1) (of y.2.1) (of y.2.2))) = y := by simp [r]
  refine ⟨{ toFun y := of.symm (blockMatrix₂ h (of (s y.1 + y.2)) (of y.1.1) (of y.1.2.1) (of y.1.2.2))
            invFun g := (r g, (fun i j => g (lo h i) (lo h j)) - s (r g))
            left_inv y := by
              simp only [e]
              refine Prod.ext rfl ?_
              funext i j; simp
            right_inv g := by
              simp only [add_sub_cancel]
              exact (eq_blockMatrix h (of g)).symm
            continuous_toFun := by
              refine continuous_pi ((forall_lo_hi h).2 ⟨fun i => ?_, fun i => ?_⟩) <;> refine continuous_pi ((forall_lo_hi h).2 ⟨fun j => ?_, fun j => ?_⟩) <;> simp <;> fun_prop
            continuous_invFun := by fun_prop }, ?_, fun _ _ => rfl⟩
  subst h
  have shear := (MeasurePreserving.id (vol L m m')).skew_product (μc := muM L.μ m m) (μd := muM L.μ m m) (g := fun y x => s y + x)
    (Continuous.measurable (by fun_prop)) (.of_forall fun y => map_add_left_eq_self _ _)
  convert (Deligne.StandardInductionStep.preserving_blocks L).comp ((measurePreserving_prodAssoc _ _ _).symm.comp (Measure.measurePreserving_swap.comp shear)) using 1
  funext y
  exact (Deligne.StandardInductionStep.of_blocks ..).symm
omit [AdeleTopologyProperties K] in
theorem exists_retract (e : Level v) : ∃ D : Mx n (kv v) → GLv v n, Continuous D ∧ (∀ x, D x ∈ e.grp n) ∧ ∀ x, ‖x - of.symm 1‖ ≤ ‖e.1‖ → (D x).val = of x := by
  let f (x : Mx n (kv v)) : Mx n (kv v) := if x ∈ Metric.closedBall (of.symm 1) ‖e.1‖ then x else of.symm 1
  have k x : ∃ κ ∈ e.grp n, κ.val = of (f x) := exists_unit e ((WeightedShifting.norm_le_iff (x := f x - of.symm 1) (norm_nonneg _)).1 (by
    simp only [f]; split_ifs with c
    exacts [mem_closedBall_iff_norm.1 c, mem_closedBall_iff_norm.1 (Metric.mem_closedBall_self (norm_nonneg _))]))
  have k' x : WeightedShifting.gl (f x) ∈ e.grp n ∧ (WeightedShifting.gl (f x)).val = of (f x) := by
    obtain ⟨κ, a, b⟩ := k x
    rw [show f x = WeightedShifting.mx κ from b.symm, WeightedShifting.gl_toMatrix]
    exact ⟨a, rfl⟩
  refine ⟨fun x => WeightedShifting.gl (f x), WeightedShifting.continuous_gl (Continuous.if (fun x c => ?_) continuous_id continuous_const) fun x => ?_, fun x => (k' x).1, fun x c => (k' x).2.trans ?_⟩
  · exact ((IsUltrametricDist.isClopen_closedBall _ (norm_ne_zero_iff.2 e.2.1)).frontier_eq.le c).elim
  · exact WeightedShifting.isUnit_iff.1 ((k' x).2 ▸ Units.isUnit _)
  · simp only [f, mem_closedBall_iff_norm, c, ite_true]
variable (L) in
include L in
theorem steady (h : m + m' = n) (π : Irr v n) {l : Module.Dual ℂ π.V} {x : π.V} {e e' : Level v} (le : ‖e'.1‖ ≤ ‖e.1‖) (hx : Fixed π.ρ (e.grp n) x)
    (hl : ∀ g a b w, Blocks h g a b → a ∈ e.grp m → b ∈ e.grp m' → l (π.ρ g w) = l w) {a : GLv v m} (ha : ‖e'.1‖ * ‖of.symm a.val‖ ≤ ‖e.1‖) {k u : GLv v n} {b}
    (hk : k ∈ e.grp n) (hb : Blocks h k 1 b) (hu : u ∈ e.grp n) : l (π.avg e' (π.ρ (k * bd h (a, 1) * u) x)) = l (π.ρ (bd h (a, 1)) x) := by
  have key : ∀ κ ∈ e'.grp n, l (π.ρ κ (π.ρ (k * bd h (a, 1) * u) x)) = l (π.ρ (bd h (a, 1)) x) := fun κ c => by
    obtain ⟨u₁, ⟨-, c₁⟩, y, ⟨c₂, c₂'⟩, u₃, ⟨c₃, c₃'⟩, d⟩ := (s_operators L).split n m e' _ ((Level.conj_iff (inv_mem hk.1)).1 c)
    obtain ⟨a', b', rfl⟩ := exists_bd h c₂'
    have f : (bd h (a, 1))⁻¹ * u₃ * bd h (a, 1) ∈ e.grp n := by
      have w : u₃.val = blockMatrix₂ h 1 0 (u₃.val.submatrix (hi h) (lo h)) 1 := Matrix.ext (by
        simpa [forall_lo_hi h, one_apply, fun i : Fin m => i.2.not_ge] using mem_lower.1 c₃')
      have := Pairs.entry_mul (norm_nonneg e'.1) (norm_nonneg (of.symm a.val)) (x := u₃.val.submatrix (hi h) (lo h)) (y := a.val)
        (fun i j => by simpa using c₃.2 (hi h i) (lo h j)) (WeightedShifting.entry_le (of.symm a.val))
      rw [← map_inv, Level.mem_grp, Units.val_mul, Units.val_mul, w, Prod.inv_mk, bd_val, bd_val, blockMatrix_mul₂, blockMatrix_mul₂]
      simpa [forall_lo_hi h, one_apply] using fun i j => (this i j).trans ha
    have : κ * (k * bd h (a, 1) * u) = k * (u₁ * (bd h (a', b') * (bd h (a, 1) * ((bd h (a, 1))⁻¹ * u₃ * bd h (a, 1) * u)))) := by
      rw [show κ = k * (u₁ * bd h (a', b') * u₃) * k⁻¹ by rw [← d]; group]; group
    have c₂ := bd_mem_grp.1 (Level.mono le c₂)
    rw [← rep_mul, this, rep_mul, hl _ _ _ _ hb Level.one_mem (hb.grp hk).2, rep_mul, hl _ _ _ _ (blocks_one_one.2 c₁) Level.one_mem Level.one_mem, rep_mul,
      hl _ _ _ _ (blocks_bd h a' b') c₂.1 c₂.2, rep_mul, hx _ (Level.mul_mem f hu)]
  have o := key 1 Level.one_mem
  rw [map_one, Module.End.one_apply] at o
  rw [π.apply_avg e' l fun κ c => (key κ c).trans o.symm, o]
end FirstLc

open scoped TensorProduct in
open FirstLc StandardLc GeneralLinearForms.Main.Top in
theorem c_first (L : Pairs.Place v) : St_first L := by
  intro n m m' h π τ τ' β ⟨ℓ, z, J⟩
  refine Submodule.span_le.2 fun F ⟨Φ, hΦ, c, hc, hF⟩ => ?_
  have := (s_GodementJacquet_St_lcF K v).1
  have := Pairs.Cell.haar L
  have sf (j k) : SFinite (muM L.μ j k) := inferInstance
  obtain ⟨e₁, y, l, -, hl, rfl⟩ := τ.mem_coeffs.1 hc
  obtain ⟨y', y0⟩ := exists_ne (0 : τ'.V)
  obtain ⟨l', hl', l1⟩ := τ'.exists_smooth_functional y0
  obtain ⟨e₂, hl'⟩ := smooth_dual_iff.1 hl'
  obtain ⟨x, hx⟩ := J.surjective z (y ⊗ₜ y')
  obtain ⟨e₃, i₁, i₂⟩ := e₁.exists_le e₂
  obtain ⟨e, i₃, fx⟩ := π.exists_level_le e₃ (Set.finite_singleton x)
  have e0 := norm_pos_iff.2 e.2.1
  obtain ⟨r, r0, hr⟩ := hΦ.2.isCompact.isBounded.exists_pos_norm_le
  obtain ⟨e', i⟩ := Level.exists_lt (v := v) (lt_min e0 (div_pos e0 r0))
  let lam : Module.Dual ℂ π.V := TensorProduct.dualDistrib ℂ _ _ (l ⊗ₜ l') ∘ₗ ℓ
  have hlam g a b w (B : Blocks h g a b) (ha : a ∈ e.grp m) (hb : b ∈ e.grp m') : lam (π.ρ g w) = lam w := by
    simp only [lam, LinearMap.comp_apply, J g a b w B, levi_unit _ _ (Level.norm_det ha) (Level.norm_det hb)]
    induction ℓ w with
    | tmul w w' => simp [hl a (Level.mono (i₃.trans i₁) ha), hl' b (Level.mono (i₃.trans i₂) hb)]
    | add _ _ a b => simp only [map_add, a, b]
  obtain ⟨D, cD, gD, hD⟩ := exists_retract (n := m') e
  obtain ⟨E, pE, hE⟩ := exists_chart L h (s := fun y => of.symm (of y.1 * ((D y.2.2)⁻¹.val * of y.2.1)))
    (Continuous.matrix_mul continuous_fst ((Units.continuous_coe_inv.comp (cD.comp continuous_snd.snd)).matrix_mul continuous_snd.fst))
  let B := Metric.closedBall ((0, 0, of.symm 1) : Rest v m m') ‖e.1‖
  have clo : IsClopen B := by
    simp only [B, ← closedBall_prod_same]
    exact (IsUltrametricDist.isClopen_closedBall _ e0.ne').prod ((IsUltrametricDist.isClopen_closedBall _ e0.ne').prod (IsUltrametricDist.isClopen_closedBall _ e0.ne'))
  let Ψ (y : Rest v m m' × Mx m (kv v)) : ℂ := B.indicator 1 y.1 * Φ y.2
  have ts : Ψ ∘ E.symm ∈ TsF (kv v) n := by
    refine ⟨IsLocallyConstant.comp_continuous (.mul (((LocallyConstant.indicator 1 clo).isLocallyConstant).comp_continuous continuous_fst) (hΦ.1.comp_continuous continuous_snd)) E.symm.continuous,
      HasCompactSupport.comp_homeomorph (.intro ((isCompact_closedBall _ _ : IsCompact B).prod hΦ.2.isCompact) fun y c => ?_) _⟩
    obtain c | c := not_and_or.1 c
    · simp [Ψ, show y.1 ∉ B from c]
    · simp [Ψ, image_eq_zero_of_notMem_tsupport c]
  have key s (w : Rest v m m' × Mx m (kv v)) : integrand (Ψ ∘ E.symm) (π.coef (lam ∘ₗ π.avg e') x) s (E w) = B.indicator 1 w.1 * integrand Φ (τ.coef l y) s w.2 := by
    obtain ⟨w, a⟩ := w
    simp only [integrand, Function.comp, Homeomorph.symm_apply_apply, Ψ]
    by_cases c : w ∈ B
    swap
    · simp [c]
    by_cases c' : Φ a = 0
    · simp [c']
    obtain ⟨c₁, c₂, c₃⟩ : ‖w.1‖ ≤ ‖e.1‖ ∧ ‖w.2.1‖ ≤ ‖e.1‖ ∧ ‖w.2.2 - of.symm 1‖ ≤ ‖e.1‖ := by simpa [Prod.norm_def] using mem_closedBall_iff_norm.1 c
    simp only [pi_norm_le_iff_of_nonneg e0.le] at c₁ c₂
    have hk : bt h 1 (of w.1) (D w.2.2) ∈ e.grp n := blockTriangular_mem_grp_iff.2 ⟨Level.one_mem, gD _, c₁⟩
    obtain ⟨u, hu, uv⟩ := exists_unit e (x := blockMatrix₂ h 1 0 ((D w.2.2)⁻¹.val * of w.2.1) 1) (by
      simpa [forall_lo_hi h, one_apply] using Pairs.entry_mul zero_le_one e0.le (Pairs.mem_integralGL_iff_norm_det_eq_one.1 (inv_mem (gD w.2.2).1)).1 (y := of w.2.1) c₂)
    have d : of (E (w, a)) = (bt h 1 (of w.1) (D w.2.2)).val * blockMatrix₂ h (of a) 0 0 1 * u.val := by
      rw [hE, uv, blockTriangular_val, blockMatrix_mul₂, blockMatrix_mul₂, ← hD _ c₃]
      simp [add_comm, ← of_add_of, -coe_units_inv, ← Matrix.mul_assoc]
    have nd : ‖(of (E (w, a))).det‖ = ‖(of a).det‖ := by
      rw [d, det_mul, det_mul, norm_mul, norm_mul, Level.norm_det hk, Level.norm_det hu, det_blockMatrix]; simp
    rw [nd, Set.indicator_of_mem c]
    obtain k | ⟨a, rfl⟩ := Deligne.StandardInductionStep.cases a
    · rw [Deligne.StandardInductionStep.extendByZero_eq_zero_of_not_isUnit _ k, Deligne.StandardInductionStep.extendByZero_eq_zero_of_not_isUnit _ fun k' => k (WeightedShifting.isUnit_iff.2 (norm_ne_zero_iff.1 (nd ▸ norm_ne_zero_iff.2 (WeightedShifting.isUnit_iff.1 k'))))]
      simp
    rw [show E (w, of.symm a.val) = of.symm (bt h 1 (of w.1) (D w.2.2) * bd h (a, 1) * u).val from d, Pairs.extendByZero_val, Pairs.extendByZero_val, Adm.coef, LinearMap.comp_apply,
      steady L h π (i.trans_le (min_le_left _ _)).le (fx x rfl) hlam ((mul_le_mul_of_nonneg_left (hr _ (subset_tsupport _ c')) (norm_nonneg _)).trans
        ((le_div_iff₀ r0).1 (i.trans_le (min_le_right _ _)).le)) hk (blocks_blockTriangular ..) hu]
    simp only [lam, LinearMap.comp_apply, J _ _ _ _ (blocks_bd h a 1), hx, levi_tmul, sqrtDelta_eq, map_one, absPow_one, map_smul, TensorProduct.dualDistrib_apply, Module.End.one_apply, l1,
      Adm.coef, smul_eq_mul, Pi.one_apply, mul_one, one_mul]
    rw [absPow, mul_comm (exp _), mul_right_comm _ (exp _), mul_assoc _ (exp _), ← exp_add, ← h]
    congr 2
    simp only [GeneralLinearGroup.val_det_apply, Equiv.apply_symm_apply]
    push_cast; ring
  have V : ∫ w, B.indicator (1 : Rest v m m' → ℂ) w ∂vol L m m' ≠ 0 := by
    have : ((muM L.μ m' m).prod (muM L.μ m' m')).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
    have : (vol L m m').IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
    rw [integral_indicator clo.isClosed.measurableSet]
    simpa [Measure.real, ENNReal.toReal_eq_zero_iff] using And.intro (Metric.measure_closedBall_pos (vol L m m') _ e0).ne' (measure_closedBall_lt_top (μ := vol L m m')).ne
  rw [SetLike.mem_coe, ← Submodule.smul_mem_iff _ V]
  refine mem_quotients (c := π.coef (lam ∘ₗ π.avg e') x) ts ⟨x, _, π.smooth_comp_avg e' lam, rfl⟩ ⟨Submodule.smul_mem _ _ hF.1, hF.2.mono fun s c => ?_⟩
  rw [← pE.integrable_comp_emb E.measurableEmbedding, ← pE.integral_comp E.measurableEmbedding]
  refine ⟨((Integrable.of_integral_ne_zero V).mul_prod c.1).congr (.of_forall fun w => (key s w).symm), ?_⟩
  rw [show (fun w => _) = _ from funext (key s), integral_prod_mul, Pi.smul_apply, c.2, smul_eq_mul, mul_left_comm]

end GeneralLinearForms.LocalBijection
