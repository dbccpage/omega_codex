import Gln.AutomorphicForms.GeneralLinear.Proofs.MatrixZetaIntegrals.RightHalfPlane.FinitePart
import Gln.AutomorphicForms.GeneralLinear.Proofs.PeriodLemmas.ArchimedeanEntryBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Operator Topology symmDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.RightHalfPlaneUnitBall
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.DeepCharacters GeneralLinearForms.MatrixZetaIntegrals

open GeneralLinearForms.Proofs₂.AsaiPeriod GeneralLinearForms.Proofs₂.ArchimedeanEntryBound GeneralLinearForms.Proofs₂.FinitePlaceFactorisation

variable {k : Type} [Field k] [NumberField k] {n : ℕ} {v : Pl k}

theorem mb_sub_one_iff_mb_one (A : Matrix (Fin n) (Fin n) (kv v)) : mb (A - 1) 1 ↔ mb A 1 := by
  constructor
  · intro h; have := h.add entryBound_one_one; rwa [sub_add_cancel] at this
  · intro h a b
    rw [Matrix.sub_apply, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h a b) (by rw [norm_neg]; exact entryBound_one_one a b))

theorem inv_iff (hc : AdelicGLComponentProperties k n) (x κ : GL (Fin n) (kv v)) (hκ : κ ∈ KO v n) : mb (x * κ).val 1 ↔ Inv x := by
  have ko := (hc.ko v _).1 hκ
  constructor
  · intro h
    have h2 : mb ((x * κ).val * κ.inv) (1 * 1) := h.mul fun a b => (ko a b).2
    have e : (x * κ).val * κ.inv = x.val := by rw [Units.val_mul, mul_assoc, κ.val_inv, mul_one]
    rw [e, one_mul] at h2; exact h2
  · intro h
    have h2 : mb (x.val * κ.val) (1 * 1) := mb.mul (fun a b => h a b) fun a b => (ko a b).1
    rw [one_mul] at h2; exact h2

theorem gv_jFin_mul_of_ne (hc : AdelicGLComponentProperties k n) (x : GL (Fin n) (kv v)) (y : G k n) {w : Pl k} (hw : w ≠ v) : gv w (finitePlaceEmbedding v x * y) = gv w y := by
  rw [map_mul, (hc.jF v x).2.2 w hw, one_mul]
theorem gv_jFin_mul_self (hc : AdelicGLComponentProperties k n) (x : GL (Fin n) (kv v)) (y : G k n) : gv v (finitePlaceEmbedding v x * y) = x * gv v y := by
  rw [map_mul, (hc.jF v x).2.1]
theorem infinitePart_local_mul (hc : AdelicGLComponentProperties k n) (x : GL (Fin n) (kv v)) (y : G k n) : glInfiniteComponent (finitePlaceEmbedding v x * y) = glInfiniteComponent y := by
  rw [map_mul, (hc.jF v x).1, one_mul]

theorem pv_trace_sub_one (w : Pl k) (y : G k n) : pv w (y.val - 1).trace = ((gv w y).val - 1).trace := by
  rw [Matrix.trace, Matrix.trace, map_sum]
  exact Finset.sum_congr rfl fun a _ => pv_sub_one_entry_eq_gv_sub_one w y a a

theorem testFunction_localEmbedding_mul (hb : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k n) (hpsi : AdelicAnalysis.St_psi) {N a : (Ad k)ˣ} (hN : ‖pv v N.val‖ = 1) (ha : ‖pv v a.val‖ = 1)
    (b : (Fin (n * n) → EE k) → ℝ) (x : GL (Fin n) (kv v)) (y : G k n) (hy : gv v y ∈ KO v n) :
    AdelicMatrixTestFunction N a b (MatrixZetaIntegrals.vec (finitePlaceEmbedding v x * y).val) = if Inv x then AdelicMatrixTestFunction N a b (MatrixZetaIntegrals.vec y.val) else 0 := by
  obtain ⟨p1, _, _, _, p5⟩ := hpsi k
  have ko := (hc.ko v _).1 hy
  have hyv : mb ((gv v y).val - 1) 1 := (mb_sub_one_iff_mb_one _).2 fun a b => (ko a b).1
  have cond : (∀ i, IsIntegralAdele₂ ((N⁻¹).val * (MatrixZetaIntegrals.vec (finitePlaceEmbedding v x * y).val i - MatrixZetaIntegrals.vec 1 i))) ↔
      Inv x ∧ ∀ i, IsIntegralAdele₂ ((N⁻¹).val * (MatrixZetaIntegrals.vec y.val i - MatrixZetaIntegrals.vec 1 i)) := by
    rw [integral_vec_sub_one_iff_norm_le, integral_vec_sub_one_iff_norm_le]
    constructor
    · intro h
      refine ⟨(inv_iff hc x _ hy).1 ((mb_sub_one_iff_mb_one _).1 fun a b => ?_), fun w a b => ?_⟩
      · have := h v a b; rwa [gv_jFin_mul_self hc, hN] at this
      · by_cases hw : w = v
        · subst hw; rw [hN]; exact hyv a b
        · have := h w a b; rwa [gv_jFin_mul_of_ne hc x y hw] at this
    · rintro ⟨h1, h2⟩ w a b
      by_cases hw : w = v
      · subst hw; rw [hN, gv_jFin_mul_self hc]; exact (mb_sub_one_iff_mb_one _).2 ((inv_iff hc x _ hy).2 h1) a b
      · rw [gv_jFin_mul_of_ne hc x y hw]; exact h2 w a b
  by_cases hx : Inv x
  · rw [if_pos hx]
    by_cases h2 : ∀ i, IsIntegralAdele₂ ((N⁻¹).val * (MatrixZetaIntegrals.vec y.val i - MatrixZetaIntegrals.vec 1 i))
    · rw [AdelicMatrixTestFunction, AdelicMatrixTestFunction, if_pos h2, if_pos (cond.2 ⟨hx, h2⟩), dot_vec, dot_vec]
      have e : (pinf ∘ MatrixZetaIntegrals.vec (finitePlaceEmbedding v x * y).val : Fin (n * n) → EE k) = pinf ∘ MatrixZetaIntegrals.vec y.val := by
        have e1 : (pinf ∘ MatrixZetaIntegrals.vec (finitePlaceEmbedding v x * y).val : Fin (n * n) → EE k) = MatrixZetaIntegrals.vec (glInfiniteComponent (finitePlaceEmbedding v x * y)).val := rfl
        rw [e1, infinitePart_local_mul hc]; rfl
      rw [e]
      set t := ((finitePlaceEmbedding v x * y).val - 1).trace
      set t' := (y.val - 1).trace
      have hI : IsIntegralAdele₂ (fn a.val * (t - t')) := fun w => by
        rw [map_mul, component_finitePart_eq hb, map_sub, pv_trace_sub_one, pv_trace_sub_one]
        by_cases hw : w = v
        · subst hw
          rw [norm_mul, ha, one_mul, gv_jFin_mul_self hc]
          rw [sub_eq_add_neg]
          refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
          · exact sum_le _ _ _ zero_le_one fun i _ => (mb_sub_one_iff_mb_one _).2 ((inv_iff hc x _ hy).2 hx) i i
          · rw [norm_neg]; exact sum_le _ _ _ zero_le_one fun i _ => hyv i i
        · rw [gv_jFin_mul_of_ne hc x y hw, sub_self, mul_zero, norm_zero]; exact zero_le_one
      have h1 : psi (fn a.val * (t - t')) = 1 := by
        rw [p5 _ hI, map_mul, infComponent_finitePart hb, zero_mul]; simp [ee]
      have e2 : fn a.val * t = fn a.val * t' + fn a.val * (t - t') := by ring
      rw [e2, p1, h1, mul_one]
    · rw [AdelicMatrixTestFunction, AdelicMatrixTestFunction, if_neg h2, if_neg fun h => h2 (cond.1 h).2]
  · rw [if_neg hx, AdelicMatrixTestFunction, if_neg fun h => hx (cond.1 h).1]

theorem loc_fac (hq : NumberFieldPlaces.St_q1) (hp : TwistsAndConjugates.UniformiserAndDetCompatibility) (hb : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k n) (hc1 : AdelicGLComponentProperties k 1) (ho : ReductionTheory.OmApi k n)
    (hpsi : AdelicAnalysis.St_psi) (hmuv : LocalSphericalIntegrals.LocalHaarMeasureProperties) {N a : (Ad k)ˣ} (hN : ‖pv v N.val‖ = 1) (ha : ‖pv v a.val‖ = 1) {χ : (Ad k)ˣ →* ℂ} {e : ℂ}
    (hch : IsUnramifiedWithValueAt χ v e) {ω : GL (Fin n) (kv v) → ℂ} {f : G k n → ℂ} (hFa : PeriodLemmas.Fa v ω f) (hω : ∀ x ∈ KO v n, ∀ g, ω (g * x) = ω g)
    (h1 : ω 1 = 1) (b : (Fin (n * n) → EE k) → ℝ) (w : ℂ) (x : GL (Fin n) (kv v)) (y : G k n) (hy : gv v y ∈ KO v n) :
    F1 N a χ b f (finitePlaceEmbedding v x * y) * exp (w * lnd (finitePlaceEmbedding v x * y)) =
      (if Inv x then ω x * (e * qs v w) ^ od (GeneralLinearGroup.det x).val else 0) * (F1 N a χ b f y * exp (w * lnd y)) := by
  have e1 : χ (GeneralLinearGroup.det (finitePlaceEmbedding v x * y)) = e ^ od (GeneralLinearGroup.det x).val * χ (GeneralLinearGroup.det y) := by
    rw [map_mul, map_mul, det_jFin hp]; congr 1; exact character_localIdele_eq_zpow_order hmuv hch _
  have e2 : exp (w * lnd (finitePlaceEmbedding v x * y)) = qs v w ^ od (GeneralLinearGroup.det x).val * exp (w * lnd y) := by
    rw [ho.lnd.2.1, Complex.ofReal_add, mul_add, Complex.exp_add, exp_logNormDet_finiteEmbedding_eq_normPower_zpow hq hb hc1 hp hmuv]
  rw [F1, F1, testFunction_localEmbedding_mul hb hc hpsi hN ha b x y hy, fa hc hFa hω h1 y hy x, e1, e2]
  split_ifs
  · rw [mul_zpow]; ring
  · simp

end GeneralLinearForms.Proofs₂.RightHalfPlaneUnitBall
