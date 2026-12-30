import Gln.AutomorphicForms.GeneralLinear.NumberFields.HarmonicAnalysis.KunzeStein.UnipotentMeasures
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.AdelicComparison.MeasureExtensionality
open Filter RamanujanSelberg Matrix MeasureTheory
open scoped ENNReal Classical
noncomputable section
namespace GeneralLinearForms.KunzeStein
open GeneralLinearForms.SymmetricFunctions (Uni dg)
open GeneralLinearForms.Proofs₂.HarishChandraFunction_xi (nu SL LF)
variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] {τ : Measure K} {d n : ℕ} {Kp : ∀ n, Subgroup (GL (Fin n) K)}
local notation "𝔾" => GL (Fin (n + 1)) K
local notation "ℙ" => {p : Fin (n + 1) × Fin (n + 1) // Prod.fst p < Prod.snd p}
local notation "𝕀" => Fin (n + 1) × Fin (n + 1)
namespace lu
open GeneralLinearForms.GodementJacquet (muM Mx)

theorem uncurry (L : LF τ d Kp) : (muM τ (n + 1) (n + 1)).map (fun x (p : 𝕀) => x p.1 p.2) = Measure.pi fun _ => τ := by
  have := sig L
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hs),
    show (fun (x : Mx (n + 1) K) (p : 𝕀) => x p.1 p.2) ⁻¹' Set.univ.pi s = Set.univ.pi fun a => Set.univ.pi fun b => s (a, b) by ext x; simp,
    muM, Measure.pi_pi, Fintype.prod_prod_type]
  simp only [Measure.pi_pi]

def asm (q : (ℙ → K) × (ℙ → K) × (Fin (n + 1) → K)) (p : 𝕀) : K :=
  if h : p.1 < p.2 then q.2.1 ⟨p, h⟩ else if h : p.2 < p.1 then q.1 ⟨(p.2, p.1), h⟩ else q.2.2 p.1
theorem asm_meas : Measurable (asm : _ → 𝕀 → K) := measurable_pi_iff.2 fun p => by
  unfold asm; split_ifs <;> fun_prop
theorem asm_lo (q : (ℙ → K) × (ℙ → K) × (Fin (n + 1) → K)) (p : ℙ) : asm q (p.1.2, p.1.1) = q.1 p := by
  rw [asm, dif_neg (not_lt.2 p.2.le), dif_pos p.2]
theorem asm_up (q : (ℙ → K) × (ℙ → K) × (Fin (n + 1) → K)) (p : ℙ) : asm q p.1 = q.2.1 p := by
  rw [asm, dif_pos p.2]
theorem assemble_diagonal_apply (q : (ℙ → K) × (ℙ → K) × (Fin (n + 1) → K)) (a : Fin (n + 1)) : asm q (a, a) = q.2.2 a := by
  simp [asm]

theorem split (g : 𝕀 → ℝ≥0∞) : ∏ p, g p = (∏ p : ℙ, g (p.1.2, p.1.1)) * ((∏ p : ℙ, g p.1) * ∏ a, g (a, a)) := by
  have e : ∀ g : 𝕀 → ℝ≥0∞, ∏ p : ℙ, g p.1 = ∏ a, ∏ b, if a < b then g (a, b) else 1 := fun g => by
    rw [← Finset.prod_subtype (Finset.univ.filter fun p : 𝕀 => p.1 < p.2) (by simp) g, Finset.prod_filter, Fintype.prod_prod_type]
  rw [e g, e fun p => g (p.2, p.1), Finset.prod_comm, Fintype.prod_prod_type, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [show g (a, a) = ∏ b, if a = b then g (a, b) else 1 by simp, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun b _ => ?_
  rcases lt_trichotomy a b with h | h | h
  · simp [h, h.ne, h.not_gt]
  · simp [h]
  · simp [h, h.ne', h.not_gt]

theorem asm_map (L : LF τ d Kp) :
    ((Measure.pi fun _ : ℙ => τ).prod ((Measure.pi fun _ : ℙ => τ).prod (Measure.pi fun _ : Fin (n + 1) => τ))).map asm = Measure.pi fun _ => τ := by
  have := sig L
  refine (Measure.pi_eq fun s hs => ?_).symm
  have : asm ⁻¹' Set.univ.pi s = (Set.univ.pi fun p : ℙ => s (p.1.2, p.1.1)) ×ˢ (Set.univ.pi fun p : ℙ => s p.1) ×ˢ (Set.univ.pi fun a => s (a, a)) := by
    ext q
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi]
    refine ⟨fun h => ⟨fun p => asm_lo q p ▸ h _, fun p => asm_up q p ▸ h _, fun a => assemble_diagonal_apply q a ▸ h _⟩, fun ⟨h1, h2, h3⟩ ⟨a, b⟩ => ?_⟩
    rcases lt_trichotomy a b with h | rfl | h
    · exact (asm_up q ⟨(a, b), h⟩).symm ▸ h2 ⟨(a, b), h⟩
    · exact (assemble_diagonal_apply q a).symm ▸ h3 a
    · exact (asm_lo q ⟨(b, a), h⟩).symm ▸ h1 ⟨(b, a), h⟩
  rw [Measure.map_apply asm_meas (MeasurableSet.univ_pi hs), this, Measure.prod_prod, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, Measure.pi_pi,
    split fun p => τ (s p)]

theorem pi_mulHaar_eq_withDensity (L : LF τ d Kp) {ι : Type} [Fintype ι] : (Measure.pi fun _ : ι => dm τ d) = (Measure.pi fun _ : ι => τ).withDensity fun t => ∏ i, (md d (t i))⁻¹ := by
  have := sig L
  have := sigmaFinite_mulHaar L
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi,
    GeneralLinearForms.Proofs₂.AdelicComparisonZetaIntegral.lint_pi (fun i => τ.restrict (s i)) (fun _ x => (md d x)⁻¹) fun _ => measurable_modulus₂.inv]
  exact Finset.prod_congr rfl fun i _ => (withDensity_apply _ (hs i)).symm

def nz (t : K) : K := if t = 0 then 1 else t
theorem nz_ne (t : K) : nz t ≠ 0 := by unfold nz; split_ifs with h; exacts [one_ne_zero, h]
theorem nz_meas : Measurable (nz : K → K) := Measurable.ite (measurableSet_singleton 0) measurable_const measurable_id
def c1 (p : 𝕀) (z : 𝕀 → K) : K := if p.1 < p.2 then nz (z (p.2, p.2)) else 1
def c2 (p : 𝕀) (z : 𝕀 → K) : K := if p.2 < p.1 then nz (z (p.2, p.2)) else 1
def f2 (p : 𝕀) (z : 𝕀 → K) : K := ∑ k, if k < p.1 ∧ k < p.2 then z (p.1, k) * z (k, p.2) else 0
def T1 (z : 𝕀 → K) (p : 𝕀) : K := c1 p z * z p + 0
def T2 (z : 𝕀 → K) (p : 𝕀) : K := c2 p z * z p + f2 p z
theorem c1_meas (p : 𝕀) : Measurable (c1 p : _ → K) := by
  have := nz_meas (K := K); unfold c1; split_ifs <;> fun_prop
theorem c2_meas (p : 𝕀) : Measurable (c2 p : _ → K) := by
  have := nz_meas (K := K); unfold c2; split_ifs <;> fun_prop
theorem f2_meas (p : 𝕀) : Measurable (f2 p : _ → K) := Finset.measurable_sum _ fun k _ => by split_ifs <;> fun_prop
theorem T2_meas : Measurable (T2 : _ → 𝕀 → K) := measurable_pi_iff.2 fun p => ((c2_meas p).mul (measurable_pi_apply p)).add (f2_meas p)

theorem chg (L : LF τ d Kp) {H : (𝕀 → K) → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ z, H z ∂(Measure.pi fun _ => τ) = ∫⁻ z, (H (T2 (T1 z)) * ∏ p, md d (c2 p (T1 z))) * ∏ p, md d (c1 p z) ∂(Measure.pi fun _ => τ) := by
  have a2 := uni.tri L (fun p : 𝕀 => p.1.val + p.2.val) c2_meas f2_meas (fun p z => by unfold c2; split_ifs; exacts [nz_ne _, one_ne_zero])
    (fun p x y h => by
      unfold c2; split_ifs with h1
      · rw [h (p.2, p.2) (by have : p.2.val < p.1.val := h1; simp only; omega)]
      · rfl)
    (fun p x y h => Finset.sum_congr rfl fun k _ => by
      split_ifs with h1
      · rw [h (p.1, k) (by have : k.val < p.2.val := h1.2; simp only; omega), h (k, p.2) (by have : k.val < p.1.val := h1.1; simp only; omega)]
      · rfl) hH
  have a1 := uni.tri L (fun p : 𝕀 => if p.1 = p.2 then 0 else 1) (φ := fun _ _ => 0) c1_meas (fun _ => measurable_const)
    (fun p z => by unfold c1; split_ifs; exacts [nz_ne _, one_ne_zero])
    (fun p x y h => by
      unfold c1; split_ifs with h1
      · rw [h (p.2, p.2) (by simp [h1.ne])]
      · rfl) (fun _ _ _ _ => rfl) (F := fun z => H (T2 z) * ∏ p, md d (c2 p z))
    ((hH.comp T2_meas).mul (Finset.measurable_prod _ fun p _ => measurable_modulus₂.comp (c2_meas p)))
  exact (a1.trans a2).symm

theorem mat (z : 𝕀 → K) (h : ∀ a, z (a, a) ≠ 0) :
    (of fun a b => T2 (T1 z) (a, b)) = (um n fun p => z (p.1.2, p.1.1))ᵀ * (um n fun p => z p.1) * diagonal fun a => z (a, a) := by
  ext a b
  rw [mul_diagonal, mul_apply, Finset.sum_mul, of_apply, T2, f2,
    show c2 (a, b) (T1 z) * T1 z (a, b) = ∑ k, if min a b = k then c2 (a, b) (T1 z) * T1 z (a, b) else 0 by simp, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [transpose_apply, um_apply_eq_dite, T1, c1, c2, nz, lt_irrefl, if_false, one_mul, add_zero, h, dite_eq_ite]
  rcases lt_trichotomy k a with h1 | rfl | h1 <;> rcases lt_trichotomy k b with h2 | rfl | h2
  · simp [h1, h2, h1.not_gt, (lt_min h1 h2).ne']; ring
  · simp [h1, h1.not_gt, h1.le]; ring
  · simp [h2.not_gt, h2.ne', ((min_le_right a b).trans_lt h2).ne]
  · simp [h2, h2.not_gt, h2.le]; ring
  · simp
  · simp [h2.not_gt, h2.ne', ((min_le_right k b).trans_lt h2).ne]
  all_goals simp [h1.not_gt, h1.ne', ((min_le_left a _).trans_lt h1).ne]

theorem jac (z : 𝕀 → K) (h : ∀ a, z (a, a) ≠ 0) : (∏ p, md d (c2 p (T1 z))) * ∏ p, md d (c1 p z) = ∏ a, md d (z (a, a)) ^ n := by
  rw [← Finset.prod_mul_distrib, Fintype.prod_prod_type_right]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ b), Finset.prod_congr rfl (g := fun _ => md d (z (b, b))), Finset.prod_const]
  · simp [c1, c2, modulus_one₂]
  · intro a ha
    rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase ha) with h1 | h1 <;> simp [c1, c2, T1, nz, h, h1, h1.not_gt, modulus_one₂]
end lu

open lu GeneralLinearForms.GodementJacquet.MatrixIwasawaIntegration in
theorem lu (L : LF τ d Kp) : BigCellIntegrationFormula τ d n := by
  intro f hf
  have := sig L
  have := sFinite_dy (n := n) L
  have := sFinite_da (n := n) L
  have mW := GeneralLinearForms.Proofs₂.HarishChandraFunction_xi.fm (K := K) (n := n + 1) (d := d)
  have m1 : Measurable fun x : GeneralLinearForms.GodementJacquet.Mx (n + 1) K => f (gl n (of x)) := hf.comp (meas_gl fun a b => by simp only [of_apply]; fun_prop)
  have mc : Measurable fun (z : 𝕀 → K) a b => z (a, b) := by fun_prop
  have mH := (mW.fun_comp mc).fun_mul (m1.fun_comp mc)
  have mD : Measurable fun t : Fin (n + 1) → K => ∏ i, (md d (t i))⁻¹ := Finset.measurable_prod _ fun i _ => (measurable_modulus₂.comp (measurable_pi_apply i)).inv
  have mG : Measurable fun q : (ℙ → K) × (ℙ → K) × (Fin (n + 1) → K) => (∏ i, (md d (q.2.2 i))⁻¹) * f (gl n (um n q.1)ᵀ * gl n (um n q.2.1) * gl n (diagonal q.2.2)) :=
    (mD.comp measurable_snd.snd).mul (hf.comp (((meas_v.comp measurable_fst).mul (meas_y.comp measurable_snd.fst)).mul (meas_a.comp measurable_snd.snd)))
  have ms : Measurable fun z : 𝕀 → K => ((fun p => z (p.1.2, p.1.1), fun p => z p.1, fun a => z (a, a)) : (ℙ → K) × (ℙ → K) × (Fin (n + 1) → K)) := by fun_prop
  have ae : ∀ᵐ z ∂Measure.pi fun _ : 𝕀 => τ, ∀ p, z p ≠ 0 :=
    ae_all_iff.2 fun i => (Measure.tendsto_eval_ae_ae (μ := fun _ : 𝕀 => τ) (i := i)).eventually (ae_ne L 0)
  calc _ = ∫⁻ g, f (gl n (of (e g))) ∂nu d τ := lintegral_congr fun g => congrArg f (gl_coe g).symm
    _ = ∫⁻ z : 𝕀 → K, GeneralLinearForms.Proofs₂.HarishChandraFunction_xi.f d (fun a b => z (a, b)) * f (gl n (of fun a b => z (a, b))) ∂(Measure.pi fun _ => τ) := by
        rw [← lintegral_map m1 me.measurable, GeneralLinearForms.Proofs₂.HarishChandraFunction_xi.map_nu τ (L.lin _).1, GeneralLinearForms.Proofs₂.HarishChandraFunction_xi.rho,
          lintegral_withDensity_eq_lintegral_mul _ mW m1, ← uncurry L, lintegral_map mH (by fun_prop)]
        rfl
    _ = ∫⁻ z : 𝕀 → K, (∏ i, (md d (z (i, i)))⁻¹) * f (gl n (um n fun p => z (p.1.2, p.1.1))ᵀ * gl n (um n fun p => z p.1) * gl n (diagonal fun a => z (a, a)))
          ∂(Measure.pi fun _ => τ) := by
        rw [chg L mH]
        refine lintegral_congr_ae (ae.mono fun z hz => ?_)
        have h : ∀ a, z (a, a) ≠ 0 := fun a => hz _
        have hd : ∏ a, z (a, a) ≠ 0 := Finset.prod_ne_zero_iff.2 fun a _ => h a
        dsimp only
        rw [mul_assoc, jac z h, GeneralLinearForms.Proofs₂.HarishChandraFunction_xi.f, GeneralLinearForms.Proofs₂.HarishChandraFunction_xi.w, mat z h, mul_right_comm]
        congr 1
        · rw [det_mul, det_mul, det_transpose, det_upperUnitriangular₂, det_upperUnitriangular₂, det_diagonal, one_mul, one_mul, ENNReal.ofReal_pow (by positivity),
            ENNReal.ofReal_inv_of_pos (pow_pos (norm_pos_iff.2 hd) _), ← md_eq_ofReal_norm_pow, ← modulus_inv hd, ← Finset.prod_inv_distrib, modulus_prod₂, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun a _ => ?_
          rw [modulus_inv (h a), pow_succ', mul_assoc, ← mul_pow, ENNReal.inv_mul_cancel (md_ne_zero_of_ne_zero (h a)) (md_apply_ne_top _), one_pow, mul_one]
        · exact congrArg f (gl_eq (by rw [Units.val_mul, Units.val_mul, val_gl_upperUnitriangular, val_gl_upperUnitriangular_transpose, gl_val (by rwa [det_diagonal])]))
    _ = _ := by
        rw [← asm_map L, lintegral_map (mG.fun_comp ms) asm_meas]
        simp only [asm_lo, asm_up, assemble_diagonal_apply]
        have m3 : Measurable fun q : (𝔾 × 𝔾) × 𝔾 => f (q.1.1 * q.1.2 * q.2) := by fun_prop
        have m2 := m3.lintegral_prod_right' (ν := da τ d n)
        rw [lintegral_prod _ mG.aemeasurable, lintegral_lowerUnipotentMeasure (m2.lintegral_prod_right' (ν := dy τ n))]
        refine lintegral_congr fun v => ?_
        rw [lintegral_prod _ (mG.fun_comp measurable_prodMk_left).aemeasurable, lintegral_upperUnipotentMeasure (m2.fun_comp measurable_prodMk_left)]
        refine lintegral_congr fun y => ?_
        have m4 := m3.fun_comp (measurable_prodMk_left (x := (gl n (um n v)ᵀ, gl n (um n y))))
        rw [lintegral_torusMeasure m4, pi_mulHaar_eq_withDensity L, lintegral_withDensity_eq_lintegral_mul _ mD (m4.fun_comp meas_a)]
        rfl
end GeneralLinearForms.KunzeStein
