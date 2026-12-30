import Gln.Functoriality.SmallRank.AutomorphicForms.SiegelEisenstein.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.SiegelEisenstein.BruhatRationalCosets
import Gln.Functoriality.SmallRank.Adeles.UnitaryGroups.SmoothedCuspidalDecay
import Gln.Functoriality.SmallRank.Adeles.UnitaryGroups.SiegelParabolicDatum
import Gln.Functoriality.SmallRank.AutomorphicForms.SiegelEisenstein.ConjugateDualRepresentation
section
open Matrix Module NumberField MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.SiegelIntertwiningOperator
open SymplecticTransfer UnitaryLift
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG tG)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem J_mul (M : Matrix (Fin n) (Fin n) (AdeleRingProduct E)) (i j : Fin n) : ((Jn n (AdeleRingProduct E)).val * M) i j = M i.rev j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i.rev]
  · simp [Jn_val]
  · intro b _ hb; simp [Jn_val, hb]
  · simp
theorem mul_J (M : Matrix (Fin n) (Fin n) (AdeleRingProduct E)) (i j : Fin n) : (M * (Jn n (AdeleRingProduct E)).val) i j = M i j.rev := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j.rev]
  · simp [Jn_val]
  · intro b _ hb
    have : j ≠ b.rev := fun h => hb (by rw [h, Fin.rev_rev])
    simp [Jn_val, this]
  · simp
theorem starInvolution_val (g : GL (Fin n) (AdeleRingProduct E)) :
    (stU g).val = (Jn n (AdeleRingProduct E)).val * (g⁻¹).valᴴ * (Jn n (AdeleRingProduct E)).val := by
  refine Matrix.ext fun i j => ?_
  have e : (stU g).val i j = star ((g⁻¹).val j.rev i.rev) := rfl
  rw [e, mul_J, J_mul]; rfl
theorem starInvolution_inv_conjTranspose (g : GL (Fin n) (AdeleRingProduct E)) :
    ((stU g)⁻¹).valᴴ = (Jn n (AdeleRingProduct E)).val * g.val * (Jn n (AdeleRingProduct E)).val := by
  refine Matrix.ext fun i j => ?_
  have e : ((stU g)⁻¹).val j i = star (g.val i.rev j.rev) := by
    rw [← UnitaryHeckeSmoothing.starInvolution_inv]
    show star ((g⁻¹⁻¹).val i.rev j.rev) = _
    rw [inv_inv]
  rw [conjTranspose_apply, e, star_star, mul_J, J_mul]
theorem Jn_mul_Jn_eq_one : (Jn n (AdeleRingProduct E)).val * (Jn n (AdeleRingProduct E)).val = 1 := by
  rw [← Units.val_mul, Jn_mul_self_eq_one, Units.val_one]
theorem weylElement_mul_levi (g : GL (Fin n) (AdeleRingProduct E)) : w0 n (AdeleRingProduct E) * mH g = mH (stU g) * w0 n (AdeleRingProduct E) := by
  refine Subtype.ext (Units.ext ?_)
  show UnitaryLift.mat (w0 n (AdeleRingProduct E) * mH g) = UnitaryLift.mat (mH (stU g) * w0 n (AdeleRingProduct E))
  rw [mat_mul, mat_mul, SiegelBruhatDecomposition.mat_w0, SiegelBruhatDecomposition.mat_siegelLevi, SiegelBruhatDecomposition.mat_siegelLevi, starInvolution_inv_conjTranspose, starInvolution_val, fromBlocks_multiply, fromBlocks_multiply]
  simp [Matrix.mul_assoc, Jn_mul_Jn_eq_one]
theorem weylElement_inv_mul_adelicLevi (a : LA E n) : (w0 n (AdeleRingProduct E))⁻¹ * mA a = mA (stA a) * (w0 n (AdeleRingProduct E))⁻¹ := by
  rw [SiegelBruhatDecomposition.w0_inv]
  show w0 n (AdeleRingProduct E) * mH (jG a) = mH (jG (stA a)) * w0 n (AdeleRingProduct E)
  rw [stA, LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self, weylElement_mul_levi]
theorem absDet_inv₃ (a : LA E n) : adL a⁻¹ = (adL a)⁻¹ := by rw [adL, AutomorphicRepresentationsGL.adelicDet_inv, AutomorphicRepresentationsGL.ideleNorm_inv, adL]
section int
variable {ν : Measure (SiegelUnipotentRadical n (AdeleRingProduct E))} {F : Set (SiegelUnipotentRadical n (AdeleRingProduct E))}
set_option synthInstance.maxHeartbeats 400000 in
theorem int_conj (hq : IsQ (ΓH E n) (SiegelUnipotentRadical n (AdeleRingProduct E)) ν F) (a : LA E n) (Φ : AdelicUnitaryNN E n → ℂ) (x : AdelicUnitaryNN E n) :
    ∫ u : SiegelUnipotentRadical n (AdeleRingProduct E), Φ ((w0 n (AdeleRingProduct E))⁻¹ * u.1 * (mA a * x)) ∂ν =
      ((adL a ^ (n : ℝ) : ℝ) : ℂ) * ∫ u : SiegelUnipotentRadical n (AdeleRingProduct E), Φ (mA (stA a) * ((w0 n (AdeleRingProduct E))⁻¹ * u.1 * x)) ∂ν := by
  have := hq.1
  have e : ∀ u : SiegelUnipotentRadical n (AdeleRingProduct E), (w0 n (AdeleRingProduct E))⁻¹ * u.1 * (mA a * x) =
      mA (stA a) * ((w0 n (AdeleRingProduct E))⁻¹ * (Hh.cU a⁻¹ u).1 * x) := fun u => by
    rw [← mul_assoc, mul_assoc (w0 n (AdeleRingProduct E))⁻¹ u.1, ParabolicIntegrationFormulas.um, ← mul_assoc (w0 n (AdeleRingProduct E))⁻¹ (mA a), weylElement_inv_mul_adelicLevi]
    simp only [mul_assoc]
  simp only [e]
  set G : SiegelUnipotentRadical n (AdeleRingProduct E) → ℂ := fun u => Φ (mA (stA a) * ((w0 n (AdeleRingProduct E))⁻¹ * u.1 * x))
  have e2 : ∫ u, G (Hh.cU a⁻¹ u) ∂ν = ∫ u, G u ∂(ν.map (Hh.cU a⁻¹)) :=
    ((Hh.cU a⁻¹).toHomeomorph.measurableEmbedding.integral_map G).symm
  show ∫ u, G (Hh.cU a⁻¹ u) ∂ν = _
  rw [e2, ParabolicIntegrationFormulas.map_conj_eq_modulus_smul hq, integral_smul_measure, ENNReal.toReal_ofReal (Real.rpow_nonneg (UnitaryHeckeSmoothing.absDet_pos₂ _).le _), absDet_inv₃,
    Real.inv_rpow (UnitaryHeckeSmoothing.absDet_pos₂ _).le, Real.rpow_neg (UnitaryHeckeSmoothing.absDet_pos₂ _).le, inv_inv, Complex.real_smul]
theorem U_comm (u v : SiegelUnipotentRadical n (AdeleRingProduct E)) : u.1 * v.1 = v.1 * u.1 := by
  obtain ⟨b, hb⟩ := SiegelBruhatDecomposition.mem_U.1 u.2
  obtain ⟨c, hc⟩ := SiegelBruhatDecomposition.mem_U.1 v.2
  refine Subtype.ext (Units.ext ?_)
  show UnitaryLift.mat (u.1 * v.1) = UnitaryLift.mat (v.1 * u.1)
  rw [mat_mul, mat_mul, ← hb, ← hc, SiegelBruhatDecomposition.mat_siegelUnipotent₂, SiegelBruhatDecomposition.mat_siegelUnipotent₂, fromBlocks_multiply, fromBlocks_multiply]
  simp [add_comm]
end int
theorem norm_exp_mul_log_siegelHeight (hs : SiegelHeightProperties E n) (s : ℂ) (y : AdelicUnitaryNN E n) :
    ‖Complex.exp (s * (Real.log (hH y) : ℂ))‖ = hH y ^ s.re := by
  rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Real.rpow_def_of_pos (hs.2.1 y), mul_comm]
theorem norm_heightPowerMul_le (hs : SiegelHeightProperties E n) (s : ℂ) {w : AdelicUnitaryNN E n → ℂ} {Bw : ℝ} (hb : ∀ x, ‖w x‖ ≤ Bw * hH x ^ ((n : ℝ) / 2)) (y : AdelicUnitaryNN E n) :
    ‖UnitaryHeckeSmoothing.heightPowerMul s w y‖ ≤ Bw * hH y ^ (s.re + (n : ℝ) / 2) := by
  rw [UnitaryHeckeSmoothing.heightPowerMul, norm_mul, norm_exp_mul_log_siegelHeight hs, Real.rpow_add (hs.2.1 y)]
  have := mul_le_mul_of_nonneg_left (hb y) (Real.rpow_nonneg (hs.2.1 y).le s.re)
  linarith
section M
variable {ν : Measure (SiegelUnipotentRadical n (AdeleRingProduct E))} {F : Set (SiegelUnipotentRadical n (AdeleRingProduct E))} {w : AdelicUnitaryNN E n → ℂ} {Bw : ℝ} {s : ℂ}
set_option synthInstance.maxHeartbeats 400000 in
theorem M_int (hs : SiegelHeightProperties E n) (hht : Continuous (ht (E := E) (ι := EvenUnitaryIndex n))) (hh1 : ∀ g, 1 ≤ ht (E := E) (ι := EvenUnitaryIndex n) g)
    (hq : IsQ (ΓH E n) (SiegelUnipotentRadical n (AdeleRingProduct E)) ν F) (cw : Continuous w) (hb : ∀ x, ‖w x‖ ≤ Bw * hH x ^ ((n : ℝ) / 2))
    (hσ : (n : ℝ) / 2 < s.re) (y : AdelicUnitaryNN E n) :
    Integrable (fun u : SiegelUnipotentRadical n (AdeleRingProduct E) => UnitaryHeckeSmoothing.heightPowerMul s w ((w0 n (AdeleRingProduct E))⁻¹ * u.1 * y)) ν := by
  have := hq.1
  have h1 := (SiegelBruhatDecomposition.int_w0 hs hht hh1 hq (σ := s.re + (n : ℝ) / 2) (by linarith) y).const_mul Bw
  refine h1.mono' ?_ (.of_forall fun u => norm_heightPowerMul_le hs s hb _)
  exact ((UnitaryHeckeSmoothing.continuous_heightPowerMul hs s cw).comp (by fun_prop)).aestronglyMeasurable
set_option synthInstance.maxHeartbeats 400000 in
theorem M_cont (hs : SiegelHeightProperties E n) (hK : IsCompact (AdelicMaximalCompactH E n : Set (AdelicUnitaryNN E n))) (hht : Continuous (ht (E := E) (ι := EvenUnitaryIndex n)))
    (hh1 : ∀ g, 1 ≤ ht (E := E) (ι := EvenUnitaryIndex n) g) (hq : IsQ (ΓH E n) (SiegelUnipotentRadical n (AdeleRingProduct E)) ν F) (cw : Continuous w)
    (hb : ∀ x, ‖w x‖ ≤ Bw * hH x ^ ((n : ℝ) / 2)) (hσ : (n : ℝ) / 2 < s.re) :
    Continuous fun x : AdelicUnitaryNN E n => ∫ u : SiegelUnipotentRadical n (AdeleRingProduct E), UnitaryHeckeSmoothing.heightPowerMul s w ((w0 n (AdeleRingProduct E))⁻¹ * u.1 * x) ∂ν := by
  have := hq.1
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  obtain ⟨V, hV, hV1⟩ := exists_compact_mem_nhds (1 : AdelicUnitaryNN E n)
  obtain ⟨C, C0, hC⟩ := SiegelBruhatDecomposition.siegelHeight_mul_le_of_isCompact hs hK hV
  set σ := s.re + (n : ℝ) / 2 with hσ'
  have σ0 : 0 ≤ σ := by
    have : (0 : ℝ) ≤ (n : ℝ) / 2 := by positivity
    linarith
  have B0 : 0 ≤ Bw := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hb 1)) (Real.rpow_pos_of_pos (hs.2.1 _) _)
  have hs' : (fun y => x₀⁻¹ * y) ⁻¹' V ∈ 𝓝 x₀ :=
    (continuous_const_mul x₀⁻¹).continuousAt.preimage_mem_nhds (by rw [inv_mul_cancel]; exact hV1)
  have cF := UnitaryHeckeSmoothing.continuous_heightPowerMul hs s cw
  refine continuousAt_of_dominated (bound := fun u : SiegelUnipotentRadical n (AdeleRingProduct E) =>
    Bw * (C ^ σ * hH ((w0 n (AdeleRingProduct E))⁻¹ * u.1 * x₀) ^ σ)) (.of_forall fun x =>
      (cF.comp (by fun_prop)).aestronglyMeasurable) ?_ ?_ (.of_forall fun u => (cF.comp (by fun_prop)).continuousAt)
  · filter_upwards [hs'] with y hy
    refine .of_forall fun u => (norm_heightPowerMul_le hs s hb _).trans (mul_le_mul_of_nonneg_left ?_ B0)
    have e : (w0 n (AdeleRingProduct E))⁻¹ * u.1 * y = (w0 n (AdeleRingProduct E))⁻¹ * u.1 * x₀ * (x₀⁻¹ * y) := by group
    rw [e, ← Real.mul_rpow C0.le (hs.2.1 _).le]
    exact Real.rpow_le_rpow (hs.2.1 _).le (hC _ _ hy) σ0
  · exact ((SiegelBruhatDecomposition.int_w0 hs hht hh1 hq (σ := σ) (by linarith) x₀).const_mul (C ^ σ)).const_mul Bw
theorem intertwining_integral_fixed {f Φ : AdelicUnitaryNN E n → ℂ} (hf : AutomorphicRepresentationsGL.IsRightTranslationFinite (AdelicMaximalCompactH E n : Set (AdelicUnitaryNN E n)) f) (hE : HasCompactTypeInTranslateSpan f Φ)
    (hi : ∀ y, Integrable (fun u : SiegelUnipotentRadical n (AdeleRingProduct E) => Φ ((w0 n (AdeleRingProduct E))⁻¹ * u.1 * y)) ν) :
    HasCompactTypeInTranslateSpan f fun x => ∫ u : SiegelUnipotentRadical n (AdeleRingProduct E), Φ ((w0 n (AdeleRingProduct E))⁻¹ * u.1 * x) ∂ν := fun x => by
  have := UnitaryHeckeSmoothing.T_int hf (ν := ν) (g := fun u : SiegelUnipotentRadical n (AdeleRingProduct E) => onK Φ ((w0 n (AdeleRingProduct E))⁻¹ * u.1 * x)) (fun u => hE _)
    fun k => (hi (x * k.1)).congr (.of_forall fun u => by simp only [onK, mul_assoc])
  have e : onK (fun x => ∫ u : SiegelUnipotentRadical n (AdeleRingProduct E), Φ ((w0 n (AdeleRingProduct E))⁻¹ * u.1 * x) ∂ν) x =
      fun k => ∫ u : SiegelUnipotentRadical n (AdeleRingProduct E), onK Φ ((w0 n (AdeleRingProduct E))⁻¹ * u.1 * x) k ∂ν := funext fun k => by
    simp only [onK, mul_assoc]
  rw [e]; exact this
theorem M_U (hq : IsQ (ΓH E n) (SiegelUnipotentRadical n (AdeleRingProduct E)) ν F) (Φ : AdelicUnitaryNN E n → ℂ) {v : AdelicUnitaryNN E n} (hv : v ∈ SiegelUnipotentRadical n (AdeleRingProduct E)) (x : AdelicUnitaryNN E n) :
    ∫ u : SiegelUnipotentRadical n (AdeleRingProduct E), Φ ((w0 n (AdeleRingProduct E))⁻¹ * u.1 * (v * x)) ∂ν = ∫ u : SiegelUnipotentRadical n (AdeleRingProduct E), Φ ((w0 n (AdeleRingProduct E))⁻¹ * u.1 * x) ∂ν := by
  have := hq.1
  have e : ∀ u : SiegelUnipotentRadical n (AdeleRingProduct E), (w0 n (AdeleRingProduct E))⁻¹ * u.1 * (v * x) =
      (w0 n (AdeleRingProduct E))⁻¹ * ((⟨v, hv⟩ : SiegelUnipotentRadical n (AdeleRingProduct E)) * u).1 * x := fun u => by
    rw [Subgroup.coe_mul, U_comm ⟨v, hv⟩ u]; simp only [mul_assoc]
  simp only [e]
  exact integral_mul_left_eq_self (fun u : SiegelUnipotentRadical n (AdeleRingProduct E) => Φ ((w0 n (AdeleRingProduct E))⁻¹ * u.1 * x)) _
end M
end UnitaryWhittaker.SiegelIntertwiningOperator
end
end
section
open Matrix Module NumberField MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.SiegelIntertwiningOperator
open SymplecticTransfer UnitaryLift
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG tG)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

variable {π : AutomorphicRepresentationsGL.Cusp E (Fin n)}
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem M_levi (hs : SiegelHeightProperties E n) (S : Setup π) {du : Bool} {w : AdelicUnitaryNN E n → ℂ} (hw : Sec π du w) {Bw : ℝ}
    (hb : ∀ x, ‖w x‖ ≤ Bw * hH x ^ ((n : ℝ) / 2)) (hht : Continuous (ht (E := E) (ι := EvenUnitaryIndex n)))
    (hh1 : ∀ g, 1 ≤ ht (E := E) (ι := EvenUnitaryIndex n) g) {ν : Measure (SiegelUnipotentRadical n (AdeleRingProduct E))} {F : Set (SiegelUnipotentRadical n (AdeleRingProduct E))}
    (hq : IsQ (ΓH E n) (SiegelUnipotentRadical n (AdeleRingProduct E)) ν F) {s : ℂ} (hσ : (n : ℝ) / 2 < s.re) (x : AdelicUnitaryNN E n) :
    ∃ φ ∈ π.1, ∀ a, UnitaryHeckeSmoothing.heightPowerMul s (fun x => ∫ u : SiegelUnipotentRadical n (AdeleRingProduct E), UnitaryHeckeSmoothing.heightPowerMul s w ((w0 n (AdeleRingProduct E))⁻¹ * u.1 * x) ∂ν) (mA a * x) =
      (adL a ^ ((n : ℝ) / 2) : ℝ) * φ (if !du then stA a else a) := by
  have := hq.1
  have : SFinite ν := Hh.sfU ν
  set ρ : ℝ := (n : ℝ) / 2 with hρ
  have Apos : ∀ b : LA E n, 0 < adL b ^ ρ := fun b => Real.rpow_pos_of_pos (UnitaryHeckeSmoothing.absDet_pos₂ b) _
  have Ane : ∀ b : LA E n, ((adL b ^ ρ : ℝ) : ℂ) ≠ 0 := fun b => by exact_mod_cast (Apos b).ne'
  obtain ⟨P, hPd⟩ : ∃ P : AdelicUnitaryNN E n → LA E n → ℂ, ∀ y b,
      P y b = ((adL (UnitaryHeckeSmoothing.τd du b) ^ ρ : ℝ) : ℂ)⁻¹ * w (mA (UnitaryHeckeSmoothing.τd du b) * y) := ⟨_, fun _ _ => rfl⟩
  have hP : ∀ y, P y ∈ π.1 := fun y => by
    obtain ⟨φ, hφ, e⟩ := hw.2.2.2 y
    convert hφ using 1
    funext b
    have := e (UnitaryHeckeSmoothing.τd du b)
    have e' : (if du then stA (UnitaryHeckeSmoothing.τd du b) else UnitaryHeckeSmoothing.τd du b) = b := UnitaryHeckeSmoothing.τd_τd du b
    rw [e'] at this
    rw [hPd, this, ← mul_assoc, inv_mul_cancel₀ (Ane _), one_mul]
  have wP : ∀ y b, w (mA b * y) = ((adL b ^ ρ : ℝ) : ℂ) * P y (UnitaryHeckeSmoothing.τd du b) := fun y b => by
    rw [hPd, UnitaryHeckeSmoothing.τd_τd, ← mul_assoc, mul_inv_cancel₀ (Ane _), one_mul]
  obtain ⟨yu, hyu⟩ : ∃ yu : SiegelUnipotentRadical n (AdeleRingProduct E) → AdelicUnitaryNN E n, ∀ u, yu u = (w0 n (AdeleRingProduct E))⁻¹ * u.1 * x := ⟨_, fun _ => rfl⟩
  have cy : Continuous yu := by rw [funext hyu]; fun_prop
  obtain ⟨κ, hκd⟩ : ∃ κ : SiegelUnipotentRadical n (AdeleRingProduct E) → ℂ, ∀ u, κ u = Complex.exp (s * (Real.log (hH (yu u)) : ℂ)) := ⟨_, fun _ => rfl⟩
  have cL := UnitaryHeckeSmoothing.L_cont hs
  have cκ : Continuous κ := by
    rw [funext hκd]
    exact (continuous_const.mul (Complex.continuous_ofReal.comp (cL.comp cy))).cexp
  obtain ⟨Q, hQd⟩ : ∃ Q : LA E n → ℂ, ∀ b, Q b = ∫ u, κ u * P (yu u) b ∂ν := ⟨_, fun _ => rfl⟩
  have claim1 : ∀ a, UnitaryHeckeSmoothing.heightPowerMul s (fun x => ∫ u : SiegelUnipotentRadical n (AdeleRingProduct E), UnitaryHeckeSmoothing.heightPowerMul s w ((w0 n (AdeleRingProduct E))⁻¹ * u.1 * x) ∂ν) (mA a * x) =
      (adL a ^ ρ : ℝ) * (Complex.exp (s * (Real.log (hH x) : ℂ)) * Q (UnitaryHeckeSmoothing.τd du (stA a))) := by
    intro a
    have A0 := UnitaryHeckeSmoothing.absDet_pos₂ a
    have key : ∀ u : SiegelUnipotentRadical n (AdeleRingProduct E), UnitaryHeckeSmoothing.heightPowerMul s w (mA (stA a) * ((w0 n (AdeleRingProduct E))⁻¹ * u.1 * x)) =
        (Complex.exp (s * ((Real.log (adL (stA a)) : ℝ) : ℂ)) * ((adL (stA a) ^ ρ : ℝ) : ℂ)) *
          (κ u * P (yu u) (UnitaryHeckeSmoothing.τd du (stA a))) := fun u => by
      rw [UnitaryHeckeSmoothing.heightPowerMul, UnitaryHeckeSmoothing.log_siegelHeight_adelicLevi_mul hs, ← hyu, wP, hκd]
      push_cast
      rw [mul_add, Complex.exp_add]; ring
    rw [UnitaryHeckeSmoothing.heightPowerMul, int_conj hq a (UnitaryHeckeSmoothing.heightPowerMul s w) x]
    simp only [key]
    rw [integral_const_mul, ← hQd, UnitaryHeckeSmoothing.log_siegelHeight_adelicLevi_mul hs]
    have e1 : Complex.exp (s * ((Real.log (adL a) + Real.log (hH x) : ℝ) : ℂ)) =
        Complex.exp (s * ((Real.log (adL a) : ℝ) : ℂ)) * Complex.exp (s * (Real.log (hH x) : ℂ)) := by
      push_cast; rw [mul_add, Complex.exp_add]
    have e2 : Complex.exp (s * ((Real.log (adL a) : ℝ) : ℂ)) * Complex.exp (s * ((Real.log (adL (stA a)) : ℝ) : ℂ)) = 1 := by
      rw [ConjugateDualRepresentation.adL_stA, Real.log_inv, ← Complex.exp_add]; push_cast; simp
    have e3 : ((adL a ^ (n : ℝ) : ℝ) : ℂ) * ((adL (stA a) ^ ρ : ℝ) : ℂ) = ((adL a ^ ρ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ConjugateDualRepresentation.adL_stA, Real.inv_rpow A0.le, ← Real.rpow_neg A0.le, ← Real.rpow_add A0]
      congr 2; rw [hρ]; ring
    rw [e1]
    calc _ = (Complex.exp (s * ((Real.log (adL a) : ℝ) : ℂ)) * Complex.exp (s * ((Real.log (adL (stA a)) : ℝ) : ℂ))) *
          (((adL a ^ (n : ℝ) : ℝ) : ℂ) * ((adL (stA a) ^ ρ : ℝ) : ℂ)) *
          (Complex.exp (s * (Real.log (hH x) : ℂ)) * Q (UnitaryHeckeSmoothing.τd du (stA a))) := by ring
      _ = _ := by rw [e2, e3, one_mul]
  have cP : Continuous fun p : AdelicUnitaryNN E n × LA E n => P p.1 p.2 := by
    have c1 : Continuous fun p : AdelicUnitaryNN E n × LA E n => adL (UnitaryHeckeSmoothing.τd du p.2) :=
      UnitaryHeckeSmoothing.continuous_absDet₂.comp ((UnitaryHeckeSmoothing.τd_cont du).comp continuous_snd)
    simp only [hPd]
    refine ((Complex.continuous_ofReal.comp (c1.rpow_const fun p => .inl (UnitaryHeckeSmoothing.absDet_pos₂ _).ne')).inv₀ fun p => Ane _).mul ?_
    exact hw.1.comp ((continuous_adelicSiegelLevi₂.comp ((UnitaryHeckeSmoothing.τd_cont du).comp continuous_snd)).mul continuous_fst)
  have hG : Continuous fun p : SiegelUnipotentRadical n (AdeleRingProduct E) × AutomorphicRepresentationsGL.G1 E (Fin n) => κ p.1 * P (yu p.1) p.2.1 := by
    have c2 : Continuous fun p : SiegelUnipotentRadical n (AdeleRingProduct E) × AutomorphicRepresentationsGL.G1 E (Fin n) => ((yu p.1, p.2.1) : AdelicUnitaryNN E n × LA E n) :=
      (cy.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
    exact (cκ.comp continuous_fst).mul (cP.comp c2)
  have bP : ∀ y b, ‖P y b‖ ≤ Bw * hH y ^ ρ := fun y b => by
    have := hb (mA (UnitaryHeckeSmoothing.τd du b) * y)
    rw [UnitaryHeckeSmoothing.siegelHeight_adelicLevi_mul hs, Real.mul_rpow (UnitaryHeckeSmoothing.absDet_pos₂ _).le (hs.2.1 _).le] at this
    simp only [hPd, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Apos _).le]
    rw [inv_mul_le_iff₀ (Apos _)]
    linarith [this]
  have ib := (SiegelBruhatDecomposition.int_w0 hs hht hh1 hq (σ := s.re + ρ) (by linarith) x).const_mul Bw
  have cb : Continuous fun u : SiegelUnipotentRadical n (AdeleRingProduct E) => Bw * hH ((w0 n (AdeleRingProduct E))⁻¹ * u.1 * x) ^ (s.re + ρ) :=
    continuous_const.mul ((hs.1.comp (show Continuous fun u : SiegelUnipotentRadical n (AdeleRingProduct E) => (w0 n (AdeleRingProduct E))⁻¹ * u.1 * x from
      funext hyu ▸ cy)).rpow_const fun _ => .inl (hs.2.1 _).ne')
  have hD := (LocalHarmonicAnalysis.reductionTheoryStatement_numberField E n S.μL S.DL S.haarL S.fdL).1
  have hmem := EisensteinContinuation.C.int_mem hD S.cusp.1 (ν := ν) (G := fun u (a : AutomorphicRepresentationsGL.G1 E (Fin n)) => κ u * P (yu u) a.1) hG.measurable
    (fun u => Submodule.mem_map.2 ⟨κ u • P (yu u), π.1.smul_mem _ (hP _), rfl⟩)
    ib cb.measurable fun u a => by
      rw [norm_mul, hκd, norm_exp_mul_log_siegelHeight hs, hyu, Real.rpow_add (hs.2.1 _)]
      have := mul_le_mul_of_nonneg_left (bP ((w0 n (AdeleRingProduct E))⁻¹ * u.1 * x) a.1)
        (Real.rpow_nonneg (hs.2.1 ((w0 n (AdeleRingProduct E))⁻¹ * u.1 * x)).le s.re)
      linarith
  obtain ⟨Q', hQ', eQ⟩ := Submodule.mem_map.1 hmem
  have hQp : ∀ b, Q b = Q (AutomorphicRepresentationsGL.pj b).1 := fun b => by
    rw [hQd, hQd]
    refine integral_congr_ae (.of_forall fun y => ?_)
    have := AutomorphicRepresentationsGL.Cen.eq S.cen (hP (yu y)) b
    simp only [zero_mul, Complex.exp_zero, one_mul] at this
    dsimp only
    rw [this]
  have eQQ : Q' = Q := funext fun b => by
    have := AutomorphicRepresentationsGL.Cen.eq S.cen hQ' b
    simp only [zero_mul, Complex.exp_zero, one_mul] at this
    rw [this, hQp b, hQd]
    exact congrFun eQ (AutomorphicRepresentationsGL.pj b)
  refine ⟨Complex.exp (s * (Real.log (hH x) : ℂ)) • Q, π.1.smul_mem _ (eQQ ▸ hQ'), fun a => ?_⟩
  rw [claim1]
  cases du <;> simp [UnitaryHeckeSmoothing.τd, UnitaryHeckeSmoothing.leviInvolution_involutive₂]
end UnitaryWhittaker.SiegelIntertwiningOperator
end
end
section
open Matrix Module NumberField MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.SiegelIntertwiningOperator
open SymplecticTransfer UnitaryLift
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG tG)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

variable {π : AutomorphicRepresentationsGL.Cusp E (Fin n)} {f : AdelicUnitaryNN E n → ℂ}
set_option synthInstance.maxHeartbeats 400000 in
theorem M_sec (hs : SiegelHeightProperties E n) (S : Setup π) (hK : IsCompact (AdelicMaximalCompactH E n : Set (AdelicUnitaryNN E n)))
    (hht : Continuous (ht (E := E) (ι := EvenUnitaryIndex n))) (hh1 : ∀ g, 1 ≤ ht (E := E) (ι := EvenUnitaryIndex n) g)
    {du0 : Bool} (hf : Sec π du0 f) {du : Bool} {w : AdelicUnitaryNN E n → ℂ} (hw : Sec π du w) (hE : HasCompactTypeInTranslateSpan f w) {Bw : ℝ}
    (hb : ∀ x, ‖w x‖ ≤ Bw * hH x ^ ((n : ℝ) / 2)) {ν : Measure (SiegelUnipotentRadical n (AdeleRingProduct E))} {F : Set (SiegelUnipotentRadical n (AdeleRingProduct E))}
    (hq : IsQ (ΓH E n) (SiegelUnipotentRadical n (AdeleRingProduct E)) ν F) {s : ℂ} (hσ : (n : ℝ) / 2 < s.re) :
    UnitaryHeckeSmoothing.heightPowerMul s (fun x => ∫ u : SiegelUnipotentRadical n (AdeleRingProduct E), UnitaryHeckeSmoothing.heightPowerMul s w ((w0 n (AdeleRingProduct E))⁻¹ * u.1 * x) ∂ν) ∈ 𝒲 π f (!du) := by
  have hi := M_int hs hht hh1 hq hw.1 hb hσ
  have cM := M_cont hs hK hht hh1 hq hw.1 hb hσ
  have hEF : HasCompactTypeInTranslateSpan f (UnitaryHeckeSmoothing.heightPowerMul s (fun x => ∫ u : SiegelUnipotentRadical n (AdeleRingProduct E), UnitaryHeckeSmoothing.heightPowerMul s w ((w0 n (AdeleRingProduct E))⁻¹ * u.1 * x) ∂ν)) :=
    UnitaryHeckeSmoothing.efix_heightPowerMul hs s (intertwining_integral_fixed hf.2.1 (UnitaryHeckeSmoothing.efix_heightPowerMul hs s hE) hi)
  refine Submodule.subset_span ⟨⟨UnitaryHeckeSmoothing.continuous_heightPowerMul hs s cM, UnitaryHeckeSmoothing.levelThetaFixedPoints_fd hf.2.1 hEF, fun v hv x => ?_,
    fun x => M_levi hs S hw hb hht hh1 hq hσ x⟩, hEF⟩
  simp only [UnitaryHeckeSmoothing.heightPowerMul, UnitaryHeckeSmoothing.L_u hs x hv]
  congr 1
  exact M_U hq (UnitaryHeckeSmoothing.heightPowerMul s w) hv x
set_option synthInstance.maxHeartbeats 400000 in
theorem M_span (hs : SiegelHeightProperties E n) (S : Setup π) (hK : IsCompact (AdelicMaximalCompactH E n : Set (AdelicUnitaryNN E n)))
    (hht : Continuous (ht (E := E) (ι := EvenUnitaryIndex n))) (hh1 : ∀ g, 1 ≤ ht (E := E) (ι := EvenUnitaryIndex n) g)
    {du0 : Bool} (hf : Sec π du0 f) {du : Bool}
    (hbd : ∀ w, Sec π du w → HasCompactTypeInTranslateSpan f w → ∃ Bw, ∀ x, ‖w x‖ ≤ Bw * hH x ^ ((n : ℝ) / 2))
    {ν : Measure (SiegelUnipotentRadical n (AdeleRingProduct E))} {F : Set (SiegelUnipotentRadical n (AdeleRingProduct E))}
    (hq : IsQ (ΓH E n) (SiegelUnipotentRadical n (AdeleRingProduct E)) ν F) {s : ℂ} (hσ : (n : ℝ) / 2 < s.re) :
    ∀ w ∈ 𝒲 π f du, (∀ y, Integrable (fun u : SiegelUnipotentRadical n (AdeleRingProduct E) => UnitaryHeckeSmoothing.heightPowerMul s w ((w0 n (AdeleRingProduct E))⁻¹ * u.1 * y)) ν) ∧
      UnitaryHeckeSmoothing.heightPowerMul s (fun x => ∫ u : SiegelUnipotentRadical n (AdeleRingProduct E), UnitaryHeckeSmoothing.heightPowerMul s w ((w0 n (AdeleRingProduct E))⁻¹ * u.1 * x) ∂ν) ∈ 𝒲 π f (!du) := by
  intro w hw
  induction hw using Submodule.span_induction with
  | mem w hw' =>
    obtain ⟨Bw, hB⟩ := hbd w hw'.1 hw'.2
    exact ⟨M_int hs hht hh1 hq hw'.1.1 hB hσ, M_sec hs S hK hht hh1 hf hw'.1 hw'.2 hB hq hσ⟩
  | zero =>
    have e : UnitaryHeckeSmoothing.heightPowerMul s (0 : AdelicUnitaryNN E n → ℂ) = 0 := funext fun z => by simp [UnitaryHeckeSmoothing.heightPowerMul]
    refine ⟨fun y => by rw [e]; exact integrable_zero _ _ _, ?_⟩
    convert zero_mem (𝒲 π f (!du))
    funext z
    simp [UnitaryHeckeSmoothing.heightPowerMul]
  | add a b _ _ ha hb =>
    refine ⟨fun y => by rw [UnitaryHeckeSmoothing.heightPowerMul_add]; exact (ha.1 y).add (hb.1 y), ?_⟩
    have e : (fun x => ∫ u : SiegelUnipotentRadical n (AdeleRingProduct E), UnitaryHeckeSmoothing.heightPowerMul s (a + b) ((w0 n (AdeleRingProduct E))⁻¹ * u.1 * x) ∂ν) =
        (fun x => ∫ u : SiegelUnipotentRadical n (AdeleRingProduct E), UnitaryHeckeSmoothing.heightPowerMul s a ((w0 n (AdeleRingProduct E))⁻¹ * u.1 * x) ∂ν) +
        fun x => ∫ u : SiegelUnipotentRadical n (AdeleRingProduct E), UnitaryHeckeSmoothing.heightPowerMul s b ((w0 n (AdeleRingProduct E))⁻¹ * u.1 * x) ∂ν := funext fun x => by
      rw [UnitaryHeckeSmoothing.heightPowerMul_add]
      exact integral_add (ha.1 x) (hb.1 x)
    rw [e, UnitaryHeckeSmoothing.heightPowerMul_add]
    exact add_mem ha.2 hb.2
  | smul c a _ ha =>
    refine ⟨fun y => by rw [UnitaryHeckeSmoothing.heightPowerMul_smul]; exact (ha.1 y).smul c, ?_⟩
    have e : (fun x => ∫ u : SiegelUnipotentRadical n (AdeleRingProduct E), UnitaryHeckeSmoothing.heightPowerMul s (c • a) ((w0 n (AdeleRingProduct E))⁻¹ * u.1 * x) ∂ν) =
        c • fun x => ∫ u : SiegelUnipotentRadical n (AdeleRingProduct E), UnitaryHeckeSmoothing.heightPowerMul s a ((w0 n (AdeleRingProduct E))⁻¹ * u.1 * x) ∂ν := funext fun x => by
      rw [UnitaryHeckeSmoothing.heightPowerMul_smul]
      exact integral_smul c _
    rw [e, UnitaryHeckeSmoothing.heightPowerMul_smul]
    exact Submodule.smul_mem _ c ha.2
set_option synthInstance.maxHeartbeats 400000 in
theorem eM (S : Setup π) (f : AdelicUnitaryNN E n → ℂ) (s : ℂ) (w : AdelicUnitaryNN E n → ℂ) :
    (S.data f).flatSection s ((S.data f).IntertwiningOperator ((S.data f).flatSection s w)) =
      UnitaryHeckeSmoothing.heightPowerMul s (fun x => ∫ u : SiegelUnipotentRadical n (AdeleRingProduct E), UnitaryHeckeSmoothing.heightPowerMul s w ((w0 n (AdeleRingProduct E))⁻¹ * u.1 * x) ∂(S.ν ⟨n, S.hn, le_rfl⟩)) :=
  funext fun x => by
    show _ * ((1 : ℂ) * _) = _
    rw [one_mul]; rfl
set_option synthInstance.maxHeartbeats 400000 in
theorem bd_of (hs : SiegelHeightProperties E n) (S : Setup π)
    (hbd : ∀ w ∈ (S.data f).𝒲, ∃ B, ∀ x, ‖w x‖ ≤ B * Real.exp ((S.data f).ρ * (S.data f).H x))
    (du' : Bool) (w : AdelicUnitaryNN E n → ℂ) (h1 : Sec π du' w) (h2 : HasCompactTypeInTranslateSpan f w) : ∃ Bw, ∀ x, ‖w x‖ ≤ Bw * hH x ^ ((n : ℝ) / 2) := by
  have mem : w ∈ (S.data f).𝒲 := by
    cases du'
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨h1, h2⟩)
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨h1, h2⟩)
  obtain ⟨B, hB⟩ := hbd w mem
  refine ⟨B, fun x => (hB x).trans_eq ?_⟩
  have : Real.exp ((n : ℝ) / 2 * Real.log (hH x)) = hH x ^ ((n : ℝ) / 2) := by
    rw [Real.rpow_def_of_pos (hs.2.1 x), mul_comm]
  rw [← this]; rfl
end UnitaryWhittaker.SiegelIntertwiningOperator
end
end
