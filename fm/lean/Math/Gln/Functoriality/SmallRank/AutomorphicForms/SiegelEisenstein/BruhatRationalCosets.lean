import Gln.Functoriality.SmallRank.AutomorphicForms.SiegelEisenstein.ParabolicDoubleCosets
import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.CuspidalUnfolding
import Gln.Functoriality.SmallRank.AutomorphicForms.SiegelEisenstein.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.Basic
section
open Matrix Module NumberField MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.SiegelBruhatDecomposition
open SymplecticTransfer UnitaryLift EisensteinContinuation.L SymplecticTransfer.AbstractUnfolding
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG tG)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem ideleNorm_det_one : AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet (1 : LA E n)) = 1 := by rw [AutomorphicRepresentationsGL.adelicDet_one, AutomorphicRepresentationsGL.ideleNorm_one₂]
theorem ideleNorm_det_rational (γ : GL (Fin n) E) : AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ γ)) = 1 := by rw [AutomorphicRepresentationsGL.adelicDet_rational, AutomorphicRepresentationsGL.ideleNorm_principal_eq_one]
theorem mA_map_one : (mA (1 : LA E n) : AdelicUnitaryNN E n) = 1 := map_one _
theorem iH_mH' (a : GL (Fin n) E) : iH (UnitaryLift.mH a) = mA (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ a) := by
  rw [rationalEmbedding_siegelLevi, mA_eq_mH_jG, LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map]
section SiegelHeight
variable (hs : SiegelHeightProperties E n)
include hs
theorem siegelHeight_pos₂ (g : AdelicUnitaryNN E n) : 0 < hH g := hs.2.1 g
theorem continuous_siegelHeight₂ : Continuous (hH (E := E) (n := n)) := hs.1
theorem hH_mA_mul_mul_eq_adL_mul (a : LA E n) {u} (hu : u ∈ SiegelUnipotentRadical n (AdeleRingProduct E)) (g : AdelicUnitaryNN E n) : hH (mA a * u * g) = adL a * hH g :=
  hs.2.2.2.1 a u hu g
theorem hH_mul_left_of_mem_UH {u} (hu : u ∈ SiegelUnipotentRadical n (AdeleRingProduct E)) (g : AdelicUnitaryNN E n) : hH (u * g) = hH g := by
  have := hH_mA_mul_mul_eq_adL_mul hs 1 hu g
  rwa [mA_map_one, one_mul, adL, ideleNorm_det_one, one_mul] at this
theorem hH_mul_right_of_mem_maximalCompact (g : AdelicUnitaryNN E n) {k} (hk : k ∈ AdelicMaximalCompactH E n) : hH (g * k) = hH g := hs.2.2.2.2.1 g k hk
theorem siegelHeight_one₂ : hH (1 : AdelicUnitaryNN E n) = 1 := hs.2.2.2.2.2.1
theorem hH_mul_left_of_mem_rationalParabolic {p : EvenUnitaryGroup n E} (hp : p ∈ SiegelParabolicOverRing n E) (g : AdelicUnitaryNN E n) : hH (iH p * g) = hH g := by
  obtain ⟨a, -, hu⟩ := siegelParabolicOverRing_levi_decomposition hp
  have e : iH p = mA (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ a) * iH ((UnitaryLift.mH a)⁻¹ * p) := by rw [← iH_mH', ← map_mul]; group
  rw [e, hH_mA_mul_mul_eq_adL_mul hs _ (iH_rad hu), adL, ideleNorm_det_rational, one_mul]
theorem siegelHeight_mul_le_of_isCompact (hK : IsCompact (AdelicMaximalCompactH E n : Set (AdelicUnitaryNN E n))) {V : Set (AdelicUnitaryNN E n)} (hV : IsCompact V) :
    ∃ C, 0 < C ∧ ∀ g, ∀ v ∈ V, hH (g * v) ≤ C * hH g := by
  obtain ⟨C, hC⟩ := (hK.mul hV).exists_bound_of_continuousOn (continuous_siegelHeight₂ hs).continuousOn
  refine ⟨max C 1, by positivity, fun g v hv => ?_⟩
  obtain ⟨a, u, hu, k, hk, rfl⟩ := hs.2.2.1 g
  have e1 : hH (mA a * u * k * v) = adL a * hH (k * v) := by rw [mul_assoc, hH_mA_mul_mul_eq_adL_mul hs a hu]
  have e2 : hH (mA a * u * k) = adL a := by
    rw [hH_mA_mul_mul_eq_adL_mul hs a hu, show k = 1 * k by simp, hH_mul_right_of_mem_maximalCompact hs _ hk, siegelHeight_one₂ hs, mul_one]
  rw [e1, e2]
  have h1 : hH (k * v) ≤ max C 1 := by
    have := hC _ (Set.mul_mem_mul hk hv)
    rw [Real.norm_of_nonneg (siegelHeight_pos₂ hs _).le] at this
    exact this.trans (le_max_left _ _)
  have : 0 ≤ adL a := AutomorphicRepresentationsGL.ideleNorm_pos₂ _ |>.le
  nlinarith
end SiegelHeight
theorem qp_eq {a b : ΓH E n} : (Quotient.mk _ a : RationalSiegelCosets E n) = Quotient.mk _ b ↔ b * a⁻¹ ∈ PΓ E n :=
  Quotient.eq.trans QuotientGroup.rightRel_apply
theorem out_rel (q : RationalSiegelCosets E n) (a : ΓH E n) (h : Quotient.mk _ a = q) : a * q.out⁻¹ ∈ PΓ E n := by
  have := qp_eq.1 (h.trans (Quotient.out_eq q).symm)
  simpa using inv_mem this
theorem PΓ_rat {p : ΓH E n} (h : p ∈ PΓ E n) : ∃ p' ∈ SiegelParabolicOverRing n E, iH p' = p.1 := by
  obtain ⟨p', e⟩ := mem_ΓH.1 p.2
  exact ⟨p', rationalEmbedding_mem_siegelParabolic_iff.1 (e ▸ mem_PΓ.1 h), e⟩
def rationalCosetRepresentative (q : RationalSiegelCosets E n) : EvenUnitaryGroup n E := (mem_ΓH.1 q.out.2).choose
theorem rationalCoset_rep_eq_out (q : RationalSiegelCosets E n) : iH (rationalCosetRepresentative q) = q.out.1 := (mem_ΓH.1 q.out.2).choose_spec
def toQ (γ : EvenUnitaryGroup n E) : RationalSiegelCosets E n := Quotient.mk _ ⟨iH γ, iH_mem γ⟩
theorem existsUnique_mul_inv_rQ_mem_parabolic (γ : EvenUnitaryGroup n E) : ∃! q : RationalSiegelCosets E n, γ * (rationalCosetRepresentative q)⁻¹ ∈ SiegelParabolicOverRing n E := by
  refine ⟨toQ γ, ?_, fun q hq => ?_⟩
  · have := out_rel (toQ γ) ⟨iH γ, iH_mem γ⟩ rfl
    show γ * (rationalCosetRepresentative (toQ γ))⁻¹ ∈ SiegelParabolicOverRing n E
    rw [← rationalEmbedding_mem_siegelParabolic_iff, map_mul, map_inv, rationalCoset_rep_eq_out]
    exact mem_PΓ.1 this
  · have h : (⟨iH γ, iH_mem γ⟩ : ΓH E n) * q.out⁻¹ ∈ PΓ E n := by
      rw [mem_PΓ]; show iH γ * (q.out.1)⁻¹ ∈ _
      rw [← rationalCoset_rep_eq_out, ← map_inv, ← map_mul, rationalEmbedding_mem_siegelParabolic_iff]; exact hq
    rw [← Quotient.out_eq q, toQ, qp_eq]
    exact h
instance : Countable (RationalSiegelCosets E n) := Quotient.countable
def cosetRightMul₂ (γ : ΓH E n) : RationalSiegelCosets E n ≃ RationalSiegelCosets E n where
  toFun := Quotient.map' (· * γ) fun a b h => by
    rw [QuotientGroup.rightRel_apply] at h ⊢; simpa [mul_assoc] using h
  invFun := Quotient.map' (· * γ⁻¹) fun a b h => by
    rw [QuotientGroup.rightRel_apply] at h ⊢; simpa [mul_assoc] using h
  left_inv q := by
    induction q using Quotient.inductionOn' with
    | h a => exact congrArg (Quotient.mk'' (s₁ := QuotientGroup.rightRel (PΓ E n))) (mul_inv_cancel_right a γ)
  right_inv q := by
    induction q using Quotient.inductionOn' with
    | h a => exact congrArg (Quotient.mk'' (s₁ := QuotientGroup.rightRel (PΓ E n))) (inv_mul_cancel_right a γ)
theorem exists_qmul_out_eq_mul (γ : ΓH E n) (q : RationalSiegelCosets E n) : ∃ p ∈ PΓ E n, (cosetRightMul₂ γ q).out = p * q.out * γ := by
  have h1 : (Quotient.mk _ (q.out * γ) : RationalSiegelCosets E n) = cosetRightMul₂ γ q := by
    conv_rhs => rw [← Quotient.out_eq q]
    rfl
  have h2 := inv_mem (out_rel (cosetRightMul₂ γ q) (q.out * γ) h1)
  rw [_root_.mul_inv_rev, inv_inv] at h2
  refine ⟨(cosetRightMul₂ γ q).out * (q.out * γ)⁻¹, ?_, by group⟩
  convert h2 using 1
end UnitaryWhittaker.SiegelBruhatDecomposition
end
end
section
open Matrix Module NumberField MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.SiegelBruhatDecomposition
open SymplecticTransfer UnitaryLift EisensteinContinuation.L SymplecticTransfer.AbstractUnfolding
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG tG)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem sec_good {π : AutomorphicRepresentationsGL.Cusp E (Fin n)} (h0 : AutomorphicRepresentationsGL.Cen π.1 0) {du w} (h : Sec π du w) : IsCuspidalSiegelSection w := by
  refine ⟨h.1, h.2.2.1, fun x => ?_⟩
  obtain ⟨φ, hφ, e⟩ := h.2.2.2 x
  cases du
  · exact ⟨φ, isCuspidalLeviFunction_of_isCusp π.2 h0 hφ, fun a => by simpa [adL] using e a⟩
  · exact ⟨fun a => φ (stA a), isCuspidalLeviFunction_comp_leviInvolution π h0 hφ, fun a => by simpa [adL] using e a⟩
theorem W_good {π : AutomorphicRepresentationsGL.Cusp E (Fin n)} (h0 : AutomorphicRepresentationsGL.Cen π.1 0) {f w} (h : w ∈ 𝒲 π f false ⊔ 𝒲 π f true) :
    IsCuspidalSiegelSection w := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 h
  exact (isCuspidalSiegelSection_of_mem_span (fun w hw => sec_good h0 hw.1) hy).add (isCuspidalSiegelSection_of_mem_span (fun w hw => sec_good h0 hw.1) hz)
theorem levelThetaFixedPoints_span {f : AdelicUnitaryNN E n → ℂ} {S : Set (AdelicUnitaryNN E n → ℂ)} (h : ∀ w ∈ S, HasCompactTypeInTranslateSpan f w) {w}
    (hw : w ∈ Submodule.span ℂ S) : HasCompactTypeInTranslateSpan f w := by
  induction hw using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => exact fun x => by rw [show onK (0 : AdelicUnitaryNN E n → ℂ) x = 0 from rfl]; exact (𝒯 f).zero_mem
  | add x y _ _ hx hy =>
    intro z; rw [show onK (x + y) z = onK x z + onK y z from rfl]; exact (𝒯 f).add_mem (hx z) (hy z)
  | smul a x _ hx =>
    intro z; rw [show onK (a • x) z = a • onK x z from rfl]; exact (𝒯 f).smul_mem a (hx z)
theorem W_levelThetaFixedPoints {π : AutomorphicRepresentationsGL.Cusp E (Fin n)} {f w} (h : w ∈ 𝒲 π f false ⊔ 𝒲 π f true) : HasCompactTypeInTranslateSpan f w := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 h
  have e1 := levelThetaFixedPoints_span (fun w hw => hw.2) hy
  have e2 := levelThetaFixedPoints_span (fun w hw => hw.2) hz
  exact fun x => by rw [show onK (y + z) x = onK y x + onK z x from rfl]; exact (𝒯 f).add_mem (e1 x) (e2 x)
theorem isCuspidalSiegelSection_rational_parabolic_mul (hs : SiegelHeightProperties E n) {w : AdelicUnitaryNN E n → ℂ} (h : IsCuspidalSiegelSection w) {p : EvenUnitaryGroup n E} (hp : p ∈ SiegelParabolicOverRing n E) (x : AdelicUnitaryNN E n) :
    w (iH p * x) = w x := by
  obtain ⟨a, -, hu⟩ := siegelParabolicOverRing_levi_decomposition hp
  have e : iH p = mA (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ a) * iH ((UnitaryLift.mH a)⁻¹ * p) := by rw [← iH_mH', ← map_mul]; group
  obtain ⟨c, c1, c2⟩ := h.2.2 (iH ((UnitaryLift.mH a)⁻¹ * p) * x)
  have k1 := c2 (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ a)
  have k2 := c2 1
  rw [mA_map_one, one_mul, ideleNorm_det_one, Real.one_rpow, Complex.ofReal_one, one_mul] at k2
  rw [e, mul_assoc, k1, ideleNorm_det_rational, Real.one_rpow, Complex.ofReal_one, one_mul, ← mul_one (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ a),
    c1.2.1, ← k2, h.2.1 _ (iH_rad hu)]
theorem T_fd {f : AdelicUnitaryNN E n → ℂ} (hf : AutomorphicRepresentationsGL.IsRightTranslationFinite (AdelicMaximalCompactH E n : Set (AdelicUnitaryNN E n)) f) : FiniteDimensional ℂ (𝒯 f) := by
  set W := Submodule.span ℂ ((fun k => rt k f) '' (AdelicMaximalCompactH E n : Set (AdelicUnitaryNN E n)))
  have : FiniteDimensional ℂ W := hf
  have hW : ∀ k ∈ AdelicMaximalCompactH E n, ∀ v ∈ W, rt k v ∈ W := fun k hk v hv => by
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k', hk', rfl⟩ := hx
      exact Submodule.subset_span ⟨k * k', mul_mem hk hk', funext fun g => by simp [rt, mul_assoc]⟩
    | zero => exact W.zero_mem
    | add x y _ _ hx hy => rw [show rt k (x + y) = rt k x + rt k y from rfl]; exact W.add_mem hx hy
    | smul a x _ hx => rw [show rt k (a • x) = a • rt k x from rfl]; exact W.smul_mem a hx
  let T : AdelicMaximalCompactH E n → (W →ₗ[ℂ] W) := fun k => (LinearMap.funLeft ℂ ℂ (· * k.1)).restrict fun v hv => hW k.1 k.2 v hv
  let L : Module.Dual ℂ (W →ₗ[ℂ] W) →ₗ[ℂ] (AdelicMaximalCompactH E n → ℂ) :=
    { toFun := fun l k => l (T k)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have : FiniteDimensional ℂ (LinearMap.range L) := LinearMap.finiteDimensional_range L
  have hle : 𝒯 f ≤ LinearMap.range L := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨x, k⟩, rfl⟩
    have hv : rt k.1 f ∈ W := Submodule.subset_span ⟨k.1, k.2, rfl⟩
    let l : Module.Dual ℂ (W →ₗ[ℂ] W) :=
      { toFun := fun φ => (φ ⟨_, hv⟩ : AdelicUnitaryNN E n → ℂ) x
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact ⟨l, funext fun k' => rfl⟩
  exact Submodule.finiteDimensional_of_le hle
theorem T_closed {f : AdelicUnitaryNN E n → ℂ} (hf : AutomorphicRepresentationsGL.IsRightTranslationFinite (AdelicMaximalCompactH E n : Set (AdelicUnitaryNN E n)) f) :
    IsClosed ((𝒯 f : Submodule ℂ (AdelicMaximalCompactH E n → ℂ)) : Set (AdelicMaximalCompactH E n → ℂ)) := by
  have := T_fd hf
  exact Submodule.closed_of_finiteDimensional _
end UnitaryWhittaker.SiegelBruhatDecomposition
end
end
section
open Matrix Module NumberField MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.SiegelBruhatDecomposition
open SymplecticTransfer UnitaryLift EisensteinContinuation.L SymplecticTransfer.AbstractUnfolding
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG tG)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
def logHeightMul (b : ℝ → ℂ) (w : AdelicUnitaryNN E n → ℂ) (x : AdelicUnitaryNN E n) : ℂ := b (Real.log (hH x)) * w x
theorem logHeightMul_rational_parabolic_mul (hs : SiegelHeightProperties E n) {w : AdelicUnitaryNN E n → ℂ} (h : IsCuspidalSiegelSection w) (b : ℝ → ℂ) {p : EvenUnitaryGroup n E} (hp : p ∈ SiegelParabolicOverRing n E) (x) :
    logHeightMul b w (iH p * x) = logHeightMul b w x := by
  rw [logHeightMul, logHeightMul, hH_mul_left_of_mem_rationalParabolic hs hp, isCuspidalSiegelSection_rational_parabolic_mul hs h hp]
theorem logHeightMul_radical_mul (hs : SiegelHeightProperties E n) {w : AdelicUnitaryNN E n → ℂ} (h : IsCuspidalSiegelSection w) (b : ℝ → ℂ) {u} (hu : u ∈ SiegelUnipotentRadical n (AdeleRingProduct E)) (x) :
    logHeightMul b w (u * x) = logHeightMul b w x := by
  rw [logHeightMul, logHeightMul, hH_mul_left_of_mem_UH hs hu, h.2.1 u hu]
theorem continuous_logHeightMul (hs : SiegelHeightProperties E n) {w : AdelicUnitaryNN E n → ℂ} (h : IsCuspidalSiegelSection w) {b : ℝ → ℂ} (hb : Continuous b) :
    Continuous (logHeightMul b w) :=
  (hb.comp ((continuous_siegelHeight₂ hs).log fun x => (siegelHeight_pos₂ hs x).ne')).mul h.1
theorem logHeightMul_levelThetaFixedPoints (hs : SiegelHeightProperties E n) {f w : AdelicUnitaryNN E n → ℂ} (h : HasCompactTypeInTranslateSpan f w) (b : ℝ → ℂ) : HasCompactTypeInTranslateSpan f (logHeightMul b w) := fun x => by
  have e : onK (logHeightMul b w) x = b (Real.log (hH x)) • onK w x := funext fun k => by
    simp only [onK, logHeightMul, Pi.smul_apply, smul_eq_mul, hH_mul_right_of_mem_maximalCompact hs x k.2]
  rw [e]; exact (𝒯 f).smul_mem _ (h x)
theorem norm_logHeightMul_le (hs : SiegelHeightProperties E n) {w : AdelicUnitaryNN E n → ℂ} {B : ℝ} (hw : ∀ x, ‖w x‖ ≤ B * Real.exp ((n : ℝ) / 2 * Real.log (hH x)))
    {b : ℝ → ℂ} {C x₁ : ℝ} (hb : ∀ t, ‖b t‖ ≤ C * Real.exp (x₁ * t)) :
    ∀ x, ‖logHeightMul b w x‖ ≤ C * B * hH x ^ (x₁ + (n : ℝ) / 2) := fun x => by
  have B0 : 0 ≤ B := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hw 1)) (Real.exp_pos _)
  rw [logHeightMul, norm_mul, Real.rpow_def_of_pos (siegelHeight_pos₂ hs x)]
  refine (mul_le_mul (hb _) (hw x) (norm_nonneg _) ((norm_nonneg _).trans (hb _))).trans (le_of_eq ?_)
  rw [mul_mul_mul_comm, ← Real.exp_add]; ring_nf
section god
variable (hs : SiegelHeightProperties E n)
include hs
theorem godement_summable_siegelHeight_rpow {σ : ℝ} (hσ : (n : ℝ) < σ) : ∃ B r : ℝ, ∀ g : AdelicUnitaryNN E n,
    Summable (fun q : RationalSiegelCosets E n => hH (q.out.1 * g) ^ σ) ∧ ∑' q : RationalSiegelCosets E n, hH (q.out.1 * g) ^ σ ≤ B * ht g.1 ^ r := by
  obtain ⟨B, r, h⟩ := hs.2.2.2.2.2.2.1 σ hσ
  have nn : ∀ q g, 0 ≤ hH ((q : RationalSiegelCosets E n).out.1 * g) ^ σ := fun q g => Real.rpow_nonneg (siegelHeight_pos₂ hs _).le _
  refine ⟨B, r, fun g => ?_⟩
  have sm : Summable fun q : RationalSiegelCosets E n => hH (q.out.1 * g) ^ σ := summable_of_sum_le (nn · g) (h g)
  exact ⟨sm, sm.tsum_le_of_sum_le (h g)⟩
theorem eis_cont (hK : IsCompact (AdelicMaximalCompactH E n : Set (AdelicUnitaryNN E n))) {Φ : AdelicUnitaryNN E n → ℂ} (hc : Continuous Φ) {A σ : ℝ}
    (hσ : (n : ℝ) < σ) (hA : ∀ x, ‖Φ x‖ ≤ A * hH x ^ σ) :
    Continuous fun x => ∑' q : RationalSiegelCosets E n, Φ (q.out.1 * x) := by
  obtain ⟨B, r, hB⟩ := godement_summable_siegelHeight_rpow hs hσ
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  obtain ⟨V, hV, hV1⟩ := exists_compact_mem_nhds (1 : AdelicUnitaryNN E n)
  obtain ⟨C, C0, hC⟩ := siegelHeight_mul_le_of_isCompact hs hK hV
  set s := (fun y => x₀⁻¹ * y) ⁻¹' V
  have hs' : s ∈ 𝓝 x₀ := (continuous_mul_left x₀⁻¹).continuousAt.preimage_mem_nhds (by rw [inv_mul_cancel]; exact hV1)
  have σ0 : 0 ≤ σ := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  refine (continuousOn_tsum (f := fun (q : RationalSiegelCosets E n) (y : AdelicUnitaryNN E n) => Φ (q.out.1 * y))
    (fun q => (hc.comp (continuous_mul_left _)).continuousOn)
    ((hB x₀).1.mul_left (A * C ^ σ)) fun q y hy => ?_).continuousAt hs'
  have e : q.out.1 * y = q.out.1 * x₀ * (x₀⁻¹ * y) := by group
  refine (hA _).trans ?_
  show A * hH (q.out.1 * y) ^ σ ≤ _
  rw [e]
  have h1 := hC (q.out.1 * x₀) _ hy
  have A0 : 0 ≤ A := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hA 1)) (Real.rpow_pos_of_pos (siegelHeight_pos₂ hs _) _)
  calc A * hH (q.out.1 * x₀ * (x₀⁻¹ * y)) ^ σ ≤ A * (C * hH (q.out.1 * x₀)) ^ σ :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (siegelHeight_pos₂ hs _).le h1 σ0) A0
    _ = A * C ^ σ * hH (q.out.1 * x₀) ^ σ := by rw [Real.mul_rpow C0.le (siegelHeight_pos₂ hs _).le]; ring
theorem eis_summable {Φ : AdelicUnitaryNN E n → ℂ} {A σ : ℝ} (hσ : (n : ℝ) < σ) (hA : ∀ x, ‖Φ x‖ ≤ A * hH x ^ σ) (x) :
    Summable fun q : RationalSiegelCosets E n => Φ (q.out.1 * x) := by
  obtain ⟨B, r, hB⟩ := godement_summable_siegelHeight_rpow hs hσ
  exact Summable.of_norm_bounded ((hB x).1.mul_left A) fun q => hA _
theorem eis_Γ {Φ : AdelicUnitaryNN E n → ℂ} (hP : ∀ p ∈ SiegelParabolicOverRing n E, ∀ x, Φ (iH p * x) = Φ x) (γ) (hγ : γ ∈ ΓH E n) (x : AdelicUnitaryNN E n) :
    ∑' q : RationalSiegelCosets E n, Φ (q.out.1 * (γ * x)) = ∑' q : RationalSiegelCosets E n, Φ (q.out.1 * x) := by
  refine Eq.trans (tsum_congr fun q => ?_) ((cosetRightMul₂ ⟨γ, hγ⟩).tsum_eq (fun q => Φ (q.out.1 * x)))
  obtain ⟨p, hp, e⟩ := exists_qmul_out_eq_mul ⟨γ, hγ⟩ q
  obtain ⟨p', hp', e'⟩ := PΓ_rat hp
  show _ = Φ ((cosetRightMul₂ ⟨γ, hγ⟩ q).out.1 * x)
  rw [e, Subgroup.coe_mul, Subgroup.coe_mul, ← e', mul_assoc, mul_assoc, hP p' hp']
theorem eis_mem_C (hK : IsCompact (AdelicMaximalCompactH E n : Set (AdelicUnitaryNN E n))) {f : AdelicUnitaryNN E n → ℂ}
    (hf : AutomorphicRepresentationsGL.IsRightTranslationFinite (AdelicMaximalCompactH E n : Set (AdelicUnitaryNN E n)) f) {Φ : AdelicUnitaryNN E n → ℂ} (hc : Continuous Φ) (he : HasCompactTypeInTranslateSpan f Φ)
    (hP : ∀ p ∈ SiegelParabolicOverRing n E, ∀ x, Φ (iH p * x) = Φ x) {A σ : ℝ} (hσ : (n : ℝ) < σ) (hA : ∀ x, ‖Φ x‖ ≤ A * hH x ^ σ) :
    (fun x => ∑' q : RationalSiegelCosets E n, Φ (q.out.1 * x)) ∈ 𝒞 f := by
  refine ⟨⟨eis_cont hs hK hc hσ hA, fun x => ?_⟩, fun γ hγ x => eis_Γ hs hP γ hγ x⟩
  have hs' : HasSum (fun q : RationalSiegelCosets E n => onK Φ (q.out.1 * x)) (onK (fun x => ∑' q : RationalSiegelCosets E n, Φ (q.out.1 * x)) x) :=
    Pi.hasSum.2 fun k => by
      simp only [onK, mul_assoc]
      exact (eis_summable hs hσ hA _).hasSum
  exact (T_closed hf).mem_of_tendsto hs' (Eventually.of_forall fun s => Submodule.sum_mem _ fun q _ => he _)
end god
end UnitaryWhittaker.SiegelBruhatDecomposition
end
end
section
open Matrix Module NumberField MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.SiegelBruhatDecomposition
open SymplecticTransfer UnitaryLift EisensteinContinuation.L SymplecticTransfer.AbstractUnfolding
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG tG)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem disc_ΓH (h : ∀ K : Set (AdelicUnitaryNN E n), IsCompact K → (K ∩ (ΓH E n : Set (AdelicUnitaryNN E n))).Finite) :
    DiscreteTopology (ΓH E n) := SymplecticTransfer.disc_of_inter h
theorem toQ_rel (γ : EvenUnitaryGroup n E) : γ * (rationalCosetRepresentative (toQ γ))⁻¹ ∈ SiegelParabolicOverRing n E := by
  have := out_rel (toQ γ) ⟨iH γ, iH_mem γ⟩ rfl
  rw [← rationalEmbedding_mem_siegelParabolic_iff, map_mul, map_inv, rationalCoset_rep_eq_out]; exact mem_PΓ.1 this
theorem hH_toQ_out_mul (hs : SiegelHeightProperties E n) (γ : EvenUnitaryGroup n E) (y : AdelicUnitaryNN E n) : hH ((toQ γ).out.1 * y) = hH (iH γ * y) := by
  rw [← rationalCoset_rep_eq_out, show rationalCosetRepresentative (toQ γ) = (γ * (rationalCosetRepresentative (toQ γ))⁻¹)⁻¹ * γ by group, map_mul, mul_assoc,
    hH_mul_left_of_mem_rationalParabolic hs (inv_mem (toQ_rel γ))]
theorem toQ_inj_w0 {δ δ' : EvenUnitaryGroup n E} (hδ : δ ∈ unitaryUnipotentRadical (EvenFormMatrix n E) (maximalParabolicWeight n n)) (hδ' : δ' ∈ unitaryUnipotentRadical (EvenFormMatrix n E) (maximalParabolicWeight n n))
    (h : toQ ((w0 n E)⁻¹ * δ) = toQ ((w0 n E)⁻¹ * δ')) : δ = δ' := by
  have h1 := mem_PΓ.1 (qp_eq.1 h)
  change iH ((w0 n E)⁻¹ * δ') * (iH ((w0 n E)⁻¹ * δ))⁻¹ ∈ _ at h1
  rw [← map_inv, ← map_mul, rationalEmbedding_mem_siegelParabolic_iff] at h1
  obtain ⟨β, hβ⟩ := mem_U.1 (mul_mem hδ' (inv_mem hδ))
  have := w0_triv (β := β) (by rw [hβ]; convert h1 using 1; group)
  rw [this] at hβ
  exact (mul_inv_eq_one.1 hβ.symm).symm
set_option synthInstance.maxHeartbeats 400000 in
theorem w0_eq (δ' : EvenUnitaryGroup n E) (u e y : AdelicUnitaryNN E n) (h : iH δ' = u) :
    (w0 n (AdeleRingProduct E))⁻¹ * (u * e) * y = iH ((w0 n E)⁻¹ * δ') * (e * y) := by
  subst h; rw [map_mul, map_inv, iH_w0]; simp only [mul_assoc]
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem int_w0 (hs : SiegelHeightProperties E n) (hht : Continuous (ht (E := E) (ι := EvenUnitaryIndex n))) (hh1 : ∀ g, 1 ≤ ht (E := E) (ι := EvenUnitaryIndex n) g)
    {ν : Measure (SiegelUnipotentRadical n (AdeleRingProduct E))} {F : Set (SiegelUnipotentRadical n (AdeleRingProduct E))} (hq : IsQ (ΓH E n) (SiegelUnipotentRadical n (AdeleRingProduct E)) ν F) {σ : ℝ}
    (hσ : (n : ℝ) < σ) (y : AdelicUnitaryNN E n) :
    Integrable (fun u : SiegelUnipotentRadical n (AdeleRingProduct E) => hH ((w0 n (AdeleRingProduct E))⁻¹ * u.1 * y) ^ σ) ν := by
  classical
  obtain ⟨B, r, hB⟩ := godement_summable_siegelHeight_rpow hs hσ
  have := hq.1
  have hc : Continuous fun u : SiegelUnipotentRadical n (AdeleRingProduct E) => hH ((w0 n (AdeleRingProduct E))⁻¹ * u.1 * y) ^ σ :=
    ((continuous_siegelHeight₂ hs).comp (by fun_prop)).rpow_const fun _ => .inl (siegelHeight_pos₂ hs _).ne'
  refine ⟨hc.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ => Real.rpow_nonneg (siegelHeight_pos₂ hs _).le _),
    hq.2.1.lintegral_eq_tsum'', ← lintegral_tsum fun δ => by
      exact (hc.comp (continuous_const_mul δ.1)).measurable.ennreal_ofReal.aemeasurable]
  have hb : Continuous fun u : SiegelUnipotentRadical n (AdeleRingProduct E) => B * ht (u.1 * y).1 ^ r :=
    continuous_const.mul ((hht.comp (continuous_subtype_val.comp
      (continuous_subtype_val.mul continuous_const))).rpow_const
      fun u => .inl (ne_of_gt (lt_of_lt_of_le one_pos (hh1 _))))
  refine lt_of_le_of_lt (lintegral_mono fun e => le_trans ?_ (ENNReal.ofReal_le_ofReal ((hB (e.1 * y)).2)))
    (hq.integrableOn hb).lintegral_lt_top
  have ex : ∀ δ : (ΓH E n).subgroupOf (SiegelUnipotentRadical n (AdeleRingProduct E)), ∃ δ' : EvenUnitaryGroup n E, iH δ' = δ.1.1 := fun δ => mem_ΓH.1 δ.2
  choose rt hrt using ex
  have ru : ∀ δ, rt δ ∈ unitaryUnipotentRadical (EvenFormMatrix n E) (maximalParabolicWeight n n) := fun δ => iH_rad_iff.1 (by rw [hrt]; exact δ.1.2)
  have inj : Function.Injective fun δ => toQ ((w0 n E)⁻¹ * rt δ) := fun δ δ' h =>
    Subtype.ext (Subtype.ext (by rw [← hrt, ← hrt, toQ_inj_w0 (ru δ) (ru δ') h]))
  rw [ENNReal.ofReal_tsum_of_nonneg (fun q => Real.rpow_nonneg (siegelHeight_pos₂ hs _).le _) (hB _).1]
  refine le_trans (le_of_eq (tsum_congr fun δ => ?_)) (ENNReal.tsum_comp_le_tsum_of_injective inj
    fun q => ENNReal.ofReal (hH (q.out.1 * (e.1 * y)) ^ σ))
  rw [Subgroup.smul_def, smul_eq_mul, Subgroup.coe_mul, hH_toQ_out_mul hs ((w0 n E)⁻¹ * rt δ) (e.1 * y)]
  rw [w0_eq (rt δ) _ e.1 y (hrt δ)]
end UnitaryWhittaker.SiegelBruhatDecomposition
end
end
section
open Matrix Module NumberField MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.SiegelBruhatDecomposition
open SymplecticTransfer UnitaryLift EisensteinContinuation.L SymplecticTransfer.AbstractUnfolding
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG tG)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
set_option synthInstance.maxHeartbeats 400000 in
theorem constantTerm_eisenstein (hs : SiegelHeightProperties E n) (hht : Continuous (ht (E := E) (ι := EvenUnitaryIndex n))) (hh1 : ∀ g, 1 ≤ ht (E := E) (ι := EvenUnitaryIndex n) g)
    [DiscreteTopology (ΓH E n)] {w : AdelicUnitaryNN E n → ℂ} (hw : IsCuspidalSiegelSection w) {b : ℝ → ℂ} (hb : Continuous b) {A σ : ℝ}
    (hσ : (n : ℝ) < σ) (hA : ∀ x, ‖logHeightMul b w x‖ ≤ A * hH x ^ σ) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ n)
    {ν : Measure (AdelicUnipotentRadical₃ E n j)} {F : Set (AdelicUnipotentRadical₃ E n j)} (hq : IsQ (ΓH E n) (AdelicUnipotentRadical₃ E n j) ν F) (x : AdelicUnitaryNN E n) :
    (j < n → ∫ u in F, ∑' q : RationalSiegelCosets E n, logHeightMul b w (q.out.1 * (u.1 * x)) ∂ν = 0) ∧
    (j = n → ∫ u in F, ∑' q : RationalSiegelCosets E n, logHeightMul b w (q.out.1 * (u.1 * x)) ∂ν =
      logHeightMul b w x + ∫ u, logHeightMul b w ((w0 n (AdeleRingProduct E))⁻¹ * u.1 * x) ∂ν) := by
  have := hq.1
  obtain ⟨B, r, hB⟩ := godement_summable_siegelHeight_rpow hs hσ
  have A0 : 0 ≤ A := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hA 1)) (Real.rpow_pos_of_pos (siegelHeight_pos₂ hs _) _)
  have cΦ := continuous_logHeightMul hs hw hb
  have e0 : ∀ (q : RationalSiegelCosets E n) (u : AdelicUnipotentRadical₃ E n j), logHeightMul b w (iH (rationalCosetRepresentative q) * u.1 * x) = logHeightMul b w (q.out.1 * (u.1 * x)) := fun q u => by
    rw [rationalCoset_rep_eq_out, mul_assoc]
  have key := ctL h1 h2 (r := rationalCosetRepresentative) existsUnique_mul_inv_rQ_mem_parabolic hq (fun γ u => logHeightMul b w (iH γ * u.1 * x))
    (fun γ => cΦ.comp ((continuous_const.mul continuous_subtype_val).mul continuous_const))
    (fun p hp γ => funext fun u => by
      show logHeightMul b w (iH (p * γ) * u.1 * x) = logHeightMul b w (iH γ * u.1 * x)
      rw [map_mul, mul_assoc, mul_assoc, logHeightMul_rational_parabolic_mul hs hw b hp, mul_assoc])
    (fun γ η u u' hu hη => by
      show logHeightMul b w (iH (γ * η) * u.1 * x) = logHeightMul b w (iH γ * u'.1 * x)
      rw [map_mul, hu, mul_assoc (iH γ)]) ?_ ?_
  · simp only [e0] at key
    refine ⟨key.1, fun hj => ?_⟩
    subst hj
    rw [key.2 rfl]
    simp only [map_one, one_mul, OneMemClass.coe_one, map_inv, iH_w0]
  · have hbd : Continuous fun u : AdelicUnipotentRadical₃ E n j => A * (B * ht (u.1 * x).1 ^ r) :=
      continuous_const.mul (continuous_const.mul ((hht.comp (continuous_subtype_val.comp
        (continuous_subtype_val.mul continuous_const))).rpow_const
        fun u => .inl (ne_of_gt (lt_of_lt_of_le one_pos (hh1 _)))))
    refine ne_of_lt (lt_of_le_of_lt (lintegral_mono fun u => ?_) (hq.integrableOn hbd).lintegral_lt_top)
    simp only [e0]
    refine le_trans (ENNReal.tsum_le_tsum fun q => (ofReal_norm_eq_enorm _).symm.le.trans
      (ENNReal.ofReal_le_ofReal (hA _))) ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun q => mul_nonneg A0 (Real.rpow_nonneg (siegelHeight_pos₂ hs _).le _))
      ((hB _).1.mul_left A), tsum_mul_left]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hB _).2 A0)
  · intro γ u
    set y := iH γ * u.1 * x
    obtain ⟨c, c1, c2⟩ := hw.2.2 y
    refine ⟨fun a => (b (Real.log (hH y)) • c) a.1, (c1.smul _).2.2, fun v a u' hu' e => ?_⟩
    have a1 : AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet a.1) = 1 := AutomorphicRepresentationsGL.mem_normOneSubgroup.1 a.2
    show logHeightMul b w (iH γ * (v.1 * u.1) * x) = _
    have ey : iH γ * (v.1 * u.1) * x = mA a.1 * u' * y := by
      rw [← e]; simp only [y]; group
    have ew : w (mA a.1 * u' * y) = w (mA a.1 * y) := by
      rw [show mA a.1 * u' * y = (mA a.1 * u' * (mA a.1)⁻¹) * (mA a.1 * y) by group,
        hw.2.1 _ (by rw [mA_eq_mH_jG]; exact mH_conj_mem_UH _ hu')]
    rw [ey, logHeightMul, hH_mA_mul_mul_eq_adL_mul hs _ hu', ew, c2, adL, a1, one_mul, Real.one_rpow, Complex.ofReal_one, one_mul]
    rfl
end UnitaryWhittaker.SiegelBruhatDecomposition
end
end
section
open Matrix Module NumberField MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.SiegelBruhatDecomposition
open SymplecticTransfer UnitaryLift EisensteinContinuation.L SymplecticTransfer.AbstractUnfolding
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG tG)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem iH_conj_U (a : GL (Fin n) E) {u : EvenUnitaryGroup n E} (hu : u ∈ unitaryUnipotentRadical (EvenFormMatrix n E) (maximalParabolicWeight n n)) :
    UnitaryLift.mH a * u * (UnitaryLift.mH a)⁻¹ ∈ unitaryUnipotentRadical (EvenFormMatrix n E) (maximalParabolicWeight n n) := by
  rw [← iH_rad_iff, map_mul, map_mul, map_inv, rationalEmbedding_siegelLevi]; exact mH_conj_mem_UH _ (iH_rad hu)
theorem eq_one_of_mH_mem_radU {A : Type} [CommRing A] [StarRing A] {a : GL (Fin n) A} (h : UnitaryLift.mH a ∈ unitaryUnipotentRadical (EvenFormMatrix n A) (maximalParabolicWeight n n)) :
    a = 1 := by
  obtain ⟨b, hb⟩ := mem_U.1 h
  have := congrArg (fun g => (mat g).toBlocks₁₁) hb
  simp only [mat_siegelLevi, mat_siegelUnipotent₂, toBlocks_fromBlocks₁₁] at this
  exact Units.ext this.symm
theorem repsOf_levi_mul_coset_out : RepsOf (ΓH E n) (SiegelUnipotentRadical n (AdeleRingProduct E))
    (fun p : RationalSiegelCosets E n × GL (Fin n) E => (iH.comp UnitaryLift.mH) p.2 * p.1.out.1) := by
  refine ⟨fun p => mul_mem (iH_mem _) p.1.out.2, fun γ hγ => ?_⟩
  obtain ⟨γ', rfl⟩ := mem_ΓH.1 hγ
  have hP := toQ_rel γ'
  obtain ⟨a, -, hu⟩ := siegelParabolicOverRing_levi_decomposition hP
  have key : ∀ (q : RationalSiegelCosets E n) (a : GL (Fin n) E), iH γ' * ((iH.comp UnitaryLift.mH) a * q.out.1)⁻¹ ∈ SiegelUnipotentRadical n (AdeleRingProduct E) ↔
      γ' * (UnitaryLift.mH a * rationalCosetRepresentative q)⁻¹ ∈ unitaryUnipotentRadical (EvenFormMatrix n E) (maximalParabolicWeight n n) := fun q a => by
    rw [← iH_rad_iff, map_mul, map_inv, map_mul, rationalCoset_rep_eq_out]; rfl
  refine ⟨(toQ γ', a), (key _ _).2 ?_, fun ⟨q, a'⟩ h => ?_⟩
  · have e : γ' * (UnitaryLift.mH a * rationalCosetRepresentative (toQ γ'))⁻¹ = UnitaryLift.mH a * ((UnitaryLift.mH a)⁻¹ * (γ' * (rationalCosetRepresentative (toQ γ'))⁻¹)) * (UnitaryLift.mH a)⁻¹ := by
      group
    rw [e]; exact iH_conj_U a hu
  · replace h := (key _ _).1 h
    have hq : q = toQ γ' := (existsUnique_mul_inv_rQ_mem_parabolic γ').unique (by
      have : γ' * (rationalCosetRepresentative q)⁻¹ = (γ' * (UnitaryLift.mH a' * rationalCosetRepresentative q)⁻¹) * UnitaryLift.mH a' := by group
      rw [this]; exact mul_mem (mem_siegelParabolic_of_mem_radical h) (siegelLevi_mem_siegelParabolicOverRing a')) (toQ_rel γ')
    subst hq
    have h2 : UnitaryLift.mH (a' * a⁻¹) ∈ unitaryUnipotentRadical (EvenFormMatrix n E) (maximalParabolicWeight n n) := by
      have k := mul_mem (inv_mem h) (show γ' * (UnitaryLift.mH a * rationalCosetRepresentative (toQ γ'))⁻¹ ∈ unitaryUnipotentRadical (EvenFormMatrix n E) (maximalParabolicWeight n n) by
        have e : γ' * (UnitaryLift.mH a * rationalCosetRepresentative (toQ γ'))⁻¹ = UnitaryLift.mH a * ((UnitaryLift.mH a)⁻¹ * (γ' * (rationalCosetRepresentative (toQ γ'))⁻¹)) * (UnitaryLift.mH a)⁻¹ := by
          group
        rw [e]; exact iH_conj_U a hu)
      convert k using 1
      rw [map_mul, map_inv]; group
    have := eq_one_of_mH_mem_radU h2
    rw [mul_inv_eq_one] at this
    rw [this]
theorem tsum_siegelHeight_rpow_rational_mul (hs : SiegelHeightProperties E n) (σ : ℝ) (γ) (hγ : γ ∈ ΓH E n) (x : AdelicUnitaryNN E n) :
    ∑' q : RationalSiegelCosets E n, hH (q.out.1 * (γ * x)) ^ σ = ∑' q : RationalSiegelCosets E n, hH (q.out.1 * x) ^ σ := by
  refine Eq.trans (tsum_congr fun q => ?_) ((cosetRightMul₂ ⟨γ, hγ⟩).tsum_eq (fun q => hH (q.out.1 * x) ^ σ))
  obtain ⟨p, hp, e⟩ := exists_qmul_out_eq_mul ⟨γ, hγ⟩ q
  obtain ⟨p', hp', e'⟩ := PΓ_rat hp
  show _ = hH ((cosetRightMul₂ ⟨γ, hγ⟩ q).out.1 * x) ^ σ
  rw [e, Subgroup.coe_mul, Subgroup.coe_mul, ← e', mul_assoc, mul_assoc, hH_mul_left_of_mem_rationalParabolic hs hp']
theorem nrmH_ge (hh1 : ∀ g, 1 ≤ ht (E := E) (ι := EvenUnitaryIndex n) g) (g : AdelicUnitaryNN E n) : 1 ≤ unitaryQuotientHeight g :=
  le_ciInf fun γ => hh1 _
set_option synthInstance.maxHeartbeats 400000 in
theorem eisenstein_unfolding (hs : SiegelHeightProperties E n) (hh1 : ∀ g, 1 ≤ ht (E := E) (ι := EvenUnitaryIndex n) g) {μ : Measure (AdelicUnitaryNN E n)} [μ.IsHaarMeasure]
    {D : Set (AdelicUnitaryNN E n)} (hD : IsSubgroupFundamentalDomain (ΓH E n) D μ) (hDf : μ D < ⊤) {ν : Measure (SiegelUnipotentRadical n (AdeleRingProduct E))}
    {F : Set (SiegelUnipotentRadical n (AdeleRingProduct E))} (hq : IsQ (ΓH E n) (SiegelUnipotentRadical n (AdeleRingProduct E)) ν F) {w : AdelicUnitaryNN E n → ℂ} (hw : IsCuspidalSiegelSection w)
    {b : ℝ → ℂ} (hb : Continuous b) {A σ : ℝ} (hσ : (n : ℝ) < σ) (hA : ∀ x, ‖logHeightMul b w x‖ ≤ A * hH x ^ σ)
    {c : AdelicUnitaryNN E n → ℂ} (hc : Continuous c) (hcΓ : ∀ γ ∈ ΓH E n, ∀ x, c (γ * x) = c x)
    (hct : ∀ x, ∫ u in F, c (u.1 * x) ∂ν = 0) (hrap : ∀ r : ℝ, ∃ B', ∀ x, ‖c x‖ ≤ B' * unitaryQuotientHeight x ^ r) :
    ∫ y in D, (∑' q : RationalSiegelCosets E n, logHeightMul b w (q.out.1 * y)) * starRingEnd ℂ (c y) ∂μ = 0 := by
  have := hq.1
  obtain ⟨B, r, hB⟩ := godement_summable_siegelHeight_rpow hs hσ
  obtain ⟨B', hB'⟩ := hrap (-|r|)
  have A0 : 0 ≤ A := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hA 1)) (Real.rpow_pos_of_pos (siegelHeight_pos₂ hs _) _)
  have B0 : 0 ≤ B := nonneg_of_mul_nonneg_left ((tsum_nonneg fun q => Real.rpow_nonneg (siegelHeight_pos₂ hs _).le _).trans
    (hB 1).2) (Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos (hh1 _)) _)
  have B0' : 0 ≤ B' := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hB' 1))
    (Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos (nrmH_ge hh1 _)) _)
  set Ψ : AdelicUnitaryNN E n → ℂ := fun g => logHeightMul b w g * starRingEnd ℂ (c g)
  have cΨ : Continuous Ψ := (continuous_logHeightMul hs hw hb).mul (Complex.continuous_conj.comp hc)
  have hN : ∀ u ∈ SiegelUnipotentRadical n (AdeleRingProduct E), u ∈ ΓH E n → ∀ g, Ψ (u * g) = Ψ g := fun u hu hΓ g => by
    simp only [Ψ]; rw [logHeightMul_radical_mul hs hw b hu, hcΓ u hΓ]
  have hA' : ∀ (j : GL (Fin n) E) g, Ψ ((iH.comp UnitaryLift.mH) j * g) = Ψ g := fun j g => by
    simp only [Ψ, MonoidHom.comp_apply]; rw [logHeightMul_rational_parabolic_mul hs hw b (siegelLevi_mem_siegelParabolicOverRing j), hcΓ _ (iH_mem _)]
  have h0 : ∀ g, ∫ e in F, Ψ (e.1 * g) ∂ν = 0 := fun g => by
    rw [show (fun e : SiegelUnipotentRadical n (AdeleRingProduct E) => Ψ (e.1 * g)) = fun e => logHeightMul b w g * starRingEnd ℂ (c (e.1 * g)) from
      funext fun e => by simp only [Ψ, logHeightMul_radical_mul hs hw b e.2]]
    rw [integral_const_mul, integral_conj, hct g, map_zero, mul_zero]
  have : SigmaFinite μ := inferInstance
  have : SFinite ν := inferInstance
  have key := EisensteinContinuation.C.integral_tsum_eq_zero_of_constantTerm_eq_zero (κ := GL (Fin n) E) (ι := RationalSiegelCosets E n) (r := fun q => q.out.1) (iH.comp UnitaryLift.mH) hD hq.2.1
    hq.2.2.1 repsOf_levi_mul_coset_out
    (fun j u hu => by simpa [rationalEmbedding_siegelLevi] using mH_conj_mem_UH (GeneralLinearGroup.map (φK E) j) hu) (Ψ := Ψ)
    cΨ.measurable hN hA' h0 ?_
  · refine Eq.trans (congrArg (fun f => ∫ y in D, f y ∂μ) (funext fun y => ?_)) key
    simp only [Ψ]
    rw [← tsum_mul_right]
    exact tsum_congr fun q => by rw [hcΓ _ q.out.2]
  · have bd : ∀ g, ∑' q : RationalSiegelCosets E n, ‖Ψ (q.out.1 * g)‖ₑ ≤ ENNReal.ofReal (A * B * (B' * 2 ^ |r|)) := fun g => by
      have n1 := nrmH_ge hh1 g
      have hlt : unitaryQuotientHeight g < 2 * unitaryQuotientHeight g := by linarith
      obtain ⟨γ, hγ⟩ : ∃ γ : ΓH E n, ht (γ.1 * g).1 < 2 * unitaryQuotientHeight g := exists_lt_of_ciInf_lt hlt
      have s1 : ∑' q : RationalSiegelCosets E n, hH (q.out.1 * g) ^ σ ≤ B * ht (γ.1 * g).1 ^ r := by
        rw [← tsum_siegelHeight_rpow_rational_mul hs σ γ.1 γ.2 g]; exact (hB _).2
      have s2 : ht (γ.1 * g).1 ^ r ≤ (2 * unitaryQuotientHeight g) ^ |r| :=
        (Real.rpow_le_rpow_of_exponent_le (hh1 _) (le_abs_self r)).trans
          (Real.rpow_le_rpow (lt_of_lt_of_le one_pos (hh1 _)).le hγ.le (abs_nonneg r))
      have s3 : ‖c g‖ * (2 * unitaryQuotientHeight g) ^ |r| ≤ B' * 2 ^ |r| := by
        rw [Real.mul_rpow (by norm_num) (by positivity)]
        calc ‖c g‖ * (2 ^ |r| * unitaryQuotientHeight g ^ |r|) ≤ B' * unitaryQuotientHeight g ^ (-|r|) * (2 ^ |r| * unitaryQuotientHeight g ^ |r|) :=
              mul_le_mul_of_nonneg_right (hB' g) (by positivity)
          _ = B' * 2 ^ |r| := by
              rw [Real.rpow_neg (by positivity)]; field_simp
      have t1 : ∀ q : RationalSiegelCosets E n, ‖Ψ (q.out.1 * g)‖ₑ ≤ ENNReal.ofReal (A * ‖c g‖ * hH (q.out.1 * g) ^ σ) := fun q => by
        simp only [Ψ]
        rw [hcΓ _ q.out.2, ← ofReal_norm_eq_enorm, norm_mul, Complex.norm_conj]
        exact ENNReal.ofReal_le_ofReal (by nlinarith [hA (q.out.1 * g), norm_nonneg (c g)])
      refine (ENNReal.tsum_le_tsum t1).trans ?_
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun q => mul_nonneg (mul_nonneg A0 (norm_nonneg _)) (Real.rpow_nonneg (siegelHeight_pos₂ hs _).le _))
        ((hB g).1.mul_left _), tsum_mul_left]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : A * ‖c g‖ * ∑' q : RationalSiegelCosets E n, hH (q.out.1 * g) ^ σ ≤ A * ‖c g‖ * (B * (2 * unitaryQuotientHeight g) ^ |r|) :=
        mul_le_mul_of_nonneg_left (s1.trans (mul_le_mul_of_nonneg_left s2 B0)) (mul_nonneg A0 (norm_nonneg _))
      refine h1.trans (le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_left s3 (mul_nonneg A0 B0)))
    refine ne_top_of_le_ne_top ?_ (lintegral_mono bd)
    rw [setLIntegral_const]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hDf.ne
end UnitaryWhittaker.SiegelBruhatDecomposition
end
end
section
open Matrix Module NumberField MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker
open SymplecticTransfer UnitaryLift EisensteinContinuation.L SymplecticTransfer.AbstractUnfolding UnitaryWhittaker.SiegelBruhatDecomposition
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG tG)
set_option synthInstance.maxHeartbeats 400000 in
theorem bruhat_of (hM : IntertwiningExchangesSections) : TBruhat := by
  intro hBase E _ _ _ n hUnr hn hs π S du f hf hfd hbd
  have hMM := hM hBase E n hUnr hn hs π S du f hf hfd hbd
  obtain ⟨hIwa, -, hHt, hMeas, -, -⟩ := hBase
  have hK : IsCompact (AdelicMaximalCompactH E n : Set (AdelicUnitaryNN E n)) := (hIwa E (EvenUnitaryIndex n) (EvenFormMatrix n (AdeleRingProduct E)) (unitaryDatumH E n) hUnr).1
  have hht := (hHt E (EvenUnitaryIndex n)).2.2.1
  have hh1 := (hHt E (EvenUnitaryIndex n)).1
  have hme := hMeas E (EvenUnitaryIndex n) (EvenFormMatrix n (AdeleRingProduct E)) (unitaryDatumH E n) hUnr
  have : DiscreteTopology (ΓH E n) := disc_ΓH hme.2.2.1
  set d := S.data f with hd
  have W : ∀ w ∈ d.𝒲, IsCuspidalSiegelSection w ∧ HasCompactTypeInTranslateSpan f w := fun w hw => ⟨W_good S.cen hw, W_levelThetaFixedPoints hw⟩
  have bd : ∀ b, d.Adm b → ∀ w ∈ d.𝒲, ∃ A σ : ℝ, (n : ℝ) < σ ∧ ∀ x, ‖logHeightMul b w x‖ ≤ A * hH x ^ σ := by
    rintro b ⟨-, C, x₁, hx, hb⟩ w hw
    obtain ⟨B, hB⟩ := hbd w hw
    refine ⟨C * B, x₁ + (n : ℝ) / 2, by change (n : ℝ) / 2 < x₁ at hx; linarith, norm_logHeightMul_le hs (B := B) ?_ hb⟩
    intro x; exact hB x
  have eisE : ∀ Φ : AdelicUnitaryNN E n → ℂ, d.EisensteinSum Φ = fun x => ∑' q : RationalSiegelCosets E n, Φ (q.out.1 * x) := fun Φ =>
    funext fun x => tsum_congr fun q => one_mul _
  have ctE : ∀ (j : d.J) (φ : AdelicUnitaryNN E n → ℂ) x, d.constantTerm₂ j φ x = ∫ u in S.F j, φ (u.1 * x) ∂S.ν j := fun j φ x =>
    integral_congr_ae (.of_forall fun u => one_mul _)
  have q0 := S.q ⟨n, S.hn, le_rfl⟩
  refine ⟨fun b hb w hw => ?_, fun b hb w hw x => ?_, fun b hb w hw j hj => ?_, fun b hb w hw => ?_, hMM.1, hMM.2,
    fun s hs' w hw c hc => ?_⟩
  · obtain ⟨A, σ, hσ, hA⟩ := bd b hb w hw
    rw [eisE]
    exact eis_mem_C hs hK hf.2.1 (continuous_logHeightMul hs (W w hw).1 hb.1) (logHeightMul_levelThetaFixedPoints hs (W w hw).2 b)
      (fun p hp x => logHeightMul_rational_parabolic_mul hs (W w hw).1 b hp x) hσ hA
  · obtain ⟨A, σ, hσ, hA⟩ := bd b hb w hw
    refine ((int_w0 hs hht hh1 q0 hσ x).const_mul A).mono' ?_ (.of_forall fun u => hA _)
    exact ((continuous_logHeightMul hs (W w hw).1 hb.1).comp ((continuous_const.mul continuous_subtype_val).mul
      continuous_const)).aestronglyMeasurable
  · obtain ⟨A, σ, hσ, hA⟩ := bd b hb w hw
    funext x
    rw [ctE, eisE]
    exact (constantTerm_eisenstein hs hht hh1 (W w hw).1 hb.1 hσ hA j.2.1 j.2.2 (S.q j) x).1
      (lt_of_le_of_ne j.2.2 fun h => hj (Subtype.ext h))
  · obtain ⟨A, σ, hσ, hA⟩ := bd b hb w hw
    funext x
    rw [ctE, eisE, Pi.add_apply]
    have k := (constantTerm_eisenstein hs hht hh1 (W w hw).1 hb.1 hσ hA S.hn le_rfl q0 x).2 rfl
    refine Eq.trans ?_ (k.trans ?_)
    · rfl
    · show _ = _ + 1 * _
      rw [one_mul]; rfl
  · have hb := EisensteinContinuation.Data.adm_exp (d := d) hs'
    obtain ⟨A, σ, hσ, hA⟩ := bd _ hb w hw
    have := S.haar
    show ∫ y, d.EisensteinSum (d.flatSection s w) y * starRingEnd ℂ (c y) ∂(S.μ.restrict S.D) = 0
    rw [eisE]
    exact eisenstein_unfolding hs hh1 S.fd ((hme.2.2.2.1 S.μ S.haar).2.2 S.D S.fd) q0 (W w hw).1 hb.1 hσ hA hc.1.1.1 hc.1.2
      (fun x => (ctE d.p c x).symm.trans (congrFun (hc.2.1 d.p) x)) fun r => hc.2.2 r
end UnitaryWhittaker
end
end
