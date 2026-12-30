import Gln.Functoriality.SmallRank.RealGroups.UnitaryExponents.Statements
import Gln.Functoriality.SmallRank.RealGroups.UnitaryExponents.LanglandsLimit
import Gln.Functoriality.SmallRank.Adeles.ThetaSums.AdelicVectors
open NumberField Matrix MeasureTheory
open scoped ENNReal Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.H
open AutomorphicRepresentationsGL SymplecticTransfer
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} (w : CP K)
theorem jC_apply₂ (y : GL (Fin n) ℂ) : jC w y = ((1, Pi.mulSingle w y), 1) := rfl
theorem w_mul (g : G K n) (y : GL (Fin n) ℂ) : (g * jC w y).1.2 w = g.1.2 w * y := by
  simp [jC_apply₂]
theorem v_mul (g : G K n) (y : GL (Fin n) ℂ) {v : CP K} (h : v ≠ w) : (g * jC w y).1.2 v = g.1.2 v := by
  simp [jC_apply₂, Pi.mulSingle_eq_of_ne h]
theorem r_mul (g : G K n) (y : GL (Fin n) ℂ) : (g * jC w y).1.1 = g.1.1 := by simp [jC_apply₂]
theorem f_mul (g : G K n) (y : GL (Fin n) ℂ) : (g * jC w y).2 = g.2 := by simp [jC_apply₂]
variable {w} in
theorem lr_ap (hn : 0 < n) (g : G K n) (i : Fin n) : lr g i = adelicMatrixHom₂ g ⟨n - 1, by omega⟩ i := by
  simp only [lr, act, rv, Matrix.vecMul, dotProduct]
  rw [Finset.sum_eq_single (⟨n - 1, by omega⟩ : Fin n)]
  · simp [eA, show n - 1 + 1 = n by omega]
  · intro b _ hb
    have : (b : ℕ) + 1 ≠ n := fun e => hb (Fin.ext (by simp; omega))
    simp [eA, this]
  · simp
theorem lr_w (hn : 0 < n) (g : G K n) (i : Fin n) : (lr g i).1.2 w = (g.1.2 w).val ⟨n - 1, by omega⟩ i := by
  rw [lr_ap hn]; rfl
theorem off_mul (hn : 0 < n) (g : G K n) (y : GL (Fin n) ℂ) : RankinSelbergTheory.H.Off w (lr (g * jC w y)) (lr g) := fun i => by
  refine ⟨?_, fun v hv => ?_, ?_⟩
  · rw [lr_ap hn, lr_ap hn]; show (fun u => ((g * jC w y).1.1 u).val _ i) = fun u => (g.1.1 u).val _ i; rw [r_mul]
  · rw [lr_ap hn, lr_ap hn]; show ((g * jC w y).1.2 v).val _ i = (g.1.2 v).val _ i; rw [v_mul w g y hv]
  · rw [lr_ap hn, lr_ap hn]; show (g * jC w y).2.val _ i = g.2.val _ i; rw [f_mul]
theorem nw_lr_eq_sum_norm_sq_lastRow (hn : 0 < n) (g : G K n) : nw w (lr g) = ∑ i, ‖(g.1.2 w).val ⟨n - 1, by omega⟩ i‖ ^ 2 := by
  simp only [nw, lr_w w hn]
theorem ad_jC_eq_norm_det_sq (y : GL (Fin n) ℂ) : ad (jC w y : G K n) = ‖(y.val).det‖ ^ 2 := by
  simp only [ad, adelicDet, abI, jC_apply₂]
  have e1 : ∀ u : AutomorphicRepresentationsGL.RP K, |((GeneralLinearGroup.det ((1 : AutomorphicRepresentationsGL.RP K → GL (Fin n) ℝ) u) : ℝˣ) : ℝ)| = 1 := fun u => by simp
  have e2 : ∀ v : CP K, ‖((GeneralLinearGroup.det ((Pi.mulSingle w y : CP K → GL (Fin n) ℂ) v) : ℂˣ) : ℂ)‖ ^ 2 =
      if v = w then ‖(y.val).det‖ ^ 2 else 1 := fun v => by
    by_cases h : v = w
    · rw [h]; simp
    · rw [Pi.mulSingle_eq_of_ne h]; simp [h]
  simp only [e1, e2, Finset.prod_const_one, one_mul, Finset.prod_ite_eq', Finset.mem_univ, if_true, map_one,
    Units.val_one, norm_one, finprod_one, mul_one]
theorem ad_mul_jC_eq_mul_norm_det_sq (g : G K n) (y : GL (Fin n) ℂ) : ad (g * jC w y) = ad g * ‖(y.val).det‖ ^ 2 := by
  rw [ad_mul, ad_jC_eq_norm_det_sq]
theorem adI_mul_jC_eq_mul_norm_det_sq (g : G K n) (y : GL (Fin n) ℂ) : adI (g * jC w y).1 = adI g.1 * ‖(y.val).det‖ ^ 2 := by
  have : ((g * jC w y).1, (1 : GF K n)) = ((g.1, 1) : G K n) * jC w y := by simp [jC_apply₂]
  rw [adI, this, ad_mul_jC_eq_mul_norm_det_sq]; rfl
def scal (n : ℕ) (u : ℝ) : GL (Fin n) ℂ :=
  GeneralLinearGroup.scalar (Fin n) (Units.mk0 ((Real.exp u : ℝ) : ℂ) (by exact_mod_cast (Real.exp_pos u).ne'))
def zw (u : ℝ) : G K n := jC w (scal n u)
theorem scal_comm (u : ℝ) (y : GL (Fin n) ℂ) : scal n u * y = y * scal n u := Units.ext (by
  simp only [scal, GeneralLinearGroup.scalar, Units.val_mul]
  simp [← Matrix.smul_one_eq_diagonal, Matrix.smul_mul, Matrix.mul_smul])
theorem zw_mul_comm_complexPlace (u : ℝ) (x : G K n) : zw w u * x = x * zw w u := by
  refine Prod.ext (Prod.ext ?_ (funext fun v => ?_)) ?_
  · simp [zw, jC_apply₂]
  · by_cases h : v = w
    · rw [h]; simp [zw, jC_apply₂, scal_comm]
    · simp [zw, jC_apply₂, Pi.mulSingle_eq_of_ne h]
  · simp [zw, jC_apply₂]
theorem zw_neg_eq_inv_complexPlace (u : ℝ) : (zw w (-u) : G K n) = (zw w u)⁻¹ := by
  rw [zw, zw, ← map_inv]; congr 1
  refine Units.ext ?_
  simp [scal, GeneralLinearGroup.scalar, Real.exp_neg]
theorem det_scal (u : ℝ) : ‖((scal n u).val).det‖ ^ 2 = Real.exp (2 * n * u) := by
  simp [scal, GeneralLinearGroup.scalar, Matrix.det_smul, Real.exp_nat_mul, ← Real.exp_nat_mul]
  ring_nf
section iw
open LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.NumberFieldFlath AutomorphicRepresentationsGL.BadulescuRenardClassification
theorem norm_det_eq_prod_dI_complex (h : GL (Fin n) ℂ) : ‖h.val.det‖ = ∏ a, dI h a := by
  obtain ⟨b, k, hk, hb, rfl⟩ := iwasawa_decomposition₂ h
  have e := (ext (𝕜 := ℂ) n).2.1 b k hb hk
  simp only [e]
  rw [Units.val_mul, det_mul, norm_mul, det_of_upperTriangular hb, norm_prod]
  have : ‖(k.val).det‖ = 1 := by
    have := LocalHarmonicAnalysis.Lr.A.det_K (𝕜 := ℂ) (n := n) ⟨k, hk⟩
    simpa [← coe_nnnorm] using congrArg (fun x : NNReal => (x : ℝ)) this
  rw [this, mul_one]
theorem sum_norm_sq_lastRow_eq_dI_sq_complex (hn : 0 < n) (h : GL (Fin n) ℂ) :
    ∑ i, ‖h.val ⟨n - 1, by omega⟩ i‖ ^ 2 = dI h ⟨n - 1, by omega⟩ ^ 2 := by
  obtain ⟨b, k, hk, hb, rfl⟩ := iwasawa_decomposition₂ h
  set l : Fin n := ⟨n - 1, by omega⟩
  rw [(ext (𝕜 := ℂ) n).2.1 b k hb hk l]
  have e : ∀ i, (b * k).val l i = b.val l l * k.val l i := fun i => by
    rw [Units.val_mul, mul_apply, Finset.sum_eq_single l]
    · intro c _ hc
      have : c < l := lt_of_le_of_ne (Fin.le_def.2 (by simp [l]; omega)) hc
      rw [hb this, zero_mul]
    · simp
  simp only [e, norm_mul, mul_pow, ← Finset.mul_sum]
  have k1 : k.val * k.valᴴ = 1 := mul_eq_one_comm.1 (AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact.1 hk)
  have : ∑ i, ‖k.val l i‖ ^ 2 = 1 := by
    have := congrFun (congrFun k1 l) l
    rw [mul_apply, one_apply_eq] at this
    have e2 : ∀ i, k.val l i * k.valᴴ i l = ((‖k.val l i‖ ^ 2 : ℝ) : ℂ) := fun i => by
      rw [conjTranspose_apply, RCLike.star_def, RCLike.mul_conj]; simp
    simp only [e2] at this
    exact_mod_cast this
  rw [this, mul_one]
end iw
end RankinSelbergTheory.H
