import Gln.Functoriality.SmallRank.TraceFormula.TwistedUnfolding.FiniteDifferences
import Gln.Functoriality.SmallRank.TraceFormula.TwistedUnfolding.ParabolicSupport
import Gln.Functoriality.SmallRank.Lattices.AdelicLatticeDegree.PluckerVector
import Gln.Functoriality.SmallRank.Adeles.UnitaryGroups.Basic
import Gln.Functoriality.SmallRank.Statements.JacquetLanglands.Correspondence
import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChange.Defs
section
open NumberField Matrix Module
open RankinSelbergTheory AutomorphicRepresentationsGL
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct tG jG adelicMatrixHom₂ jG_tG_eq_self φK)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace FrequencyHeightBound
open RelativeConstantTerm AdelicUnipotentCoordinates
variable {N : ℕ} {E : Type} [Field E] [NumberField E] {I I' : Finset ℕ}
theorem exists_top {ξ : RelativeUnipotentIndex N I I' → E} (h : ξ ≠ 0) : ∃ p : RelativeUnipotentIndex N I I', ξ p ≠ 0 ∧
    ∀ q : RelativeUnipotentIndex N I I', ξ q ≠ 0 → bk I' q.1.2 + bk I' p.1.1 ≤ bk I' q.1.1 + bk I' p.1.2 := by
  classical
  obtain ⟨p0, hp0⟩ := Function.ne_iff.1 h
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun q : RelativeUnipotentIndex N I I' => ξ q ≠ 0)
    (fun q => (bk I' q.1.2 : ℤ) - bk I' q.1.1) ⟨p0, by simpa using hp0⟩
  refine ⟨p, by simpa using hp, fun q hq => ?_⟩
  have := hmax q (by simpa using hq)
  omega
theorem Z_coord (hI : I ⊆ I') {m n₁ n₂ : AdelicGeneralLinear E N} (hn₁ : n₁ ∈ AdelicUnipotentRadical₂ E (N := N) I' ⊓ AdelicLevi₂ E I) (hn₂ : n₂ ∈ AdelicUnipotentRadical₂ E (N := N) I' ⊓ AdelicLevi₂ E I)
    (hm : m ∈ AdelicLevi₂ E (N := N) I') (x : AdelicRowVector E (RelativeUnipotentIndex N I I')) {s t : ℕ} (hst : s < t)
    (hX : ∀ d c, (sV I I' x)ᵀ d c ≠ 0 → bk I' d + s ≤ bk I' c + t) (b' a' : Fin N)
    (h : (adelicMatrixHom₂ m⁻¹ * selectBlock I' s t (sV I I' x)ᵀ * adelicMatrixHom₂ m) b' a' ≠ 0) :
    ∃ p : RelativeUnipotentIndex N I I', (adelicMatrixHom₂ m⁻¹ * selectBlock I' s t (sV I I' x)ᵀ * adelicMatrixHom₂ m) b' a' = act x (iT (gL I I' (m⁻¹ * n₂) (n₁ * m))) p := by
  obtain ⟨c, h3, h4⟩ := ex_mul h
  obtain ⟨d, h5, h6⟩ := ex_mul h3
  have bm := blockDiagonal_of_mem_adelicLevi hm
  have bm' := blockDiagonal_of_mem_adelicLevi (inv_mem hm)
  have e1 : bk I' b' = bk I' d := by_contra fun q => h5 (bm' _ _ q)
  have e2 : bk I' c = bk I' a' := by_contra fun q => h4 (bm _ _ q)
  obtain ⟨f1, f2, f3⟩ := selectBlock_ne h6
  have f4 : bk I c = bk I d := (relativeNilpotent_coordinateMatrix x c d f3).1
  have hP : bk I a' = bk I b' ∧ bk I' a' < bk I' b' :=
    ⟨(blockIndex_eq_of_subset₂ hI e2.symm).trans (f4.trans (blockIndex_eq_of_subset₂ hI e1.symm)), by omega⟩
  refine ⟨⟨(a', b'), hP⟩, ?_⟩
  have hA := mul_mem (inv_mem (mem_P_of_M hI hm)) (mem_P_of_N hn₂)
  have hB := mul_mem (mem_P_of_N hn₁) (mem_P_of_M hI hm)
  rw [zeta_eq hA hB]
  have r1 : adelicMatrixHom₂ (n₁ * m)⁻¹ * (sV I I' x)ᵀ * adelicMatrixHom₂ (m⁻¹ * n₂)⁻¹ = adelicMatrixHom₂ m⁻¹ * (adelicMatrixHom₂ n₁⁻¹ * (sV I I' x)ᵀ * adelicMatrixHom₂ n₂⁻¹) * adelicMatrixHom₂ m := by
    rw [_root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, map_mul, map_mul]
    simp only [Matrix.mul_assoc]
  show _ = (adelicMatrixHom₂ (n₁ * m)⁻¹ * (sV I I' x)ᵀ * adelicMatrixHom₂ (m⁻¹ * n₂)⁻¹) b' a'
  rw [r1]
  refine tri_congr bm' bm fun d' c' hd hc => ?_
  have u1 : bk I' d' = t := by omega
  have u2 : bk I' c' = s := by omega
  rw [nn_block (blockUnipotent_of_mem_adelicUnipotentRadical (inv_mem (Subgroup.mem_inf.1 hn₁).1)) (blockUnipotent_of_mem_adelicUnipotentRadical (inv_mem (Subgroup.mem_inf.1 hn₂).1)) hX u1 u2]
  simp [selectBlock, u1, u2]
def uT {T : Matrix (Fin N) (Fin N) E} (h : T * T = 0) : GL (Fin N) E :=
  ⟨1 + T, 1 - T, by simp [add_mul, mul_sub, h], by simp [sub_mul, mul_add, h]⟩
theorem gap_le (h1 : DegreeInvariance) (h2 : DegreeSupermodularNorthcott) (m : AdelicGeneralLinear E N) (u : GL (Fin N) E) {j : ℕ} (hj1 : 1 ≤ j) (hjN : j < N)
    (hp : deg m (standardFlagSubspace E N j) = (adelicDegreeFunction h2 m).p j) (hne : (standardFlagSubspace E N j).map (Matrix.toLin' u.val) ≠ standardFlagSubspace E N j) :
    (adelicDegreeFunction h2 m).gap j ≤ j * lip (m⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ u⁻¹ * m) := by
  by_contra hg
  push Not at hg
  have hl := MinorNorms.lip_nonneg (m⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ u⁻¹ * m)
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hpos : 0 < (adelicDegreeFunction h2 m).gap j := lt_of_le_of_lt (mul_nonneg hj0 hl) hg
  have e : deg m ((standardFlagSubspace E N j).map (Matrix.toLin' u.val)) = deg (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ u⁻¹ * m) (standardFlagSubspace E N j) := by
    have := (h1 E N (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ u⁻¹ * m)).2.1 u (standardFlagSubspace E N j)
    rwa [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul] at this
  have l := (h1 E N m).2.2.2.1 (m⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ u⁻¹ * m) (standardFlagSubspace E N j)
  have e2 : m * (m⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ u⁻¹ * m) = AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ u⁻¹ * m := by
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
  rw [e2, Ch.rk_std hjN.le, ← e, hp] at l
  have r0 : finrank E (standardFlagSubspace E N j) = j := Ch.rk_std hjN.le
  have e3 : ((standardFlagSubspace E N j).map (Matrix.toLin' u.val)).map (Matrix.toLin' (u⁻¹).val) = standardFlagSubspace E N j := by
    rw [← Submodule.map_comp, ← Matrix.toLin'_mul, Units.inv_mul, Matrix.toLin'_one, Submodule.map_id]
  have r1 : finrank E ((standardFlagSubspace E N j).map (Matrix.toLin' u.val)) = j := by
    refine le_antisymm ((Submodule.finrank_map_le _ _).trans_eq r0) ?_
    calc j = finrank E (((standardFlagSubspace E N j).map (Matrix.toLin' u.val)).map (Matrix.toLin' (u⁻¹).val)) := by rw [e3, r0]
      _ ≤ _ := Submodule.finrank_map_le _ _
  have hr : finrank E (Fin N → E) = N := Module.finrank_fin_fun E
  exact hne ((hn2 E (Fin N → E) (adelicDegreeFunction h2 m)).2.2.1 j _ _ hj1 (by rw [hr]; exact hjN) r1 r0
    (show _ < deg m _ by linarith) (show _ < deg m _ by linarith))
end FrequencyHeightBound
namespace AdelicUnipotentCoordinates
open RelativeConstantTerm FrequencyHeightBound
variable {N : ℕ} {I I' : Finset ℕ} {i : ℕ}
theorem hgt : FrequencyLargeAtComplexPlace N I I' i := by
  intro h1 h2 E _ _ _ st m n₁ n₂ g D ξ hD hn₁ hn₂ hm hstd g1 g2 hξ hlev
  classical
  have hI : I ⊆ I' := by rw [st.eq]; exact Finset.subset_union_left
  have hi1 := st.i1
  have hi2 := st.i2
  have hN : 1 ≤ N := by omega
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have : IsEmpty (AutomorphicRepresentationsGL.RP E) := ⟨FundamentalDomainFolding.no_real⟩
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = act (rv ξ) (iT (gL I I' (m⁻¹ * n₂) (n₁ * m))) := ⟨_, rfl⟩
  rw [← hζ] at hlev ⊢
  have hc : 0 ≤ ‖inf ζ‖ := norm_nonneg _
  have hy : (1 : ℝ) ≤ N * (1 + ‖inf ζ‖) := by nlinarith
  have hl0 : 0 ≤ Real.log (N * (1 + ‖inf ζ‖)) := Real.log_nonneg hy
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hlD : 0 ≤ Real.log D := Real.log_nonneg hD1
  have hfr : (0 : ℝ) ≤ finrank ℚ E := Nat.cast_nonneg _
  have hcd : (0 : ℝ) ≤ Fintype.card (AutomorphicRepresentationsGL.CP E) := Nat.cast_nonneg _
  by_cases hg : g ≤ 0
  · have t1 : g / N ≤ 0 := div_nonpos_of_nonpos_of_nonneg hg (by positivity)
    have t2 := mul_nonneg hfr hlD
    have t3 := mul_nonneg (mul_nonneg zero_le_two hcd) hl0
    linarith
  push Not at hg
  obtain ⟨⟨⟨a, b⟩, hP⟩, hp, hmax⟩ := exists_top hξ
  simp only at hp hmax
  have hP1 : bk I a = bk I b := hP.1
  have hP2 : bk I' a < bk I' b := hP.2
  have hTT := selectBlock_sq (J := I') hP2.ne (sV I I' ξ)ᵀ
  have hX : ∀ d c, (sV I I' (rv ξ))ᵀ d c ≠ 0 → bk I' d + bk I' a ≤ bk I' c + bk I' b := fun d c h => by
    have h' : sV I I' (rv ξ) c d ≠ 0 := h
    by_cases q : bk I c = bk I d ∧ bk I' c < bk I' d
    · have : ξ ⟨(c, d), q⟩ ≠ 0 := fun e => h' (by simp [sV, q, rv, e])
      exact hmax _ this
    · exact absurd (by simp [sV, q]) h'
  have hT : (selectBlock I' (bk I' a) (bk I' b) (sV I I' ξ)ᵀ).map (φK E) = selectBlock I' (bk I' a) (bk I' b) (sV I I' (rv ξ))ᵀ := by
    rw [selectBlock_map, Matrix.transpose_map, ← sV_comp_ringHom]; rfl
  have hZc := Z_coord hI hn₁ hn₂ hm (rv ξ) hP2 hX
  rw [← hζ] at hZc
  have hzi : adelicMatrixHom₂ (m⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ (uT hTT)⁻¹ * m)⁻¹ = 1 + adelicMatrixHom₂ m⁻¹ * selectBlock I' (bk I' a) (bk I' b) (sV I I' (rv ξ))ᵀ * adelicMatrixHom₂ m := by
    have e0 : (m⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ (uT hTT)⁻¹ * m)⁻¹ = m⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ (uT hTT) * m := by
      simp [mul_assoc, map_inv]
    have e1 : (uT hTT).val.map (φK E) = 1 + selectBlock I' (bk I' a) (bk I' b) (sV I I' (rv ξ))ᵀ := by
      rw [← hT]
      exact (map_add (φK E).mapMatrix 1 _).trans (by rw [map_one]; rfl)
    rw [e0, map_mul, map_mul, adelicMatrix_rationalGL, e1, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, ← map_mul, inv_mul_cancel, map_one]
  have hb1 : ∀ a' b' w, ‖((adelicMatrixHom₂ m⁻¹ * selectBlock I' (bk I' a) (bk I' b) (sV I I' (rv ξ))ᵀ * adelicMatrixHom₂ m) a' b').1.2 w‖ ≤ ‖inf ζ‖ := fun a' b' w => by
    by_cases q : (adelicMatrixHom₂ m⁻¹ * selectBlock I' (bk I' a) (bk I' b) (sV I I' (rv ξ))ᵀ * adelicMatrixHom₂ m) a' b' = 0
    · rw [q]; simp
    · obtain ⟨p, e⟩ := hZc a' b' q
      rw [e]
      exact (norm_le_pi_norm (ζ p).1.2 w).trans ((norm_snd_le (ζ p).1).trans (norm_le_pi_norm (inf ζ) p))
  have hb2 : ∀ a' b', (D : AutomorphicRepresentationsGL.FiniteAdeles₄ E) * ((adelicMatrixHom₂ m⁻¹ * selectBlock I' (bk I' a) (bk I' b) (sV I I' (rv ξ))ᵀ * adelicMatrixHom₂ m) a' b').2 ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E := fun a' b' => by
    by_cases q : (adelicMatrixHom₂ m⁻¹ * selectBlock I' (bk I' a) (bk I' b) (sV I I' (rv ξ))ᵀ * adelicMatrixHom₂ m) a' b' = 0
    · rw [q]
      show (D : AutomorphicRepresentationsGL.FiniteAdeles₄ E) * 0 ∈ _
      rw [mul_zero]; exact zero_mem _
    · obtain ⟨p, e⟩ := hZc a' b' q
      rw [e]; exact hlev p
  have hlip := lip_bd hN hzi hc hD hb1 hb2
  obtain ⟨j, hj1, hj2⟩ := Finset.exists_mem_notMem_of_card_lt_card hP2
  simp only [Finset.mem_filter, not_and, not_le] at hj1 hj2
  have haj : (a : ℕ) < j := hj2 hj1.1
  have hjb : j ≤ (b : ℕ) := hj1.2
  have hab : a ≤ b := by
    show (a : ℕ) ≤ b
    omega
  have hjI : j ∉ I := fun q => ((FundamentalDomainFolding.bk_eq_iff_of_le hab).1 hP1 j q haj) hjb
  have hjj : j = i ∨ j = N - i := by
    have := hj1.1
    rw [st.eq] at this
    simpa [hjI] using this
  have hgj : g ≤ (adelicDegreeFunction h2 m).gap j := by
    rcases hjj with e | e <;> rw [e]
    · exact g1
    · exact g2
  have hj1' : 1 ≤ j := by omega
  have hjN : j < N := by omega
  have hpj : deg m (standardFlagSubspace E N j) = (adelicDegreeFunction h2 m).p j := by
    by_contra c
    have : standardFlagPolygonIndicator h2 I' m = 0 := by
      simp only [standardFlagPolygonIndicator]
      rw [if_neg]
      exact fun q => c (q j hj1.1)
    rw [this] at hstd
    exact zero_ne_one hstd
  have hne : (standardFlagSubspace E N j).map (Matrix.toLin' (uT hTT).val) ≠ standardFlagSubspace E N j := by
    intro e
    have m1 : (Pi.single a (1 : E) : Fin N → E) ∈ standardFlagSubspace E N j := by
      rw [WeightedUnfolding.mem_std']
      intro c hc'
      have : c ≠ a := fun q => by subst q; omega
      simp [this]
    have m2 : Matrix.toLin' (uT hTT).val (Pi.single a 1) ∈ standardFlagSubspace E N j := by
      rw [← e]; exact Submodule.mem_map_of_mem m1
    have m3 := (WeightedUnfolding.mem_std'.1 m2) b hjb
    have hba : b ≠ a := fun q => by subst q; omega
    have m4 : (uT hTT).val b a = ξ ⟨(a, b), hP⟩ := by
      show (1 + selectBlock I' (bk I' a) (bk I' b) (sV I I' ξ)ᵀ) b a = _
      rw [Matrix.add_apply, Matrix.one_apply_ne hba, zero_add]
      simp [selectBlock, sV, hP1, hP2]
    rw [Matrix.toLin'_apply, Matrix.mulVec_single_one] at m3
    exact hp (m4.symm.trans m3)
  have hgap := gap_le h1 h2 m (uT hTT) hj1' hjN hpj hne
  have hln := MinorNorms.lip_nonneg (m⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ (uT hTT)⁻¹ * m)
  have hjN' : (j : ℝ) ≤ N := by exact_mod_cast hjN.le
  have hdiv : g / N ≤ lip (m⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ (uT hTT)⁻¹ * m) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  linarith
end AdelicUnipotentCoordinates
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix MeasureTheory Filter Topology IsDedekindDomain Module
open RankinSelbergTheory AutomorphicRepresentationsGL
open AdelicSymplecticBasics (Pl Fv toV)
open scoped ENNReal Nat
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace ExponentialLevelBound
open AdelicUnipotentCoordinates RelativeConstantTerm
variable {N : ℕ} {E : Type} [Field E] [NumberField E]
theorem lw_inv_le_exp_max_log (x : GL (Fin N) (FiniteAdeles₄ E)) (v : AdelicSymplecticBasics.Pl E) : UnitaryWhittaker.AdelicUnitaryHeight.lw v (x⁻¹).val ≤
    Real.exp (max 0 (Real.log (mxE ((GeneralLinearGroup.map (ev v) x)⁻¹).val))) := by
  refine UnitaryWhittaker.AdelicUnitaryHeight.localHeight_le (Real.one_le_exp (le_max_left _ _)) fun a b => ?_
  have h : ‖ev v ((x⁻¹).val a b)‖ ≤ mxE ((GeneralLinearGroup.map (ev v) x)⁻¹).val := by
    rw [← RelativeConstantTerm.map_inv_apply]; exact MinorNorms.norm_apply_le_maxEntryNorm _ a b
  refine h.trans ?_
  rcases (MinorNorms.maxEntryNorm_nonneg₂ ((GeneralLinearGroup.map (ev v) x)⁻¹).val).eq_or_lt with e | e
  · rw [← e]; positivity
  · calc _ = Real.exp (Real.log (mxE ((GeneralLinearGroup.map (ev v) x)⁻¹).val)) := (Real.exp_log e).symm
      _ ≤ _ := Real.exp_le_exp.2 (le_max_right _ _)
theorem heightProduct_le_exp_finiteLogNorm (x : GL (Fin N) (FiniteAdeles₄ E)) : UnitaryWhittaker.AdelicUnitaryHeight.PP (x⁻¹).val ≤ Real.exp (fl x) := by
  classical
  obtain ⟨T, hT⟩ := UnitaryWhittaker.AdelicUnitaryHeight.exists_Off (x⁻¹).val
  rw [UnitaryWhittaker.AdelicUnitaryHeight.finiteHeight_eq_prod_localHeight hT, fl]
  have hs := MinorNorms.lipschitz_finite_support_posLog_maxEntryNorm_inv x
  have key : ∑ v ∈ T, max 0 (Real.log (mxE ((GeneralLinearGroup.map (ev v) x)⁻¹).val)) ≤
      ∑ᶠ v : AdelicSymplecticBasics.Pl E, max 0 (Real.log (mxE ((GeneralLinearGroup.map (ev v) x)⁻¹).val)) := by
    rw [finsum_eq_sum_of_support_subset _ (s := hs.toFinset ∪ T) fun v hv => Finset.mem_union_left _ (hs.mem_toFinset.2 hv)]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun _ _ _ => le_max_left _ _
  calc _ ≤ ∏ v ∈ T, Real.exp (max 0 (Real.log (mxE ((GeneralLinearGroup.map (ev v) x)⁻¹).val))) :=
        Finset.prod_le_prod₀ (fun v _ => zero_le_one.trans (UnitaryWhittaker.AdelicUnitaryHeight.one_le_localHeight _ _)) fun v _ => lw_inv_le_exp_max_log x v
    _ = _ := (Real.exp_sum _ _).symm
    _ ≤ _ := Real.exp_le_exp.2 key
theorem den_mul (y z : GL (Fin N) (FiniteAdeles₄ E)) : ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ Real.exp (fl y + fl z⁻¹) ∧
    ∀ a b, (D : FiniteAdeles₄ E) * (y⁻¹ * z).val a b ∈ IntegralFiniteAdeles₃ E := by
  obtain ⟨D, d0, d1, d2⟩ := UnitaryWhittaker.AdelicUnitaryHeight.den ((y⁻¹).val * z.val)
  refine ⟨D, d0, d1.trans ?_, fun a b => d2 a b⟩
  have h1 := heightProduct_le_exp_finiteLogNorm y
  have h2 := heightProduct_le_exp_finiteLogNorm z⁻¹
  rw [inv_inv] at h2
  rw [Real.exp_add]
  exact (UnitaryWhittaker.AdelicUnitaryHeight.finiteHeight_mul_le _ _).trans (mul_le_mul h1 h2 (zero_le_one.trans (UnitaryWhittaker.AdelicUnitaryHeight.one_le_finiteHeight _)) (Real.exp_pos _).le)
theorem alg_O (a : 𝓞 E) : algebraMap E (FiniteAdeles₄ E) (a : E) ∈ IntegralFiniteAdeles₃ E := fun v => SymplecticTransfer.norm_toCompletion_integer_le_one a
theorem int_of_O {x : E} (h : algebraMap E (FiniteAdeles₄ E) x ∈ IntegralFiniteAdeles₃ E) : ∃ o : 𝓞 E, (o : E) = x := by
  have := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 E) E x fun v => by
    rw [← HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    exact (SymplecticTransfer.mem_int_iff _).2 (h v)
  obtain ⟨o, e⟩ := this
  exact ⟨o, e⟩
theorem card_quot (D : ℕ) (hD : 0 < D) : Nat.card (𝓞 E ⧸ Ideal.span {(D : 𝓞 E)}) = D ^ finrank ℚ E := by
  have h1 : Ideal.absNorm (Ideal.span {(D : 𝓞 E)}) = Nat.card (𝓞 E ⧸ Ideal.span {(D : 𝓞 E)}) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  rw [← h1, Ideal.absNorm_span_singleton]
  have : (D : 𝓞 E) = algebraMap ℤ (𝓞 E) (D : ℤ) := by simp
  rw [this, Algebra.norm_algebraMap, RingOfIntegers.rank]
  simp [Int.natAbs_pow]
theorem vol_le (D : ℕ) (hD : 0 < D) :
    μF E {y : FiniteAdeles₄ E | (D : FiniteAdeles₄ E) * y ∈ IntegralFiniteAdeles₃ E} ≤ ((D ^ finrank ℚ E : ℕ) : ℝ≥0∞) := by
  classical
  have hne : (D : 𝓞 E) ≠ 0 := Nat.cast_ne_zero.2 hD.ne'
  have hI : Ideal.span {(D : 𝓞 E)} ≠ ⊥ := by simpa using hne
  have : Finite (𝓞 E ⧸ Ideal.span {(D : 𝓞 E)}) := Ideal.finiteQuotientOfFreeOfNeBot _ hI
  let _ := Fintype.ofFinite (𝓞 E ⧸ Ideal.span {(D : 𝓞 E)})
  have hE : (D : E) ≠ 0 := Nat.cast_ne_zero.2 hD.ne'
  let c : (𝓞 E ⧸ Ideal.span {(D : 𝓞 E)}) → FiniteAdeles₄ E := fun r => algebraMap E (FiniteAdeles₄ E) (((Quotient.out r : 𝓞 E) : E) / D)
  have cover : {y : FiniteAdeles₄ E | (D : FiniteAdeles₄ E) * y ∈ IntegralFiniteAdeles₃ E} ⊆ ⋃ r, (fun u => u + -c r) ⁻¹' (IntegralFiniteAdeles₃ E : Set (FiniteAdeles₄ E)) := by
    intro y hy
    obtain ⟨q, hq⟩ := LocalHarmonicAnalysis.StrongMultiplicityOne₂.ex_f y
    have h1 : algebraMap E (FiniteAdeles₄ E) q - y ∈ IntegralFiniteAdeles₃ E := fun v => by simpa [ev_alg] using hq v
    have h2 : algebraMap E (FiniteAdeles₄ E) ((D : E) * q) ∈ IntegralFiniteAdeles₃ E := by
      have : algebraMap E (FiniteAdeles₄ E) ((D : E) * q) = (D : FiniteAdeles₄ E) * (algebraMap E (FiniteAdeles₄ E) q - y) + (D : FiniteAdeles₄ E) * y := by
        rw [map_mul, map_natCast]; ring
      rw [this]
      exact add_mem (mul_mem (natCast_mem _ _) h1) hy
    obtain ⟨o, ho⟩ := int_of_O h2
    have h3 : (Quotient.out (Ideal.Quotient.mk (Ideal.span {(D : 𝓞 E)}) o) : 𝓞 E) - o ∈ Ideal.span {(D : 𝓞 E)} :=
      (Ideal.Quotient.eq).1 (Ideal.Quotient.mk_out _)
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 h3
    refine Set.mem_iUnion.2 ⟨Ideal.Quotient.mk _ o, ?_⟩
    have h4 : c (Ideal.Quotient.mk _ o) = algebraMap E (FiniteAdeles₄ E) q + algebraMap E (FiniteAdeles₄ E) (t : E) := by
      have e : ((Quotient.out (Ideal.Quotient.mk (Ideal.span {(D : 𝓞 E)}) o) : 𝓞 E) : E) = t * D + D * q := by
        have := congrArg (fun u : 𝓞 E => (u : E)) ht
        simp only [map_sub, map_mul, map_natCast] at this
        rw [← ho]; linear_combination -this
      show algebraMap E (FiniteAdeles₄ E) _ = _
      rw [e, ← map_add]
      congr 1
      field_simp
      ring
    show y + -c _ ∈ IntegralFiniteAdeles₃ E
    rw [h4]
    have : y + -(algebraMap E (FiniteAdeles₄ E) q + algebraMap E (FiniteAdeles₄ E) (t : E)) = -(algebraMap E (FiniteAdeles₄ E) q - y) - algebraMap E (FiniteAdeles₄ E) (t : E) := by ring
    rw [this]
    exact sub_mem (neg_mem h1) (alg_O t)
  refine (measure_mono cover).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  have e : ∀ r, μF E ((fun u => u + -c r) ⁻¹' (IntegralFiniteAdeles₃ E : Set (FiniteAdeles₄ E))) = 1 := fun r => by
    rw [measure_preimage_add_right, μF_one]
  simp only [e, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [← Nat.card_eq_fintype_card, card_quot D hD]
section mo
variable {ι : Type} [Fintype ι]
theorem mem_integralAdeles_of_multiple {D : ℕ} {z : ι → FiniteAdeles₄ E} (h : IsIntegralAdelicMultiple D z) (i : ι) : z i ∈ IntegralFiniteAdeles₃ E := by
  obtain ⟨o, ho, e⟩ := h i
  rw [e]; exact mul_mem (natCast_mem _ _) ho
theorem multiple_iff_inv_mul_mem {D : ℕ} (hD : 0 < D) {z : ι → FiniteAdeles₄ E} :
    IsIntegralAdelicMultiple D z ↔ ∀ i, algebraMap E (FiniteAdeles₄ E) (D : E)⁻¹ * z i ∈ IntegralFiniteAdeles₃ E := by
  have hE : (D : E) ≠ 0 := Nat.cast_ne_zero.2 hD.ne'
  have e : (D : FiniteAdeles₄ E) * algebraMap E (FiniteAdeles₄ E) (D : E)⁻¹ = 1 := by
    rw [← map_natCast (algebraMap E (FiniteAdeles₄ E)), ← map_mul, mul_inv_cancel₀ hE, map_one]
  refine forall_congr' fun i => ⟨?_, fun h => ⟨_, h, ?_⟩⟩
  · rintro ⟨o, ho, q⟩
    rw [q, ← mul_assoc, mul_comm (algebraMap E (FiniteAdeles₄ E) _), e, one_mul]; exact ho
  · rw [← mul_assoc, e, one_mul]
theorem isOpen_integral_multiples {D : ℕ} (hD : 0 < D) : IsOpen {z : ι → FiniteAdeles₄ E | IsIntegralAdelicMultiple D z} := by
  simp only [multiple_iff_inv_mul_mem hD, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_integralFiniteAdeles₄.preimage (by fun_prop)
theorem isClosed_integral_multiples {D : ℕ} (hD : 0 < D) : IsClosed {z : ι → FiniteAdeles₄ E | IsIntegralAdelicMultiple D z} := by
  simp only [multiple_iff_inv_mul_mem hD, Set.ofPred_forall]
  exact isClosed_iInter fun i => isCompact_integralFiniteAdeles₄.isClosed.preimage (by fun_prop)
theorem multiple_of_mul_multiple {D D' : ℕ} {z : ι → FiniteAdeles₄ E} (h : IsIntegralAdelicMultiple (D * D') z) : IsIntegralAdelicMultiple D z := fun i => by
  obtain ⟨o, ho, e⟩ := h i
  exact ⟨_, mul_mem (natCast_mem _ D') ho, by rw [e, Nat.cast_mul, mul_assoc]⟩
theorem exists_M {U : Set (ι → FiniteAdeles₄ E)} (hU : IsOpen U) (h0 : (0 : ι → FiniteAdeles₄ E) ∈ U) :
    ∃ M : ℕ, 0 < M ∧ ∀ w, IsIntegralAdelicMultiple M w → w ∈ U := by
  have c0 : IsCompact {w : ι → FiniteAdeles₄ E | ∀ i, w i ∈ IntegralFiniteAdeles₃ E} := by
    simpa [Set.pi] using isCompact_univ_pi fun _ : ι => isCompact_integralFiniteAdeles₄ (K := E)
  have c1 : IsCompact ({w : ι → FiniteAdeles₄ E | ∀ i, w i ∈ IntegralFiniteAdeles₃ E} \ U) := c0.diff hU
  have hz : ({w : ι → FiniteAdeles₄ E | ∀ i, w i ∈ IntegralFiniteAdeles₃ E} \ U) ∩ ⋂ m : ℕ, {w : ι → FiniteAdeles₄ E | IsIntegralAdelicMultiple (m !) w} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun w hw => hw.1.2 ?_
    have : w = 0 := by
      funext i
      refine ext_ev fun v => ?_
      have hb : ∀ m : ℕ, ‖ev v (w i)‖ ≤ ‖toV v ((m ! : ℕ) : E)‖ := fun m => by
        obtain ⟨o, ho, e⟩ := (Set.mem_iInter.1 hw.2 m) i
        rw [e, map_mul, norm_mul, map_natCast, map_natCast]
        exact mul_le_of_le_one_right (norm_nonneg _) (ho v)
      have := ge_of_tendsto' (QuaternionJacquetLanglands.QuaternionWeakApproximation.norm_fact v) hb
      simpa using norm_le_zero_iff.1 this
    rw [this]; exact h0
  obtain ⟨m, hm⟩ := c1.elim_directed_family_closed _ (fun m => isClosed_integral_multiples (Nat.factorial_pos m))
    (Set.disjoint_iff_inter_eq_empty.2 hz)
    (directed_of_isDirected_le fun a b h w hw => by
      obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial h
      rw [Set.mem_setOf_eq, hc] at hw
      exact multiple_of_mul_multiple hw)
  refine ⟨m !, Nat.factorial_pos m, fun w hw => ?_⟩
  by_contra q
  exact Set.eq_empty_iff_forall_notMem.1 (Set.disjoint_iff_inter_eq_empty.1 hm) w ⟨⟨fun i => mem_integralAdeles_of_multiple hw i, q⟩, hw⟩
end mo
end ExponentialLevelBound
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Module
open RankinSelbergTheory AutomorphicRepresentationsGL
open RankinSelbergTheory.D (FiniteSchwartzBruhat HasFiniteAdelicLevel isCompact_hasFiniteAdelicLevel)
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace ExponentialLevelBound
open AdelicUnipotentCoordinates
variable {E : Type} [Field E] [NumberField E] {ι : Type} [Fintype ι] [DecidableEq ι]
variable (E ι) in
def IntegralMultipleSubgroup (M : ℕ) : AddSubgroup (ι → FiniteAdeles₄ E) where
  carrier := {z | IsIntegralAdelicMultiple M z}
  add_mem' {a b} ha hb i := by
    obtain ⟨o, ho, e⟩ := ha i
    obtain ⟨o', ho', e'⟩ := hb i
    exact ⟨o + o', add_mem ho ho', by rw [Pi.add_apply, e, e', mul_add]⟩
  zero_mem' i := ⟨0, zero_mem _, by simp⟩
  neg_mem' {a} ha i := by
    obtain ⟨o, ho, e⟩ := ha i
    exact ⟨-o, neg_mem ho, by rw [Pi.neg_apply, e, mul_neg]⟩
theorem mem_multipleSubgroup {M : ℕ} {z : ι → FiniteAdeles₄ E} : z ∈ IntegralMultipleSubgroup E ι M ↔ IsIntegralAdelicMultiple M z := Iff.rfl
theorem measure_level_le_pow (D : ℕ) (hD : 0 < D) :
    μf E ι {x | HasFiniteAdelicLevel D x} ≤ (((D ^ finrank ℚ E : ℕ) : ℝ≥0∞)) ^ Fintype.card ι := by
  have e : {x : ι → FiniteAdeles₄ E | HasFiniteAdelicLevel D x} = Set.pi Set.univ fun _ => {y : FiniteAdeles₄ E | (D : FiniteAdeles₄ E) * y ∈ IntegralFiniteAdeles₃ E} := by
    ext x; simp [HasFiniteAdelicLevel, Set.pi]
  rw [e, μf, Measure.pi_pi]
  calc _ ≤ ∏ i : ι, ((D ^ finrank ℚ E : ℕ) : ℝ≥0∞) := Finset.prod_le_prod' fun i _ => vol_le D hD
    _ = _ := by simp
theorem vol_Y {L : ℝ} (hL : 1 ≤ L) : μf E ι (⋃ D ∈ Finset.Icc 1 ⌊L⌋₊, {x | HasFiniteAdelicLevel D x}) ≤
    ENNReal.ofReal (L * L ^ (finrank ℚ E * Fintype.card ι)) := by
  have l0 : 0 ≤ L := zero_le_one.trans hL
  have t : ∀ D ∈ Finset.Icc 1 ⌊L⌋₊, μf E ι {x | HasFiniteAdelicLevel D x} ≤ ENNReal.ofReal (L ^ (finrank ℚ E * Fintype.card ι)) := fun D hD => by
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hD
    refine (measure_level_le_pow D h1).trans ?_
    have : (((D ^ finrank ℚ E : ℕ) : ℝ≥0∞)) ^ Fintype.card ι = ENNReal.ofReal (((D : ℝ) ^ finrank ℚ E) ^ Fintype.card ι) := by
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity)]
      simp
    rw [this, pow_mul]
    exact ENNReal.ofReal_le_ofReal (by
      have := (Nat.le_floor_iff l0).1 h2
      gcongr)
  refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum t).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (Nat.floor_le l0) (by positivity))
abbrev pr (M : ℕ) (x : ι → FiniteAdeles₄ E) : (ι → FiniteAdeles₄ E) ⧸ IntegralMultipleSubgroup E ι M := QuotientAddGroup.mk x
theorem fin_cosets {M : ℕ} (hM : 0 < M) {S A : Set (ι → FiniteAdeles₄ E)} (hS : IsCompact S) (hA : A ⊆ S) :
    (pr M '' A).Finite := by
  obtain ⟨t, ht⟩ := hS.elim_finite_subcover (fun c : ι → FiniteAdeles₄ E => {x | IsIntegralAdelicMultiple M (-c + x)})
    (fun c => (isOpen_integral_multiples hM).preimage (by fun_prop))
    fun x _ => Set.mem_iUnion.2 ⟨x, by
      show IsIntegralAdelicMultiple M (-x + x)
      rw [neg_add_cancel]; exact (IntegralMultipleSubgroup E ι M).zero_mem⟩
  refine (t.finite_toSet.image (pr M)).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨c, hc, h⟩ := Set.mem_iUnion₂.1 (ht (hA hx))
  exact ⟨c, hc, QuotientAddGroup.eq.2 h⟩
def bq (G : (ι → FiniteAdeles₄ E) → ℂ) (M : ℕ) (t : (ι → FiniteAdeles₄ E) ⧸ IntegralMultipleSubgroup E ι M) (x : ι → FiniteAdeles₄ E) : ℂ := open Classical in if pr M x = t then G x else 0
theorem cosetPiece_add_invariant {G : (ι → FiniteAdeles₄ E) → ℂ} {M e D₁ : ℕ} (hM : 0 < M) (d0 : 0 < D₁) {x₀ : ι → FiniteAdeles₄ E} (hl : HasFiniteAdelicLevel D₁ x₀)
    (hinv : ∀ D : ℕ, 0 < D → ∀ u, HasFiniteAdelicLevel D u → ∀ z, IsIntegralAdelicMultiple (D ^ e * M) z → G (u + z) = G u)
    (u z : ι → FiniteAdeles₄ E) (hz : IsIntegralAdelicMultiple (D₁ ^ e * M) z) : bq G M (pr M x₀) (u + z) = bq G M (pr M x₀) u := by
  have hW : z ∈ IntegralMultipleSubgroup E ι M := by
    rw [mul_comm] at hz
    exact multiple_of_mul_multiple hz
  have e1 : pr M (u + z) = pr M u := QuotientAddGroup.mk_add_of_mem u hW
  unfold bq
  rw [e1]
  split_ifs with h
  · refine hinv D₁ d0 u (fun i => ?_) z hz
    have hw : -u + x₀ ∈ IntegralMultipleSubgroup E ι M := QuotientAddGroup.eq.1 h
    have : u i = x₀ i - (-u + x₀) i := by simp
    rw [this, mul_sub]
    exact sub_mem (hl i) (mul_mem (natCast_mem _ _) (mem_integralAdeles_of_multiple hw i))
  · rfl
theorem finiteSchwartzBruhat_bq {G : (ι → FiniteAdeles₄ E) → ℂ} {M D : ℕ} (hD : 0 < D) {S : Set (ι → FiniteAdeles₄ E)} (hS : IsCompact S) (hG : ∀ x, G x ≠ 0 → x ∈ S)
    {t : (ι → FiniteAdeles₄ E) ⧸ IntegralMultipleSubgroup E ι M} (h : ∀ u z, IsIntegralAdelicMultiple D z → bq G M t (u + z) = bq G M t u) : FiniteSchwartzBruhat (bq G M t) := by
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun u => ?_, .intro hS fun x hx => ?_⟩
  · have hn : {x | IsIntegralAdelicMultiple D (-u + x)} ∈ 𝓝 u := ((isOpen_integral_multiples hD).preimage (by fun_prop)).mem_nhds (by
      show IsIntegralAdelicMultiple D (-u + u)
      rw [neg_add_cancel]; exact (IntegralMultipleSubgroup E ι D).zero_mem)
    filter_upwards [hn] with x hx
    have := h u _ hx
    rwa [add_neg_cancel_left] at this
  · have : G x = 0 := by
      by_contra q
      exact hx (hG x q)
    simp [bq, this]
theorem sum_cosetPiece {G : (ι → FiniteAdeles₄ E) → ℂ} {M : ℕ} {T : Finset ((ι → FiniteAdeles₄ E) ⧸ IntegralMultipleSubgroup E ι M)} (hT : ∀ x, G x ≠ 0 → pr M x ∈ T) (x : ι → FiniteAdeles₄ E) :
    ∑ t ∈ T, bq G M t x = G x := by
  classical
  simp only [bq]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · by_contra q
    exact h (hT x (Ne.symm q))
theorem sum_norm_cosetPiece {G : (ι → FiniteAdeles₄ E) → ℂ} {M : ℕ} {T : Finset ((ι → FiniteAdeles₄ E) ⧸ IntegralMultipleSubgroup E ι M)} (hT : ∀ x, G x ≠ 0 → pr M x ∈ T) (x : ι → FiniteAdeles₄ E) :
    ∑ t ∈ T, ‖bq G M t x‖ = ‖G x‖ := by
  classical
  have e : ∀ t, ‖if pr M x = t then G x else 0‖ = if pr M x = t then ‖G x‖ else 0 := fun t => by
    split_ifs <;> simp
  simp only [bq, e]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · have : G x = 0 := by
      by_contra q
      exact h (hT x q)
    simp [this]
theorem int_G {G : (ι → FiniteAdeles₄ E) → ℂ} {B L : ℝ} (hL : 1 ≤ L) (hB0 : 0 ≤ B) (hB : ∀ x, ‖G x‖ ≤ B)
    (hden : ∀ x, G x ≠ 0 → ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ L ∧ HasFiniteAdelicLevel D x) (hi : Integrable (fun x => ‖G x‖) (μf E ι)) :
    ∫ x, ‖G x‖ ∂μf E ι ≤ B * (L * L ^ (finrank ℚ E * Fintype.card ι)) := by
  have l0 : 0 ≤ L := zero_le_one.trans hL
  set Y : Set (ι → FiniteAdeles₄ E) := ⋃ D ∈ Finset.Icc 1 ⌊L⌋₊, {x | HasFiniteAdelicLevel D x} with hY
  have hv := vol_Y (E := E) (ι := ι) hL
  have ym : MeasurableSet Y := Finset.measurableSet_biUnion _ fun D hD =>
    (isCompact_hasFiniteAdelicLevel (Finset.mem_Icc.1 hD).1).measurableSet
  have yf : μf E ι Y ≠ ⊤ := (hv.trans_lt ENNReal.ofReal_lt_top).ne
  have hle : ∀ x, ‖G x‖ ≤ Y.indicator (fun _ => B) x := fun x => by
    by_cases q : G x = 0
    · rw [q, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => hB0) x
    · obtain ⟨D, d0, d1, d2⟩ := hden x q
      have : x ∈ Y := Set.mem_iUnion₂.2 ⟨D, Finset.mem_Icc.2 ⟨d0, Nat.le_floor d1⟩, d2⟩
      rw [Set.indicator_of_mem this]
      exact hB x
  have hI : Integrable (Y.indicator fun _ => B) (μf E ι) :=
    (integrable_indicator_iff ym).2 (integrableOn_const yf)
  refine (integral_mono hi hI hle).trans ?_
  rw [integral_indicator_const _ ym, smul_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal (by positivity) hv) hB0
theorem cut {G : (ι → FiniteAdeles₄ E) → ℂ} {M e : ℕ} (hM : 0 < M) {S : Set (ι → FiniteAdeles₄ E)} (hS : IsCompact S) (hG : ∀ x, G x ≠ 0 → x ∈ S)
    {L B : ℝ} (hL : 1 ≤ L) (hB0 : 0 ≤ B) (hB : ∀ x, ‖G x‖ ≤ B)
    (hden : ∀ x, G x ≠ 0 → ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ L ∧ HasFiniteAdelicLevel D x)
    (hinv : ∀ D : ℕ, 0 < D → ∀ u, HasFiniteAdelicLevel D u → ∀ z, IsIntegralAdelicMultiple (D ^ e * M) z → G (u + z) = G u) :
    ∃ (n : ℕ) (b : Fin n → (ι → FiniteAdeles₄ E) → ℂ), (∀ x, G x = ∑ c, b c x) ∧
      (∀ c, FiniteSchwartzBruhat (b c) ∧ ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ L ^ e * M ∧ ∀ u z, IsIntegralAdelicMultiple D z → b c (u + z) = b c u) ∧
      ∑ c, ∫ u, ‖b c u‖ ∂μf E ι ≤ B * (L * L ^ (finrank ℚ E * Fintype.card ι)) := by
  classical
  have hf := fin_cosets (A := {x | G x ≠ 0}) hM hS hG
  set T := hf.toFinset with hTd
  have hT : ∀ x, G x ≠ 0 → pr M x ∈ T := fun x h => hf.mem_toFinset.2 ⟨x, h, rfl⟩
  have key : ∀ t ∈ T, FiniteSchwartzBruhat (bq G M t) ∧ ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ L ^ e * M ∧ ∀ u z, IsIntegralAdelicMultiple D z → bq G M t (u + z) = bq G M t u := by
    intro t ht
    obtain ⟨x₀, h0, rfl⟩ := hf.mem_toFinset.1 ht
    obtain ⟨D, d0, d1, d2⟩ := hden x₀ h0
    have hD : 0 < D ^ e * M := by positivity
    have hi := cosetPiece_add_invariant (e := e) hM d0 d2 hinv
    refine ⟨finiteSchwartzBruhat_bq hD hS hG hi, _, hD, ?_, hi⟩
    push_cast
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) d1 e) (by positivity)
  have conv : ∀ {A : Type} [AddCommMonoid A] (F : ((ι → FiniteAdeles₄ E) ⧸ IntegralMultipleSubgroup E ι M) → A),
      ∑ c : Fin T.card, F (T.equivFin.symm c).1 = ∑ t ∈ T, F t := fun F => by
    rw [Equiv.sum_comp T.equivFin.symm (fun t : T => F t.1)]
    exact Finset.sum_coe_sort T F
  refine ⟨T.card, fun c => bq G M (T.equivFin.symm c).1, fun x => ?_, fun c => key _ (T.equivFin.symm c).2, ?_⟩
  · rw [conv fun t => bq G M t x, sum_cosetPiece hT]
  · rw [conv fun t => ∫ u, ‖bq G M t u‖ ∂μf E ι]
    have hint : ∀ t ∈ T, Integrable (fun u => ‖bq G M t u‖) (μf E ι) := fun t ht =>
      have h := (key t ht).1
      (h.1.continuous.norm).integrable_of_hasCompactSupport h.2.norm
    rw [← integral_finsetSum _ hint]
    simp only [sum_norm_cosetPiece hT]
    have hi : Integrable (fun x => ‖G x‖) (μf E ι) := by
      have := integrable_finsetSum _ hint
      simpa only [sum_norm_cosetPiece hT] using this
    exact int_G hL hB0 hB hden hi
end ExponentialLevelBound
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Module
open RankinSelbergTheory AutomorphicRepresentationsGL
open RankinSelbergTheory.D (FiniteSchwartzBruhat HasFiniteAdelicLevel)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace ExponentialLevelBound
open AdelicUnipotentCoordinates RelativeConstantTerm
variable {N : ℕ} {I I' : Finset ℕ}
section gen
variable {R : Type} [CommRing R]
theorem unipotentCoordMatrix_add (u w : RelativeUnipotentIndex N I I' → R) : sV I I' (u + w) = sV I I' u + sV I I' w := by
  ext a b
  by_cases q : bk I a = bk I b ∧ bk I' a < bk I' b
  · simp only [sV, of_apply, Matrix.add_apply, dif_pos q, Pi.add_apply]
  · simp only [sV, of_apply, Matrix.add_apply, dif_neg q, add_zero]
theorem sV_const_mul (c : R) (u : RelativeUnipotentIndex N I I' → R) : sV I I' (fun p => c * u p) = c • sV I I' u := by
  ext a b
  by_cases q : bk I a = bk I b ∧ bk I' a < bk I' b
  · simp only [sV, of_apply, Matrix.smul_apply, dif_pos q, smul_eq_mul]
  · simp only [sV, of_apply, Matrix.smul_apply, dif_neg q, smul_zero]
theorem unipotentOfCoordinates_zero : unipotentOfCoordinates I I' (0 : RelativeUnipotentIndex N I I' → R) = 1 := by
  apply Units.ext
  rw [unipotentOfCoordinates_val, Units.val_one, add_eq_left]
  ext a b
  by_cases q : bk I a = bk I b ∧ bk I' a < bk I' b
  · simp only [sV, of_apply, dif_pos q, Pi.zero_apply, Matrix.zero_apply]
  · simp only [sV, of_apply, dif_neg q, Matrix.zero_apply]
theorem unipotentOfCoordinates_val_apply (x : RelativeUnipotentIndex N I I' → R) (p : RelativeUnipotentIndex N I I') : (unipotentOfCoordinates I I' x).val p.1.1 p.1.2 = x p := by
  have h := congrFun (cV_unipotentOfCoordinates_sub_one x) p
  have ne : p.1.1 ≠ p.1.2 := fun e => by
    have := p.2.2
    rw [e] at this
    exact lt_irrefl _ this
  simpa [cV, Matrix.sub_apply, Matrix.one_apply_ne ne] using h
theorem unipotentOfCoordinates_add_eq_mul (u z : RelativeUnipotentIndex N I I' → R) : unipotentOfCoordinates I I' (u + z) =
    unipotentOfCoordinates I I' u * unipotentOfCoordinates I I' (cV I I' (iV I' (sV I I' u) * sV I I' z)) := by
  have hs : sA I I' (iV I' (sV I I' u) * sV I I' z) := by
    have e : iV I' (sV I I' u) * sV I I' z = sV I I' z + (iV I' (sV I I' u) - 1) * sV I I' z := by noncomm_ring
    rw [e]
    exact sA_add (relativeNilpotent_coordinateMatrix z) (sA_mul (relativeNilpotent_unipotentInverse_sub_one (relativeNilpotent_coordinateMatrix u)) (relativeNilpotent_coordinateMatrix z))
  apply Units.ext
  rw [Units.val_mul, unipotentOfCoordinates_val, unipotentOfCoordinates_val, unipotentOfCoordinates_val, coordMatrix_unipotentCoords hs, unipotentCoordMatrix_add, mul_add, mul_one, ← mul_assoc, one_add_mul_iV (relativeNilpotent_coordinateMatrix u), one_mul, add_assoc]
end gen
variable {E : Type} [Field E] [NumberField E]
def HasIntegralAdelicEntries (A : Matrix (Fin N) (Fin N) (FiniteAdeles₄ E)) : Prop := ∀ a b, A a b ∈ IntegralFiniteAdeles₃ E
theorem IM_mul {A B : Matrix (Fin N) (Fin N) (FiniteAdeles₄ E)} (hA : HasIntegralAdelicEntries A) (hB : HasIntegralAdelicEntries B) : HasIntegralAdelicEntries (A * B) := fun a b => by
  rw [Matrix.mul_apply]
  exact sum_mem fun c _ => mul_mem (hA a c) (hB c b)
theorem IM_one : HasIntegralAdelicEntries (1 : Matrix (Fin N) (Fin N) (FiniteAdeles₄ E)) := fun a b => by
  by_cases e : a = b
  · subst e; simp
  · simp [Matrix.one_apply_ne e]
theorem IM_pow {A : Matrix (Fin N) (Fin N) (FiniteAdeles₄ E)} (hA : HasIntegralAdelicEntries A) (k : ℕ) : HasIntegralAdelicEntries (A ^ k) := by
  induction k with
  | zero => simpa using IM_one
  | succ k ih => rw [pow_succ]; exact IM_mul ih hA
theorem IM_nsmul {A : Matrix (Fin N) (Fin N) (FiniteAdeles₄ E)} (hA : HasIntegralAdelicEntries A) (m : ℕ) : HasIntegralAdelicEntries (((m : ℕ) : FiniteAdeles₄ E) • A) := fun a b => by
  simpa using mul_mem (natCast_mem _ m) (hA a b)
theorem IM_den {D : ℕ} {A : Matrix (Fin N) (Fin N) (FiniteAdeles₄ E)} (hA : HasIntegralAdelicEntries ((D : FiniteAdeles₄ E) • A)) :
    HasIntegralAdelicEntries (((D ^ I'.card : ℕ) : FiniteAdeles₄ E) • iV I' A) := fun a b => by
  rw [iV, Finset.smul_sum, Matrix.sum_apply]
  refine sum_mem fun k hk => ?_
  have hk' : k ≤ I'.card := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have e : ((D ^ I'.card : ℕ) : FiniteAdeles₄ E) • (-A) ^ k = ((D ^ (I'.card - k) : ℕ) : FiniteAdeles₄ E) • (-((D : FiniteAdeles₄ E) • A)) ^ k := by
    rw [← smul_neg, smul_pow, smul_smul]
    congr 1
    rw [← Nat.cast_pow D k, ← Nat.cast_mul, ← pow_add, Nat.sub_add_cancel hk']
  rw [e]
  refine IM_nsmul (IM_pow (fun a b => ?_) k) _ a b
  simpa using neg_mem (hA a b)
theorem hasIntegralAdelicEntries_coordinateMatrix {u : RelativeUnipotentIndex N I I' → FiniteAdeles₄ E} (h : ∀ p, u p ∈ IntegralFiniteAdeles₃ E) : HasIntegralAdelicEntries (sV I I' u) := fun a b => by
  by_cases q : bk I a = bk I b ∧ bk I' a < bk I' b
  · simpa only [sV, of_apply, dif_pos q] using h _
  · simpa only [sV, of_apply, dif_neg q] using zero_mem _
theorem isIntegralMultiple_coordinates_inv_mul {M D : ℕ} {u z : RelativeUnipotentIndex N I I' → FiniteAdeles₄ E} (hu : HasFiniteAdelicLevel D u) (hz : IsIntegralAdelicMultiple (D ^ I'.card * M) z) :
    IsIntegralAdelicMultiple M (cV I I' (iV I' (sV I I' u) * sV I I' z)) := by
  classical
  choose o ho e using hz
  have e1 : sV I I' z = ((D ^ I'.card * M : ℕ) : FiniteAdeles₄ E) • sV I I' o := by
    rw [← sV_const_mul]; congr 1; funext p; exact e p
  have hA : HasIntegralAdelicEntries ((D : FiniteAdeles₄ E) • sV I I' u) := by
    have : (D : FiniteAdeles₄ E) • sV I I' u = sV I I' fun p => (D : FiniteAdeles₄ E) * u p := (sV_const_mul _ _).symm
    rw [this]
    exact hasIntegralAdelicEntries_coordinateMatrix hu
  have hQ := IM_mul (IM_den (I' := I') hA) (hasIntegralAdelicEntries_coordinateMatrix ho)
  intro p
  refine ⟨_, hQ p.1.1 p.1.2, ?_⟩
  rw [e1, cV]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  ring
theorem exp_bd {C R a m : ℝ} (e : ℕ) (hR : 1 ≤ R) (hm : 1 ≤ m) (h : 2 * e + Real.log m ≤ C) :
    Real.exp (2 * R) ^ e * m ≤ Real.exp (C * R) := by
  have l0 : 0 ≤ Real.log m := Real.log_nonneg hm
  rw [← Real.exp_nat_mul]
  calc _ = Real.exp (e * (2 * R) + Real.log m) := by rw [Real.exp_add, Real.exp_log (by linarith)]
    _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
theorem exp_bd' {C R : ℝ} (d : ℕ) (hR : 1 ≤ R) (h : 2 * (1 + d) ≤ C) :
    Real.exp (2 * R) * Real.exp (2 * R) ^ d ≤ Real.exp (C * R) := by
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by nlinarith)
end ExponentialLevelBound
namespace AdelicUnipotentCoordinates
open RelativeConstantTerm ExponentialLevelBound
theorem fin (K : Type) [Field K] [NumberField K] (N : ℕ) (I I' : Finset ℕ) : FiniteFunctionLevelPieces K N I I' := by
  intro hI J hJ
  obtain ⟨M, m0, hM⟩ := exists_M (E := K) (ι := RelativeUnipotentIndex N I I') (U := (fun u => unipotentOfCoordinates I I' u) ⁻¹' (J : Set (GL (Fin N) (FiniteAdeles₄ K))))
    (hJ.preimage continuous_unipotentOfCoordinates) (by
      show unipotentOfCoordinates I I' (0 : RelativeUnipotentIndex N I I' → FiniteAdeles₄ K) ∈ J
      rw [unipotentOfCoordinates_zero]; exact one_mem _)
  refine ⟨2 * I'.card + Real.log M + 2 * (1 + (finrank ℚ K * Fintype.card (RelativeUnipotentIndex N I I') : ℕ)), ?_⟩
  intro R B f y hR hB0 hinv ⟨Q, hQ, hQs⟩ hBd hlip hy
  have m1 : (1 : ℝ) ≤ M := by exact_mod_cast m0
  have l0 : 0 ≤ Real.log M := Real.log_nonneg m1
  have hz : ∀ x : RelativeUnipotentIndex N I I' → FiniteAdeles₄ K, isBlockDiagonalFor I (y * unipotentOfCoordinates I I' x).val := fun x =>
    FundamentalDomainFolding.blockDiagonal_mul₄ (blockDiagonal_mono₂ hI hy) (blkM_of_mem_NS (unipotentOfCoordinates_mem x))
  have hc : Continuous fun z : GL (Fin N) (FiniteAdeles₄ K) => cV I I' ((y⁻¹ * z).val - 1) :=
    continuous_pi fun p => (((Units.continuous_val.comp (continuous_const.mul continuous_id)).sub
      continuous_const)).matrix_elem _ _
  have hL : (1 : ℝ) ≤ Real.exp (2 * R) := Real.one_le_exp (by linarith)
  obtain ⟨n, b, h1, h2, h3⟩ := cut (G := fun x => f (y * unipotentOfCoordinates I I' x)) (e := I'.card) m0 (hQ.image hc)
    (fun x h => ⟨_, hQs _ (hz x) h, by
      show cV I I' ((y⁻¹ * (y * unipotentOfCoordinates I I' x)).val - 1) = x
      rw [inv_mul_cancel_left, cV_unipotentOfCoordinates_sub_one]⟩) hL hB0 (fun x => hBd _ (hz x))
    (fun x h => by
      obtain ⟨a1, a2⟩ := hlip _ (hz x) h
      rw [lip_eq] at a1
      rw [lip_eq'] at a2
      have c := c0_nonneg (E := K) (N := N)
      have a3 := finiteLogNorm_le_mul_unipotent hy (unipotentOfCoordinates_mem x)
      obtain ⟨D, d0, d1, d2⟩ := den_mul y (y * unipotentOfCoordinates I I' x)
      refine ⟨D, d0, d1.trans (Real.exp_le_exp.2 (by linarith)), fun p => ?_⟩
      have := d2 p.1.1 p.1.2
      rwa [inv_mul_cancel_left, unipotentOfCoordinates_val_apply] at this)
    (fun D d0 u hu z hz' => by
      show f (y * unipotentOfCoordinates I I' (u + z)) = f (y * unipotentOfCoordinates I I' u)
      rw [unipotentOfCoordinates_add_eq_mul, ← mul_assoc]
      exact hinv _ (hM _ (isIntegralMultiple_coordinates_inv_mul hu hz')) (blkM_of_mem_NS (unipotentOfCoordinates_mem _)) _ (hz u))
  refine ⟨n, b, h1, fun c => ⟨(h2 c).1, ?_⟩, h3.trans (mul_le_mul_of_nonneg_left ?_ hB0)⟩
  · obtain ⟨D, d0, d1, d2⟩ := (h2 c).2
    exact ⟨D, d0, d1.trans (exp_bd (a := 0) _ hR m1 (by
      have : (0 : ℝ) ≤ (finrank ℚ K * Fintype.card (RelativeUnipotentIndex N I I') : ℕ) := Nat.cast_nonneg _
      linarith)), d2⟩
  · exact exp_bd' _ hR (by
      have : (0 : ℝ) ≤ I'.card := Nat.cast_nonneg _
      linarith)
end AdelicUnipotentCoordinates
end C
end TwistedTraceFormula
end
end
section
open Matrix NumberField
open AutomorphicRepresentationsGL (FiniteAdeles₄ IntegralFiniteAdeles₃ ev mem_integralFiniteAdeles)
open AutomorphicRepresentationsGL.Loc (cp Kf)
open AdelicSymplecticBasics (Pl Fv toV)
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace CyclicBaseChange.E
namespace RowColumnOrbits
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
open TwistedTraceFormula.C.ExponentialLevelBound in
theorem ex_int (D : ℕ) (hD : 0 < D) (x : FiniteAdeles₄ K) (hx : x ∈ IntegralFiniteAdeles₃ K) : ∃ (o : 𝓞 K), ∃ u ∈ IntegralFiniteAdeles₃ K, x = algebraMap K (FiniteAdeles₄ K) (o : K) + (D : FiniteAdeles₄ K) * u := by
  have hE : (D : K) ≠ 0 := Nat.cast_ne_zero.2 hD.ne'
  have e1 : (D : FiniteAdeles₄ K) * algebraMap K (FiniteAdeles₄ K) ((D : K)⁻¹) = 1 := by
    rw [← map_natCast (algebraMap K (FiniteAdeles₄ K)) D, ← map_mul, mul_inv_cancel₀ hE, map_one]
  obtain ⟨q, hq⟩ := LocalHarmonicAnalysis.StrongMultiplicityOne₂.ex_f (algebraMap K (FiniteAdeles₄ K) ((D : K)⁻¹) * x)
  have h1 : algebraMap K (FiniteAdeles₄ K) q - algebraMap K (FiniteAdeles₄ K) ((D : K)⁻¹) * x ∈ IntegralFiniteAdeles₃ K := fun v => by
    simpa [AutomorphicRepresentationsGL.ev_alg] using hq v
  have h2 : algebraMap K (FiniteAdeles₄ K) ((D : K) * q) ∈ IntegralFiniteAdeles₃ K := by
    have : algebraMap K (FiniteAdeles₄ K) ((D : K) * q) = (D : FiniteAdeles₄ K) * (algebraMap K (FiniteAdeles₄ K) q - algebraMap K (FiniteAdeles₄ K) ((D : K)⁻¹) * x) + x := by
      rw [map_mul, map_natCast, mul_sub, ← mul_assoc, e1]; ring
    rw [this]
    exact add_mem (mul_mem (natCast_mem _ _) h1) hx
  obtain ⟨o, ho⟩ := int_of_O h2
  refine ⟨o, _, neg_mem h1, ?_⟩
  rw [ho, map_mul, map_natCast, mul_neg, mul_sub, ← mul_assoc (D : FiniteAdeles₄ K), e1]
  ring
theorem Kf_of {g : GL (Fin n) (FiniteAdeles₄ K)} (h : ∀ i j, g.val i j ∈ IntegralFiniteAdeles₃ K) (h' : ∀ i j, (g⁻¹).val i j ∈ IntegralFiniteAdeles₃ K) : g ∈ Kf K (Fin n) :=
  AutomorphicRepresentationsGL.Loc.mem_Kf.2 fun v => SymplecticTransfer.mem_integralGLSubgroup.2 ⟨fun i j => mem_integralFiniteAdeles.1 (h i j) v, fun i j => by
    rw [← map_inv]; exact mem_integralFiniteAdeles.1 (h' i j) v⟩
theorem mul_O {M N : Matrix (Fin n) (Fin n) (FiniteAdeles₄ K)} (h : ∀ i j, M i j ∈ IntegralFiniteAdeles₃ K) (h' : ∀ i j, N i j ∈ IntegralFiniteAdeles₃ K) (i j) : (M * N) i j ∈ IntegralFiniteAdeles₃ K :=
  Subring.sum_mem _ fun k _ => mul_mem (h i k) (h' k j)
theorem one_O (i j : Fin n) : (1 : Matrix (Fin n) (Fin n) (FiniteAdeles₄ K)) i j ∈ IntegralFiniteAdeles₃ K := by
  rw [one_apply]; split_ifs
  · exact one_mem _
  · exact zero_mem _
open TwistedTraceFormula.C.ExponentialLevelBound in
theorem cover (K : Type) [Field K] [NumberField K] (n a d : ℕ) (ha : 0 < a) (hd : 0 < d) : ∃ R : Finset (GL (Fin n) (FiniteAdeles₄ K)),
    R.card ≤ ((a * d) ^ Module.finrank ℚ K) ^ (n * n) ∧ ∀ z : GL (Fin n) (FiniteAdeles₄ K), (∀ i j, (a : FiniteAdeles₄ K) * z.val i j ∈ IntegralFiniteAdeles₃ K) →
      (∀ i j, (d : FiniteAdeles₄ K) * (z⁻¹).val i j ∈ IntegralFiniteAdeles₃ K) → ∃ t ∈ R, t⁻¹ * z ∈ Kf K (Fin n) := by
  set D := a * d with hDd
  have hD : 0 < D := Nat.mul_pos ha hd
  have hne : (D : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.2 hD.ne'
  have hI : Ideal.span {(D : 𝓞 K)} ≠ ⊥ := by simpa using hne
  let Q := 𝓞 K ⧸ Ideal.span {(D : 𝓞 K)}
  have : Finite Q := Ideal.finiteQuotientOfFreeOfNeBot _ hI
  let _ : Fintype Q := Fintype.ofFinite Q
  have hcard : Fintype.card Q = D ^ Module.finrank ℚ K := by rw [← Nat.card_eq_fintype_card]; exact card_quot D hD
  let cl' : FiniteAdeles₄ K → Q := fun x => if h : x ∈ IntegralFiniteAdeles₃ K then Ideal.Quotient.mk _ (ex_int D hD x h).choose else 0
  have hcl : ∀ x y, x ∈ IntegralFiniteAdeles₃ K → y ∈ IntegralFiniteAdeles₃ K → cl' x = cl' y → ∃ u ∈ IntegralFiniteAdeles₃ K, x = y + (D : FiniteAdeles₄ K) * u := by
    intro x y hx hy e
    simp only [cl', dif_pos hx, dif_pos hy] at e
    obtain ⟨u, hu, eu⟩ := (ex_int D hD x hx).choose_spec
    obtain ⟨u', hu', eu'⟩ := (ex_int D hD y hy).choose_spec
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 ((Ideal.Quotient.eq).1 e)
    set o := (ex_int D hD x hx).choose
    set o' := (ex_int D hD y hy).choose
    refine ⟨algebraMap K (FiniteAdeles₄ K) (t : K) + u - u', sub_mem (add_mem (TwistedTraceFormula.C.ExponentialLevelBound.alg_O t) hu) hu', ?_⟩
    have e2 : algebraMap K (FiniteAdeles₄ K) (o : K) = algebraMap K (FiniteAdeles₄ K) (o' : K) + (D : FiniteAdeles₄ K) * algebraMap K (FiniteAdeles₄ K) (t : K) := by
      have h3 : (o : K) = o' + D * t := by
        have := congrArg (fun w : 𝓞 K => (w : K)) ht
        simp only [map_sub, map_mul, map_natCast] at this
        linear_combination -this
      rw [h3, map_add, map_mul, map_natCast]
    rw [eu, eu', e2]; ring
  let c : GL (Fin n) (FiniteAdeles₄ K) → Fin n → Fin n → Q := fun z i j => cl' ((a : FiniteAdeles₄ K) * z.val i j)
  let T : GL (Fin n) (FiniteAdeles₄ K) → Prop := fun z => (∀ i j, (a : FiniteAdeles₄ K) * z.val i j ∈ IntegralFiniteAdeles₃ K) ∧ ∀ i j, (d : FiniteAdeles₄ K) * (z⁻¹).val i j ∈ IntegralFiniteAdeles₃ K
  let r : (Fin n → Fin n → Q) → GL (Fin n) (FiniteAdeles₄ K) := fun κ => if h : ∃ z, T z ∧ c z = κ then h.choose else 1
  refine ⟨Finset.univ.image r, ?_, fun z h1 h2 => ?_⟩
  · refine Finset.card_image_le.trans (le_of_eq ?_)
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, hcard, pow_mul]
  have hex : ∃ z', T z' ∧ c z' = c z := ⟨z, ⟨h1, h2⟩, rfl⟩
  have ht : r (c z) = hex.choose := dif_pos hex
  obtain ⟨⟨t1, t2⟩, tc⟩ := hex.choose_spec
  rw [← ht] at t1 t2 tc
  set t := r (c z)
  have ent : ∀ i j, ∃ u ∈ IntegralFiniteAdeles₃ K, (a : FiniteAdeles₄ K) * z.val i j = (a : FiniteAdeles₄ K) * t.val i j + (D : FiniteAdeles₄ K) * u := fun i j =>
    hcl _ _ (h1 i j) (t1 i j) (congrFun (congrFun tc i) j).symm
  choose U hU eU using ent
  have hK : (a : K) ≠ 0 := Nat.cast_ne_zero.2 ha.ne'
  have ai : algebraMap K (FiniteAdeles₄ K) ((a : K)⁻¹) * (a : FiniteAdeles₄ K) = 1 := by
    rw [← map_natCast (algebraMap K (FiniteAdeles₄ K)) a, ← map_mul, inv_mul_cancel₀ hK, map_one]
  have hz : z.val = t.val + (d : FiniteAdeles₄ K) • (of U) := by
    refine Matrix.ext fun i j => ?_
    have := congrArg (fun w => algebraMap K (FiniteAdeles₄ K) ((a : K)⁻¹) * w) (eU i j)
    simp only [hDd, Nat.cast_mul, mul_add, ← mul_assoc, ai, one_mul] at this
    simpa using this
  have ht' : t.val = z.val - (d : FiniteAdeles₄ K) • (of U) := by rw [hz]; abel
  have g1 : (t⁻¹ * z).val = 1 + ((d : FiniteAdeles₄ K) • (t⁻¹).val) * of U := by
    rw [Units.val_mul, hz, Matrix.mul_add, inv_val, Matrix.smul_mul, Matrix.mul_smul]
  have g2 : ((t⁻¹ * z)⁻¹).val = 1 - ((d : FiniteAdeles₄ K) • (z⁻¹).val) * of U := by
    rw [_root_.mul_inv_rev, inv_inv, Units.val_mul, ht', Matrix.mul_sub, inv_val, Matrix.smul_mul, Matrix.mul_smul]
  refine ⟨t, Finset.mem_image_of_mem r (Finset.mem_univ _), Kf_of (fun i j => ?_) fun i j => ?_⟩
  · rw [g1]; exact add_mem (one_O i j) (mul_O (fun i j => t2 i j) hU i j)
  · rw [g2]; exact sub_mem (one_O i j) (mul_O (fun i j => h2 i j) hU i j)
end RowColumnOrbits
end CyclicBaseChange.E
end
end
