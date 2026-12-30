import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.PolygonsAlongFlow
import Gln.Functoriality.SmallRank.Lattices.AdelicLatticeDegree.Compactness
open NumberField Matrix Module Filter Topology
open scoped Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
namespace FundamentalDomainFolding
open UnitaryLift (stU)
variable {N : ℕ} {E : Type} [Field E] {I : Finset ℕ}
theorem mem_std {j : ℕ} {v : Fin N → E} : v ∈ standardFlagSubspace E N j ↔ ∀ a : Fin N, j ≤ a → v a = 0 := by
  constructor
  · intro h a ha
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b, hb, rfl⟩ := hx
      have : a ≠ b := fun e => by subst e; exact absurd hb (not_lt.2 ha)
      simp [Pi.single_apply, this]
    | zero => rfl
    | add x y _ _ hx hy => simp [hx, hy]
    | smul c x _ hx => simp [hx]
  · intro h
    rw [pi_eq_sum_univ' v]
    refine Submodule.sum_mem _ fun a _ => ?_
    by_cases ha : j ≤ a
    · simp [h a ha]
    · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, not_le.1 ha, ?_⟩)
      ext b; simp [Pi.single_apply, eq_comm]
theorem bk_lt_bk_of_mem {b a : Fin N} {j : ℕ} (hj : j ∈ I) (h1 : (b : ℕ) < j) (h2 : j ≤ a) : bk I b < bk I a := by
  refine Finset.card_lt_card ⟨fun i hi => ?_, fun hs => ?_⟩
  · simp only [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, by omega⟩
  · have : j ∈ I.filter (· ≤ (a : ℕ)) := by simp [hj, h2]
    have := hs this
    simp only [Finset.mem_filter] at this
    omega
theorem exists_break {a b : Fin N} (h : bk I b < bk I a) : ∃ j ∈ I, (b : ℕ) < j ∧ j ≤ (a : ℕ) := by
  obtain ⟨j, h1, h2⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  simp only [Finset.mem_filter, not_and, not_le] at h1 h2
  exact ⟨j, h1.1, h2 h1.1, h1.2⟩
theorem std_stable {γ : GL (Fin N) E} (h : isBlockUpperTriangularFor I γ.val) {j : ℕ} (hj : j ∈ I) {v : Fin N → E} (hv : v ∈ standardFlagSubspace E N j) :
    Matrix.toLin' γ.val v ∈ standardFlagSubspace E N j := by
  refine mem_std.2 fun a ha => ?_
  rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases hb : j ≤ b
  · simp [mem_std.1 hv b hb]
  · simp [h a b (bk_lt_bk_of_mem hj (not_le.1 hb) ha)]
theorem map_std {γ : GL (Fin N) E} (h : isBlockUpperTriangularFor I γ.val) {j : ℕ} (hj : j ∈ I) :
    (standardFlagSubspace E N j).map (Matrix.toLin' γ.val) = standardFlagSubspace E N j := by
  refine le_antisymm ?_ fun v hv => ?_
  · rintro _ ⟨v, hv, rfl⟩
    exact std_stable h hj hv
  · refine ⟨Matrix.toLin' (γ⁻¹).val v, std_stable (blockTriangular_inv h) hj hv, ?_⟩
    show Matrix.toLin' γ.val (Matrix.toLin' (γ⁻¹).val v) = v
    rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul]
    simp
theorem blockTriangular_of_stabilises_standard {γ : GL (Fin N) E} {I' : Finset ℕ}
    (h : ∀ j ∈ I', ∀ v ∈ standardFlagSubspace E N j, Matrix.toLin' γ.val v ∈ standardFlagSubspace E N j) : isBlockUpperTriangularFor I' γ.val := fun a b hab => by
  obtain ⟨j, hj, h1, h2⟩ := exists_break hab
  have hb : (Pi.single b 1 : Fin N → E) ∈ standardFlagSubspace E N j := mem_std.2 fun c hc => by
    have : c ≠ b := fun e => by subst e; omega
    simp [Pi.single_apply, this]
  have := mem_std.1 (h j hj _ hb) a h2
  simpa [Matrix.toLin'_apply, Matrix.mulVec_single_one, Matrix.col] using this
variable [NumberField E] [IsCMField E]
theorem p_rat (h1 : DegreeInvariance) {h2 : DegreeSupermodularNorthcott} (γ : GL (Fin N) E) (x : AdelicGeneralLinear E N) {k : ℕ} (hk : k ≤ N) :
    (adelicDegreeFunction h2 (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ γ * x)).p k = (adelicDegreeFunction h2 x).p k := by
  have hn : Near (adelicDegreeFunction h2 x) (adelicDegreeFunction h2 (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ γ * x)) 0 (AntidiagonalForm.glE γ) := fun W => by
    constructor
    · have := (h1 E N x).2.1 γ W
      show deg x W - _ ≤ deg (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ γ * x) (W.map (Matrix.toLin' γ.val))
      rw [this]; simp
    · have := (h1 E N x).2.1 γ (W.map (AntidiagonalForm.glE γ).symm.toLinearMap)
      have e : (W.map (AntidiagonalForm.glE γ).symm.toLinearMap).map (Matrix.toLin' γ.val) = W := by
        have : (Matrix.toLin' γ.val) = (AntidiagonalForm.glE γ).toLinearMap := rfl
        rw [this, ← Submodule.map_comp]
        simp
      rw [e] at this
      show deg (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ γ * x) W - _ ≤ deg x (W.map (AntidiagonalForm.glE γ).symm.toLinearMap)
      rw [this]; simp
  have := ((hn3 E _ (adelicDegreeFunction h2 x) (adelicDegreeFunction h2 (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ γ * x))).2 0 _ le_rfl hn).1 k (by simpa using hk)
  simpa [sub_eq_zero] using this
theorem degreeFunction_twoPowScalar_mul {h2 : DegreeSupermodularNorthcott} (z : ℤ) (x : AdelicGeneralLinear E N) : adelicDegreeFunction h2 (sc2 E z * x) = AntidiagonalForm.shF (adelicDegreeFunction h2 x) (-(z * AntidiagonalForm.dK E)) :=
  degreeFunction_ext_apply fun W => by
    show deg (sc2 E z * x) W = deg x W - _ * _
    rw [AntidiagonalForm.deg_sc]; ring
theorem p_sc {h2 : DegreeSupermodularNorthcott} (z : ℤ) (x : AdelicGeneralLinear E N) {k : ℕ} (hk : k ≤ N) :
    (adelicDegreeFunction h2 (sc2 E z * x)).p k = (adelicDegreeFunction h2 x).p k + k * (z * AntidiagonalForm.dK E) := by
  rw [degreeFunction_twoPowScalar_mul, AntidiagonalForm.shiftDegree_polygon _ _ (by simpa using hk)]; ring
theorem gap_rat (h1 : DegreeInvariance) {h2 : DegreeSupermodularNorthcott} (γ : GL (Fin N) E) (x : AdelicGeneralLinear E N) {k : ℕ} (hk : k + 1 ≤ N) :
    (adelicDegreeFunction h2 (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ γ * x)).gap k = (adelicDegreeFunction h2 x).gap k := by
  unfold DegF.gap
  rw [p_rat h1 γ x (by omega), p_rat h1 γ x (by omega), p_rat h1 γ x hk]
theorem gap_sc {h2 : DegreeSupermodularNorthcott} (z : ℤ) (x : AdelicGeneralLinear E N) {k : ℕ} (k1 : 1 ≤ k) (hk : k < N) :
    (adelicDegreeFunction h2 (sc2 E z * x)).gap k = (adelicDegreeFunction h2 x).gap k := by
  rw [degreeFunction_twoPowScalar_mul, AntidiagonalForm.shiftDegree_gap _ _ k1 (by simpa using hk)]
theorem top_rat (h1 : DegreeInvariance) (γ : GL (Fin N) E) (x : AdelicGeneralLinear E N) : deg (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ γ * x) ⊤ = deg x ⊤ := by
  have := (h1 E N x).2.1 γ ⊤
  rwa [map_top'] at this
theorem pol_rat (h1 : DegreeInvariance) {h2 : DegreeSupermodularNorthcott} (γ : GL (Fin N) E) (x : AdelicGeneralLinear E N) {k : ℕ} (hk : k ≤ N) :
    pol h2 (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ γ * x) k = pol h2 x k := by
  unfold pol; rw [p_rat h1 γ x hk, top_rat h1]
theorem pol_sc {h2 : DegreeSupermodularNorthcott} (z : ℤ) (x : AdelicGeneralLinear E N) {k : ℕ} (hk : k ≤ N) : pol h2 (sc2 E z * x) k = pol h2 x k := by
  unfold pol
  rw [p_sc z x hk, AntidiagonalForm.deg_sc, finrank_top, finrank_fin_fun]
  by_cases hN : (N : ℝ) = 0
  · have : N = 0 := by exact_mod_cast hN
    subst this
    have : k = 0 := by omega
    subst this
    simp
  · field_simp; ring
theorem qv_ratG_mul (h1 : DegreeInvariance) {h2 : DegreeSupermodularNorthcott} (γ : GL (Fin N) E) (x : AdelicGeneralLinear E N) : halfPolygonVector h2 (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ γ * x) = halfPolygonVector h2 x := by
  funext i
  have := i.2
  unfold halfPolygonVector; rw [pol_rat h1 γ x (by omega), pol_rat h1 γ x (by omega)]
theorem qv_sc2_mul {h2 : DegreeSupermodularNorthcott} (z : ℤ) (x : AdelicGeneralLinear E N) : halfPolygonVector h2 (sc2 E z * x) = halfPolygonVector h2 x := by
  funext i
  have := i.2
  unfold halfPolygonVector; rw [pol_sc z x (by omega), pol_sc z x (by omega)]
theorem standardIndicator_rational_mul (h1 : DegreeInvariance) {h2 : DegreeSupermodularNorthcott} {γ : GL (Fin N) E} (h : isBlockUpperTriangularFor I γ.val) (hI : ∀ j ∈ I, j ≤ N) (x : AdelicGeneralLinear E N) :
    standardFlagPolygonIndicator h2 I (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ γ * x) = standardFlagPolygonIndicator h2 I x := by
  classical
  unfold standardFlagPolygonIndicator
  congr 1
  refine propext (forall₂_congr fun j hj => ?_)
  have := (h1 E N x).2.1 γ (standardFlagSubspace E N j)
  rw [map_std h hj] at this
  rw [this, p_rat h1 γ x (hI j hj)]
theorem standardIndicator_twoPowScalar_mul {h2 : DegreeSupermodularNorthcott} (z : ℤ) (hI : ∀ j ∈ I, j ≤ N) (x : AdelicGeneralLinear E N) : standardFlagPolygonIndicator h2 I (sc2 E z * x) = standardFlagPolygonIndicator h2 I x := by
  classical
  unfold standardFlagPolygonIndicator
  congr 1
  refine propext (forall₂_congr fun j hj => ?_)
  rw [AntidiagonalForm.deg_sc, p_sc z x (hI j hj), Ch.rk_std (hI j hj)]
  constructor <;> intro h <;> linarith
theorem ker_rat (hI : IsThetaStableBreakSet N I) {γ : GL (Fin N) E} (hγ : γ ∈ RationalLevi E I) (h : AdelicGeneralLinear E N → ℂ) (m : AdelicGeneralLinear E N) :
    leviTwistedKernel I h (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ γ * m) = leviTwistedKernel I h m := by
  have hs := revStarInv_mem_rationalLevi hI hγ
  let f : ↥(RationalLevi E (N := N) I) → ↥(RationalLevi E (N := N) I) := fun δ => ⟨(stU γ)⁻¹ * δ.1 * γ, mul_mem (mul_mem (inv_mem hs) δ.2) hγ⟩
  let g : ↥(RationalLevi E (N := N) I) → ↥(RationalLevi E (N := N) I) := fun δ => ⟨stU γ * δ.1 * γ⁻¹, mul_mem (mul_mem hs δ.2) (inv_mem hγ)⟩
  let e : ↥(RationalLevi E (N := N) I) ≃ ↥(RationalLevi E (N := N) I) := ⟨f, g, fun δ => Subtype.ext (by simp [f, g, mul_assoc]),
    fun δ => Subtype.ext (by simp [f, g, mul_assoc])⟩
  rw [leviKernel_eq_tsum, leviKernel_eq_tsum, ← (e.prodCongr (Equiv.refl ℤ)).tsum_eq (fun p => h (yy m p))]
  refine tsum_congr fun p => congrArg h ?_
  show (thJ (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ γ * m))⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ p.1.1 * sc2 E p.2 * (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ γ * m) =
    (thJ m)⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ ((stU γ)⁻¹ * p.1.1 * γ) * sc2 E p.2 * m
  rw [adelicInvolution_mul, adelicInvolution_rational, map_mul, map_mul, map_inv, _root_.mul_inv_rev]
  have c := twoPowScalar_mul_comm (N := N) (E := E) p.2 (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ γ)
  simp only [mul_assoc]
  rw [← mul_assoc (sc2 E p.2), c]
  simp only [mul_assoc]
theorem twoPowScalar_inv (z : ℤ) : (sc2 E (N := N) (-z))⁻¹ = sc2 E z := by
  apply inv_eq_of_mul_eq_one_right
  rw [← twoPowScalar_add]
  simp [twoPowScalar_zero]
theorem ker_sc (z : ℤ) (h : AdelicGeneralLinear E N → ℂ) (m : AdelicGeneralLinear E N) : leviTwistedKernel I h (sc2 E z * m) = leviTwistedKernel I h m := by
  rw [leviKernel_eq_tsum, leviKernel_eq_tsum, ← ((Equiv.refl ↥(RationalLevi E (N := N) I)).prodCongr (Equiv.addRight (2 * z))).tsum_eq (fun p => h (yy m p))]
  refine tsum_congr fun p => congrArg h ?_
  show (thJ (sc2 E z * m))⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ p.1.1 * sc2 E p.2 * (sc2 E z * m) =
    (thJ m)⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ p.1.1 * sc2 E (p.2 + 2 * z) * m
  rw [adelicInvolution_mul, adelicInvolution_twoPowScalar, _root_.mul_inv_rev, twoPowScalar_inv, show p.2 + 2 * z = z + p.2 + z by ring, twoPowScalar_add, twoPowScalar_add]
  have c := twoPowScalar_mul_comm (N := N) (E := E) z (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ p.1.1)
  simp only [mul_assoc]
  rw [← mul_assoc (sc2 E z), c]
  simp only [mul_assoc]
end FundamentalDomainFolding
end C
end TwistedTraceFormula
