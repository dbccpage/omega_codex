import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Newforms.IrreducibleTranslates

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Polynomial

noncomputable section
namespace GeneralLinearForms.Newforms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.WhittakerRays GeneralLinearForms.Main.Top GeneralLinearForms.Proofs₂
open GeneralLinearForms.GodementJacquet (Mx TsF)
open GeneralLinearForms.LocalZetaFunction (restrictToDetValuation TA ConjTransposeFourierTransform IsSimpleVector HasLevelAlong aJ LevelPartOfTranslateSpan)
open GeneralLinearForms.LocalLevelBound (IsFixedByLastRowCongruence Row IR TruncatedCornerCharacter)
open GeneralLinearForms.SpinorDefinitions (kv od TranslatedInnerProduct)
open GeneralLinearForms.ConverseTheoremPreliminaries (IsTrivialOffPlaces)
open GeneralLinearForms.Proofs₂.LocalIntertwiningAdjoint (localMeasureActionLinear localMeasureActionLinear_apply aJ_cv_eq_aJ_aJ aJ_single_eq_mul)

namespace Gauss
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m : ℕ} {F : CuspEigenformOfRank k m} {v : Pl k} {L : Loc F v}
open GeneralLinearForms.Proofs₂.LocalLevelDrop (mul_le)
open GeneralLinearForms.Proofs₂.LocalLevelTopDegree (dd diagonalTranslateEntry_ne_zero DD det_DD)

variable (L) in
def Ψ (x : Mx (m + 1) (kv v)) : ℂ := if ‖x‖ ≤ 1 then psi (ev v (1 * L.δ.val * x (Fin.last m) (Fin.last m) / L.ϖ.val ^ L.a.toNat)) else 0

theorem nm (x : Mx (m + 1) (kv v)) : ‖x‖ ≤ 1 ↔ ∀ a b, ‖x a b‖ ≤ 1 := by simp only [pi_norm_le_iff_of_nonneg zero_le_one]

theorem g_eq (l : ℕ) : L.g₀ l = DD (pow_ne_zero l L.ϖ.ne_zero) L.δ.ne_zero := by
  unfold Loc.g₀ DD
  congr 1; funext i; ext
  simp only [Units.val_mk0, dd]
  split_ifs <;> simp

theorem Ψ_eq : Ψ L = fun x => TruncatedCornerCharacter v (L.ϖ.val ^ L.a.toNat) ‖L.δ.val‖ (of.symm (of x * (L.g₀ L.a.toNat)⁻¹⁻¹.val)) := by
  funext x
  have e1 : ∀ a b, (of.symm (of x * (L.g₀ L.a.toNat)⁻¹⁻¹.val)) a b = x a b * dd (L.ϖ.val ^ L.a.toNat) L.δ.val b := fun a b => by
    rw [inv_inv, g_eq]; exact mul_diagonal (dd _ _) (of x) a b
  unfold Ψ TruncatedCornerCharacter
  simp only [e1]
  refine if_congr ?_ (by rw [dd, ite_eq_left rfl]; congr 2; ring) rfl
  rw [nm]
  refine forall₂_congr fun a b => ?_
  rw [norm_mul, ← mul_le_iff_le_one_left (norm_pos_iff.2 (diagonalTranslateEntry_ne_zero (pow_ne_zero L.a.toNat L.ϖ.ne_zero) L.δ.ne_zero b))]
  unfold dd; split_ifs <;> simp

theorem order_eq_of_norm_eq₂ {x : kv v} {j : ℤ} (h : ‖x‖ = q v ^ (-j)) : od x = j := by
  rw [od, (((adelic_analysis_basis_statement k).nrm v x).2.1 j).2 h]; simp

theorem order_det_baseElement_inv (B : L.Base) (l : ℕ) : od (L.g₀ l)⁻¹.val.det = l + (m + 1) * L.d := by
  refine order_eq_of_norm_eq₂ ?_
  rw [Matrix.coe_units_inv, det_nonsing_inv, Ring.inverse_eq_inv', g_eq, det_DD, norm_inv, norm_div, B.pow, norm_pow, L.dif.1, _root_.zpow_neg, div_inv_eq_mul, ← pow_mul, ← pow_add]
  norm_cast; congr 2; ring

theorem Ψ_left {κ : GL (Fin (m + 1)) (kv v)} (h : κ ∈ KO v (m + 1)) (hr : Row v (L.ϖ.val ^ L.a.toNat) κ.val) (x) : Ψ L (of.symm (κ.val * of x)) = Ψ L x := by
  have Bs := adelic_analysis_basis_statement k
  have I : ∀ κ ∈ KO v (m + 1), ∀ x : Mx (m + 1) (kv v), ‖x‖ ≤ 1 → ‖of.symm (κ.val * of x)‖ ≤ 1 := fun κ h x hx => (nm _).2 fun a b => by
    simpa using mul_le Bs κ.val (of x) a b zero_le_one zero_le_one (fun i => (((adelicAnalysis_aux_three_holds k _).ko v κ).1 h a i).1) fun i => (nm x).1 hx i b
  unfold Ψ
  by_cases hx : ‖x‖ ≤ 1
  · rw [ite_eq_left hx, ite_eq_left (I κ h x hx)]
    have := mul_le Bs (κ.val - 1) (of x) (Fin.last m) (Fin.last m) (norm_nonneg (L.ϖ.val ^ L.a.toNat)) zero_le_one
      (fun i => by simpa only [Matrix.sub_apply, one_apply, eq_comm] using hr i) fun i => (nm x).1 hx i _
    have e := L.dif.2.one (L.δ.val * ((κ.val - 1) * of x) (Fin.last m) (Fin.last m) / L.ϖ.val ^ L.a.toNat) (by
      rw [norm_div, norm_mul, div_le_iff₀ (norm_pos_iff.2 (pow_ne_zero _ L.ϖ.ne_zero))]
      exact mul_le_mul_of_nonneg_left (by rwa [mul_one] at this) (norm_nonneg _))
    have e' := L.dif.2.add (1 * L.δ.val * x (Fin.last m) (Fin.last m) / L.ϖ.val ^ L.a.toNat) (L.δ.val * ((κ.val - 1) * of x) (Fin.last m) (Fin.last m) / L.ϖ.val ^ L.a.toNat)
    beta_reduce at e e'
    rw [e, mul_one] at e'
    rw [← e', Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, of_apply, of_symm_apply]
    congr 2; ring
  · rw [ite_eq_right hx, ite_eq_right fun h' => hx ?_]
    have := I _ ((KO v _).inv_mem h) _ h'
    rwa [Equiv.apply_symm_apply, ← mul_assoc, Units.inv_mul, one_mul] at this

theorem T_fix (B : L.Base) (O : L.Ops) (θ) : Fix v L.a.toNat (L.T (Ψ L) 0 θ) := (B.fix _ _).2 fun κ h hr g => by
  obtain ⟨H, hH⟩ := B.grp L.a.toNat
  have hi := (hH _).1 (H.inv_mem ((hH κ).2 ⟨h, hr⟩))
  have n1 : ‖κ.val.det‖ = q v ^ (-(0 : ℤ)) := (((adelic_analysis_basis_statement k).nrm v _).2.1 0).1 ((LocalLevelTopDegree.mem_integralGL_iff_det_and_norm_le adelic_analysis_basis_statement adelicAnalysis_aux_three_holds κ).1 h).1
  have := (O.move (Ψ L) θ 0 κ).1
  rw [funext (Ψ_left hi.1 hi.2), order_eq_of_norm_eq₂ n1, n1] at this
  simpa [R] using (congrFun this g).symm

theorem const (B : L.Base) (O : L.Ops) {Φ θ φ} (hΦ : Φ ∈ TsF (kv v) (m + 1)) (hi : ∀ x, Φ x ≠ 0 → ‖x‖ ≤ 1) (hθ : F.V θ) (hφ : F.V φ) {c : ℂ}
    (h : ∀ X ≠ (0 : ℂ), TranslatedInnerProduct (L.Y Φ X θ) φ 1 = c) : TranslatedInnerProduct (L.T Φ 0 θ) φ 1 = c := by
  obtain ⟨P, hP⟩ := B.inner
  have V : ∀ X, F.V (L.Y Φ X θ) := fun X => ((B.local_span_stable θ hθ).2 _ (O.linY _ hΦ _ hΦ θ θ X 0 hθ hθ).1).1
  have N : ∀ r < (0 : ℤ), LocalZetaFunction.LocalMatrixIntegral L.μ (finitePlaceEmbedding v) (restrictToDetValuation r Φ) θ = 0 := fun r hr => O.neg Φ r θ hi hr
  have Y0 : L.Y Φ 0 θ = L.T Φ 0 θ := by
    rw [Loc.Y, finsum_eq_single _ 0 fun r hr => by rw [mul_zero, _root_.zero_zpow r hr, zero_smul], zpow_zero, one_smul, TA, Finset.sum_eq_single 0]
    · simp [Polynomial.coeff_zero_eq_eval_zero, PoleOrderIdentity.eulerPolynomial_eval_zero, LocalZetaFunction.qe, Loc.T]
    · intro i _ h0; rw [N _ (by omega), smul_zero]
    · simp
  have fin := eventually_cofinite.1 (O.fin Φ hΦ θ hθ)
  have ct : Continuous fun X => P (L.Y Φ X θ) φ := by
    have e : ∀ X, L.Y Φ X θ = ∑ r ∈ fin.toFinset, ((√(q v) : ℂ) ^ (m + 2) * X) ^ r • TA v L.μ L.β Φ r θ := fun X =>
      finsum_eq_sum_of_support_subset _ fun r hr => by simpa using right_ne_zero_of_smul hr
    simp only [e, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    refine continuous_finsetSum _ fun r hr => ?_
    lift r to ℕ using not_lt.1 fun h0 => fin.mem_toFinset.1 hr (Finset.sum_eq_zero fun i _ => by rw [N _ (by omega), smul_zero])
    simp only [zpow_natCast]
    fun_prop
  have := congrFun (ct.ext_on (dense_compl_singleton 0) (continuous_const (y := c)) fun X hX => (hP _ _ (V X) hφ).trans (h X hX)) 0
  rwa [hP _ _ (V 0) hφ, Y0] at this

end Gauss
open Gauss in
theorem s_gauss (hb : St_base) (ho : St_ops) (hs : St_simple) (hf : NewformFunctionalEquationForAll₂) (hd : St_deg) (hl : St_least) (hold : OldformDimensionCount) : St_gauss := by
  intro k _ _ _ m F v L φ hφ h0
  have B := hb k m F v L
  have O := ho k m F v L
  have hE := simple B O (hs k m F v L).1 (hl k m F v L) (hold.2 k m F v L) hφ h0
  refine ⟨hE, ?_⟩
  obtain ⟨hm, hU⟩ := B.local_span_stable φ hφ.1
  obtain ⟨P, hP⟩ := B.inner
  obtain ⟨tI, tP, ⟨r₁, p₁, h₁⟩, r₂, p₂, h₂⟩ := O.ft L.a.toNat
  obtain ⟨r₃, p₃, h₃⟩ := hf k m F v L _ L.a.toNat hE _ tP
  obtain ⟨r₄, p₄, h₄⟩ := B.pos φ hφ.1 h0
  have a0 := Int.toNat_of_nonneg (hl k m F v L).1
  have mθ := (hU φ hm).2 (L.g₀ L.a.toNat)
  have Vθ := (hU _ mθ).1
  have mv := fun X hX => O.moveY _ tP _ Vθ X hX (L.g₀ L.a.toNat)⁻¹
  rw [← Ψ_eq, order_det_baseElement_inv B, a0, show R v (L.g₀ L.a.toNat)⁻¹ (R v (L.g₀ L.a.toNat) φ) = φ from funext fun g => by simp [R]] at mv
  have tΨ := (mv 1 one_ne_zero).1.2
  have v0 : L.vol L.a.toNat ≠ 0 := by rw [h₂]; exact ofReal_ne_zero.2 p₂.ne'
  have YI : ∀ X, L.Y (r₁ • L.LevelIndicator₂ L.a.toNat) X φ = (r₁ * r₂ : ℂ) • φ := fun X => by
    have e := (O.poly L.a.toNat φ hφ.1).2.2 0 (fun r hr => (hd k m F v L _).1 φ hφ.1 hφ.2 r (by omega)) X
    rw [zero_add, Finset.sum_range_one, Nat.cast_zero, (O.poly _ φ hφ.1).2.1, (O.proj _ _).2 hφ.2, Loc.NormalizedLevelZetaSeries, inv_smul_eq_iff₀ v0] at e
    have l := (O.linY _ tI _ tI φ φ X (r₁ - 1) hφ.1 hφ.1).2.1
    rw [sub_smul, one_smul, sub_add_cancel, sub_smul, one_smul, sub_add_cancel, e] at l
    refine l.trans ?_
    simp [smul_smul, v0, ← h₂]
  have s0 : 0 < √(q v) := Real.sqrt_pos.2 (one_pos.trans B.q1)
  obtain ⟨b, hb'⟩ := line B (hold.2 k m F v L) hE hm h0 hφ.2 (B.spanLeOfStable _ hU _ mθ (O.lin _ tΨ _ tΨ _ _ 0 0 Vθ Vθ).1) (T_fix B O _)
  have key := const B O tΨ (fun x hx => by_contra fun h => hx (ite_eq_right h)) Vθ hφ.1
    (c := ((r₁ * r₂ * r₃ / (√(q v) ^ m) ^ (L.a + (m + 1) * L.d) : ℝ) * L.C) * r₄) fun X hX => by
      have V := (hU _ (O.linY _ tP _ tP φ φ X 0 hφ.1 hφ.1).1)
      rw [(mv X hX).2.2, ← hP _ _ (hU _ ((spn {v} φ).smul_mem _ (O.linY _ tP _ tP φ φ X 0 hφ.1 hφ.1).1)).1 hφ.1, map_smul, LinearMap.smul_apply, hP _ _ V.1 hφ.1,
        h₃ φ hm φ hm hφ.2 hφ.2 X hX, h₁, YI, ← hP _ _ hφ.1 (hU _ ((spn {v} φ).smul_mem _ hm)).1, LinearMap.map_smulₛₗ, hP _ _ hφ.1 hφ.1, h₄, ← neg_add', _root_.zpow_neg, div_zpow]
      have := zpow_ne_zero (L.a + (m + 1) * L.d) hX
      simp only [map_mul, conj_ofReal, smul_eq_mul]
      push_cast
      field_simp
  rw [hb', ← hP _ _ (hU _ ((spn {v} φ).smul_mem _ hm)).1 hφ.1, map_smul, LinearMap.smul_apply, hP _ _ hφ.1 hφ.1, h₄] at key
  exact ⟨_, by positivity, hb'.trans (congrArg (· • φ) (mul_right_cancel₀ (ofReal_ne_zero.2 p₄.ne') key))⟩

end GeneralLinearForms.Newforms
