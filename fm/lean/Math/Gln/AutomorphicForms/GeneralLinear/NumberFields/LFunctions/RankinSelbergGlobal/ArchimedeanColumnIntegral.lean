import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.Defs
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AnalyticNewvectors.KirillovInductiveStep
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AnalyticNewvectors.LieAlgebraAction
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AnalyticNewvectors.SobolevNorms

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ContDiff Matrix.Norms.Operator RealInnerProductSpace

noncomputable section
namespace GeneralLinearForms.Pairs
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂ GeneralLinearForms.Proofs₂.NearIdentityTestVectors GeneralLinearForms.Growth GeneralLinearForms.Growth.DerivativeWords GeneralLinearForms.Growth.Fam GeneralLinearForms.Growth.KirillovConstruction GeneralLinearForms.Growth.RootExchange₄
open GeneralLinearForms.ConverseTheoremPreliminaries (nm)
open SmoothVectorOrbitMap (Bump ht)

theorem Vector.int {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m : ℕ} {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [μ.IsAddHaarMeasure] {c : X → GL (Fin (m + 1)) (EE k)} {b : X → ℂ} {τ : X → ArchimedeanMatrix₂ k (m + 1)} {K : ℝ} (c1 : Continuous c) (c2 : ∀ u, ht (c u) ≤ K * (1 + ‖u‖))
    (c3 : ∀ u, IsUnipotentFromRow m (c u)) (hb : Bump b τ) (hP : ∀ x, dl 0 * (τ x - 1) = τ x - 1) {w : AdelicBoundedContinuous k (m + 1)} (s : IsSmoothVector₃ w) :
    Integrable (fun u => RightTranslationOperator₂ (jE (c u)) (fam volume (eb u b) τ w)) μ ∧ IsSmoothVector₃ (∫ u, RightTranslationOperator₂ (jE (c u)) (fam volume (eb u b) τ w) ∂μ) := by
  have H := s_lie k
  have N := sobolevNormRules_holds k H
  let d := Module.finrank ℝ X + 1
  choose C C0 hC using fun r => decay H hP N (2 * r + d) r b hb
  have iq : Integrable (fun u : X => ((1 + ‖u‖) ^ d)⁻¹) μ := (integrable_one_add_norm (r := (d : ℝ)) (by simp [d])).congr
    (.of_forall fun u => by simp only; rw [Real.rpow_neg (by positivity), Real.rpow_natCast])
  have s0 := fun u => (sm volume H (bump_eb hb u) s).1
  have s1 := fun u => (H.sm _ _ (s0 u)).2.1 (c u)
  have bd : ∀ r t A u, ‖t‖ ≤ 1 → IsSobolevNormLe (r + (2 * r + d)) t A w →
      IsSobolevNormLe r t (((1 + ‖u‖) ^ d)⁻¹ * (K ^ (2 * r) * C r * A)) (RightTranslationOperator₂ (jE (c u)) (fam volume (eb u b) τ w)) := fun r t A u ht a L l1 l2 => by
    have := N.mv m r t _ _ (c u) (smoothVector_smul₃ H (s0 u) _) ht (.inl (c3 u)) (hC r w t A u s ht a) L l1 l2
    rw [map_smul, wd_smul H (s1 u), norm_smul, norm_real, Real.norm_of_nonneg (by positivity), pow_add, mul_assoc] at this
    have n0 : 0 ≤ nm (c u) := by unfold nm; positivity
    have n1 : nm (c u) ≤ K * (1 + ‖u‖) := le_trans (show ‖(c u).val‖ + ‖(c u).inv‖ ≤ 1 + ‖(c u).val‖ + ‖(c u).inv‖ by linarith) (c2 u)
    rw [le_inv_mul_iff₀ (by positivity)]
    refine le_of_mul_le_mul_left (this.trans ?_) (by positivity)
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ n0 n1 _) (mul_nonneg (C0 r) (nonneg_of_sobolevBound a))).trans_eq ?_
    rw [mul_pow]; ring
  have it : ∀ L, Integrable (fun u => wd L (RightTranslationOperator₂ (jE (c u)) (fam volume (eb u b) τ w))) μ := fun L => by
    obtain ⟨A, hA⟩ := N.ex m (L.length + (2 * L.length + d)) w s
    obtain ⟨J, -, hJ⟩ := wd_le H L
    refine ((iq.mul_const _).const_mul J).mono' ?_ (.of_forall fun u => hJ _ _ (s1 u) (bd _ 1 A u ?_ hA))
    · have c4 := Units.continuous_val.comp c1
      have := cont (β := fun z : X × X => eb z.1 b z.2) (F := fun z => wd L (orb w ((c z.1).val * τ z.2)))
        (Continuous.mul (by simp only [lu, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]; fun_prop) (hb.1.continuous.comp continuous_snd))
        fun z hz => by
          have hz := hb.2.2 _ (tsupport_comp_subset_preimage b continuous_snd (tsupport_mul_subset_right hz))
          exact ContinuousAt.comp (g := fun y => wd L (orb w y)) (at_unit ((H.sm _ w s).2.2 L) ((c z.1).isUnit.mul hz.1) 0).continuousAt
            ((c4.comp continuous_fst).continuousAt.mul (ContinuousAt.comp (g := τ) (hz.2 0).continuousAt continuousAt_snd))
      refine (this.stronglyMeasurable.integral_prod_right' (ν := volume)).aestronglyMeasurable.congr (.of_forall fun u => ?_)
      have b1 : Bump b fun x => (c u).val * τ x := ⟨hb.1, hb.2.1, fun x hx =>
        ⟨(c u).isUnit.mul (hb.2.2 x hx).1, fun r => contDiffAt_const.mul ((hb.2.2 x hx).2 r)⟩⟩
      refine ((sm volume H (bump_eb b1 u) s).2 L).symm.trans (congrArg _ ?_)
      rw [fam, fam, ← ContinuousLinearMap.integral_comp_comm _ (integrable_bump_smul_orb volume (bump_eb hb u) s)]
      refine congrArg _ (funext fun x => ?_)
      have := SmoothVectorOrbitMap.orb_mul (pE k _) w (c u) 1 (τ x)
      rw [map_one, Units.val_one, mul_one] at this
      rw [map_smul]
      exact congrArg _ this
    · exact norm_prod_le_iff.2 ⟨(pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => by simp, (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => by simp⟩
  exact ⟨it [], (H.int _ X μ _ s1 it).1⟩

theorem s_vector (K : Type) [Field K] [NumberField K] [AdeleTopologyProperties K] : St_vector K := by
  intro n m j V φ h1 h2 hV hφ s
  have h3 := h1.trans j.le_succ
  let B : LinearMap.BilinForm ℝ (Fin m → EE K) := LinearMap.mk₂ ℝ (fun u x => Algebra.trace ℝ (EE K) (u ⬝ᵥ x)) (fun _ _ _ => by rw [add_dotProduct, map_add])
    (fun _ _ _ => by rw [smul_dotProduct, map_smul]) (fun _ _ _ => by rw [dotProduct_add, map_add]) fun _ _ _ => by rw [dotProduct_smul, map_smul]
  have nd : B.Nondegenerate := .ofSeparatingLeft fun u e => funext fun i => eq_zero_of_trace_mul_eq_zero₄ fun y => by simpa [B] using e (Pi.single i y)
  let e := Module.finBasis ℝ (Fin m → EE K)
  let p := (EuclideanSpace.equiv _ ℝ).trans e.equivFunL.symm
  let q := (EuclideanSpace.equiv _ ℝ).trans (B.dualBasis nd e).equivFunL.symm
  have pq : ∀ u x, B (q u) (p x) = ⟪u, x⟫ := fun u x => by
    rw [show q u = _ from (B.dualBasis nd e).equivFun_symm_apply u.ofLp, show p x = _ from e.equivFun_symm_apply x.ofLp]
    simp [LinearMap.BilinForm.apply_dualBasis_left, PiLp.inner_apply, mul_comm]
  let Lr : (Fin m → EE K) →ₗ[ℝ] ArchimedeanMatrix₂ K (n + 1) :=
    { toFun := rw j
      map_add' := fun x y => Matrix.ext fun a b => by simp only [rw_ap, Matrix.add_apply]; split_ifs <;> simp
      map_smul' := fun x y => Matrix.ext fun a b => by simp only [rw_ap, Matrix.smul_apply]; split_ifs <;> simp }
  let Lc : (Fin m → EE K) →ₗ[ℝ] ArchimedeanMatrix₂ K (n + 1) :=
    { toFun := cl (j + 1)
      map_add' := fun x y => Matrix.ext fun a b => by simp only [cl_ap, Matrix.add_apply]; split_ifs <;> simp
      map_smul' := fun x y => Matrix.ext fun a b => by simp only [cl_ap, Matrix.smul_apply]; split_ifs <;> simp }
  obtain ⟨-, C, C0, hC⟩ := lin (Lc.comp q.toLinearEquiv.toLinearMap)
  let β : ContDiffBump (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ (Fin m → EE K)))) := default
  have hb : Bump (fun x => (β.normed volume x : ℂ)) fun x => (el (rw (M := n + 1) j (-p x))).val :=
    ⟨ofRealCLM.contDiff.comp β.contDiff_normed, β.hasCompactSupport_normed.comp_left ofReal_zero, fun x _ => ⟨Units.isUnit _, fun r => by
      simp only [onePlus_val (rw_sq h1 _)]
      exact (contDiff_const.add (((lin Lr).1 r).comp p.contDiff.neg)).contDiffAt⟩⟩
  have o0 := norm_nonneg (1 : ArchimedeanMatrix₂ K (n + 1))
  obtain ⟨i1, i2⟩ := Vector.int (volume.map q.symm) (K := 1 + 2 * ‖(1 : ArchimedeanMatrix₂ K (n + 1))‖ + 2 * C) (c := fun u => el (cl (j + 1) (q u))) ((cl_cont h3).comp q.continuous) (fun u => by
      rw [SmoothVectorOrbitMap.ht, onePlus_val (cl_sq h3 _), show (el (cl (j + 1) (q u)))⁻¹.val = _ from onePlus_inv (cl_sq h3 _)]
      have : ‖(cl (j + 1) (q u) : ArchimedeanMatrix₂ K (n + 1))‖ ≤ _ := hC u
      nlinarith [norm_add_le (1 : ArchimedeanMatrix₂ K (n + 1)) (cl (j + 1) (q u)), norm_sub_le (1 : ArchimedeanMatrix₂ K (n + 1)) (cl (j + 1) (q u)), norm_nonneg u])
    (fun u => qs_el_of_row_lt (ab_cl h3) (supported_columnMatrix _ _) fun _ _ => by omega) hb (fun x => Matrix.ext fun a b => by
      rw [onePlus_val (rw_sq h1 _), add_sub_cancel_left, dl, diagonal_mul]
      split_ifs with c
      · rw [supported_rowMatrix j _ a b (by subst c; simp; omega), mul_zero]
      · rw [one_mul]) s
  refine ⟨_, SmoothVectorOrbitMap.int_mem V hV.1 fun u => (hV.2 _ (mem volume hV hφ)).2 _, i2, fun l hl => ?_⟩
  have key : ∀ u, l (RightTranslationOperator₂ (jE (el (cl (j + 1) (q u)))) (fam volume (eb u fun x => (β.normed volume x : ℂ)) (fun x => (el (rw (M := n + 1) j (-p x))).val) φ)) =
      l (RightTranslationOperator₂ (jE (el (cl (j + 1) (q u)))) φ) := fun u => by
    refine ((l.comp (RightTranslationOperator₂ _)).integral_comp_comm (integrable_bump_smul_orb volume (bump_eb hb u) s)).symm.trans ?_
    rw [← one_mul (l _), ← ofReal_one, ← β.integral_normed (μ := volume), ← integral_complex_ofReal, ← integral_mul_const]
    refine congrArg _ (funext fun x => ?_)
    rw [← hl (-p x), map_smul, orb_unit, smul_eq_mul, eb, mul_comm (exp _), mul_assoc]
    congr 2
    · rw [ee, neg_dotProduct, dotProduct_comm, map_neg, show Algebra.trace ℝ (EE K) _ = _ from pq u x]
      congr 1; simp [lu]; ring
    · exact congrArg l (BoundedContinuousFunction.ext fun g => congrArg φ (by rw [map_mul]; exact mul_assoc _ _ _))
  have me := q.symm.toHomeomorph.measurableEmbedding
  have i3 := l.integrable_comp i1
  rw [← l.integral_comp_comm i1]
  simp only [key] at i3 ⊢
  exact ⟨by simpa [Function.comp_def] using me.integrable_map_iff.1 i3, by simpa using (me.integral_map (μ := volume) fun u => l (RightTranslationOperator₂ (jE (el (cl (j + 1) (q u)))) φ)).symm⟩

end GeneralLinearForms.Pairs
