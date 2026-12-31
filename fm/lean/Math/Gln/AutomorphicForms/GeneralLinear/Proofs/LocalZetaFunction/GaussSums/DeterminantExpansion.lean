import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.AutomorphicModels
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.DualZetaIntegral.LocalMatrix
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.LaurentExpansion.IwasawaEntryBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.DeepTwistGaussSums
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.MirabolicExpansion GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.EisensteinSums GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.Proofs₂.GodementJacquetDualZetaIntegral (ball_kl norm_matrix_le_iff_entries)
open GeneralLinearForms.Proofs₂.SupportCuttingStep (add_bd sub_bd)
open GeneralLinearForms.Proofs₂.TorusLaurentExpansion (norm_sum_le_adicCompletion₂ ev_add psi_one)

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem det_exp (hb : AdeleComponentProperties k) (l : Pl k) (t : l.adicCompletion k) (t0 : t ≠ 0) (ht : ‖t‖ ≤ 1) (x : Mx n (l.adicCompletion k))
    (h : ∀ a b, ‖x a b - (1 : Matrix (Fin n) (Fin n) (l.adicCompletion k)) a b‖ ≤ ‖t‖) :
    ∃ e : l.adicCompletion k, ‖e‖ ≤ 1 ∧ (of x).det = 1 + ∑ a, (x a a - 1) + t ^ 2 * e := by
  have hB : ∀ a b, (x a b - (1 : Matrix (Fin n) (Fin n) (l.adicCompletion k)) a b) / t ∈ l.adicCompletionIntegers k := fun a b =>
    ((hb.nrm l _).1).1 (by rw [norm_div]; exact div_le_one_of_le₀ (h a b) (norm_nonneg _))
  let B : Matrix (Fin n) (Fin n) (l.adicCompletionIntegers k) := of fun a b => ⟨_, hB a b⟩
  let t' : l.adicCompletionIntegers k := ⟨t, ((hb.nrm l _).1).1 ht⟩
  have key := congrArg (l.adicCompletionIntegers k).subtype (Matrix.det_one_add_smul t' B)
  have e1 : (l.adicCompletionIntegers k).subtype.mapMatrix (1 + t' • B) = of x := by
    refine Matrix.ext fun a b => ?_
    rw [map_add, map_one]
    show (1 : Matrix (Fin n) (Fin n) (l.adicCompletion k)) a b + t * ((x a b - (1 : Matrix (Fin n) (Fin n) (l.adicCompletion k)) a b) / t) = x a b
    rw [mul_div_cancel₀ _ t0]; ring
  rw [RingHom.map_det, e1, map_add, map_add, map_one, map_mul, map_mul, map_pow] at key
  refine ⟨(l.adicCompletionIntegers k).subtype (eval t' (1 + (X : (l.adicCompletionIntegers k)[X]) • B.map ⇑C).det.divX.divX), ((hb.nrm l _).1).2 (Subtype.property _), ?_⟩
  · rw [key, mul_comm (t ^ 2)]
    congr 2
    show (l.adicCompletionIntegers k).subtype (∑ a, B a a) * t = _
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    show (x a a - (1 : Matrix (Fin n) (Fin n) (l.adicCompletion k)) a a) / t * t = _
    rw [div_mul_cancel₀ _ t0, Matrix.one_apply_eq]

theorem det_near (hb : AdeleComponentProperties k) (l : Pl k) (t : l.adicCompletion k) (t0 : t ≠ 0) (ht : ‖t‖ ≤ 1) (x : Mx n (l.adicCompletion k))
    (h : ∀ a b, ‖x a b - (1 : Matrix (Fin n) (Fin n) (l.adicCompletion k)) a b‖ ≤ ‖t‖) : ‖(of x).det - 1‖ ≤ ‖t‖ := by
  obtain ⟨e, he, h1⟩ := det_exp hb l t t0 ht x h
  have : (of x).det - 1 = ∑ a, (x a a - 1) + t ^ 2 * e := by rw [h1]; ring
  rw [this]
  refine add_bd _ _ _ (norm_sum_le_adicCompletion₂ hb l _ _ (norm_nonneg _) fun a _ => ?_) ?_
  · have := h a a; rwa [Matrix.one_apply_eq] at this
  · rw [norm_mul, norm_pow]
    have := norm_nonneg t
    nlinarith [mul_le_one₀ ht this ht, norm_nonneg e, mul_nonneg this this]

theorem nrm_one {K : Type} [NormedField K] [IsUltrametricDist K] (u : K) (h : ‖u - 1‖ < 1) : ‖u‖ = 1 := by
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := u - 1) (y := 1) (by rw [norm_one]; exact h.ne)
  rw [sub_add_cancel, norm_one, max_eq_right h.le] at this
  exact this

theorem unit_near (hb : AdeleComponentProperties k) (l : Pl k) (t : l.adicCompletion k) (t0 : t ≠ 0) (ht : ‖t‖ < 1) (x : Mx n (l.adicCompletion k))
    (h : ∀ a b, ‖x a b - (1 : Matrix (Fin n) (Fin n) (l.adicCompletion k)) a b‖ ≤ ‖t‖) : IsUnit (of x) := by
  refine (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 fun h0 => ?_)
  have := nrm_one _ ((det_near hb l t t0 ht.le x h).trans_lt ht)
  rw [h0, norm_zero] at this
  exact zero_ne_one this

theorem psi_ev (hb : St_bas) (hp : St_psi) (l : Pl k) (z : l.adicCompletion k) (h : ‖z‖ ≤ 1) : psi (ev l z) = 1 := by
  have := psi_one hb hp l 1 z (by rw [map_one, norm_one, one_mul]; exact h)
  rwa [map_one, one_mul] at this

theorem determinantExpansion_val_aux (hb : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k 1) {T : Finset (Pl k)} {N a : (Ad k)ˣ} {χ} (hD : TwistingDatum T N a χ) (l : Pl k) (u : (l.adicCompletion k)ˣ)
    (hN : ‖pv l N.val‖ < 1) (h1 : ‖u.val - 1‖ ≤ ‖pv l N.val‖) : cu χ l u = psi (ev l (pv l a.val * (u.val - 1))) := by
  have dd : ∀ {R : Type} [CommRing R] (z : Rˣ), GeneralLinearGroup.det (blockScalarDiagonal 1 z : GL (Fin 1) R) = z := fun z => Units.ext (by simp [blockScalarDiagonal])
  have pvy : ∀ v, pv v (GeneralLinearGroup.det (finitePlaceEmbedding l (blockScalarDiagonal 1 u) : G k 1)).val = (GeneralLinearGroup.det (gv v (finitePlaceEmbedding l (blockScalarDiagonal 1 u) : G k 1))).val := fun v =>
    RingHom.map_det _ _
  have pl : pv l (GeneralLinearGroup.det (finitePlaceEmbedding l (blockScalarDiagonal 1 u) : G k 1)).val = u.val := by rw [pvy, (hc.jF l _).2.1, dd]
  have pw : ∀ w ≠ l, pv w (GeneralLinearGroup.det (finitePlaceEmbedding l (blockScalarDiagonal 1 u) : G k 1)).val = 1 := fun w hw => by rw [pvy, (hc.jF l _).2.2 w hw, map_one]; rfl
  unfold cu
  rw [hD.val _ fun v => ?_]
  · congr 1
    refine hb.ext _ _ ?_ fun v => ?_
    · rw [map_mul, (hb.ev l _).1]
      unfold fn
      rw [map_sub, (hb.infiniteEmbeddingComponents _).1, sub_self, zero_mul]
    · have f : pv v (fn a.val) = pv v a.val := by unfold fn; rw [map_sub, (hb.infiniteEmbeddingComponents _).2, sub_zero]
      rw [map_mul, f, map_sub, map_one]
      rcases eq_or_ne v l with rfl | hv
      · rw [pl, (hb.ev _ _).2.1]
      · rw [pw v hv, (hb.ev _ _).2.2 v hv, sub_self, mul_zero]
  · rw [map_sub, map_one]
    rcases eq_or_ne v l with rfl | hv
    · rw [pl]; exact ⟨nrm_one _ (h1.trans_lt hN), h1⟩
    · rw [pw v hv, sub_self, norm_zero, norm_one]; exact ⟨rfl, norm_nonneg _⟩

end GeneralLinearForms.Proofs₂.DeepTwistGaussSums
