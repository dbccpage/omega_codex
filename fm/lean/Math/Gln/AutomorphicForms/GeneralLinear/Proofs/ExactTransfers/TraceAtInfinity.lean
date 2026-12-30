import Gln.AutomorphicForms.GeneralLinear.ExactTransfers.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.GlobalArchimedeanVectors.CapelliTestFunctions
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanBounds.EnvelopingIdentity
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.CapelliOperator.Casimir
import Gln.AutomorphicForms.GeneralLinear.Proofs.MirabolicExpansion.FourierCoefficients.OneStep

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ExactTransfers_trI
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.Proofs₂.MatrixDerivatives GeneralLinearForms.Proofs₂.FirstRowExpansion GeneralLinearForms.Proofs₂.ArchimedeanBounds_res GeneralLinearForms.Proofs₂.GlobalArchimedeanVectors_vec GeneralLinearForms.Proofs₂.RealCapelliEigenvalues

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {H : Type} [Group H] {j : GL (Fin n) 𝕜 →* H} {φ : H → ℂ}

theorem lie_eq_lie_translate_at_one (X : Matrix (Fin n) (Fin n) 𝕜) (g : H) : lie j X φ g = lie (J 𝕜 n) X (fun x => φ (g * j x)) 1 := by
  simp only [lie, MonoidHom.id_apply, one_mul]

theorem lsum {F : GL (Fin n) 𝕜 → ℂ} (hF : SmoothAt (J 𝕜 n) F) (c : 𝕜) : ∑ a, lie (J 𝕜 n) (single a a c) F 1 = lie (J 𝕜 n) (c • 1) F 1 := by
  simp only [lie_eq hF]
  have e : (c • 1 : Matrix (Fin n) (Fin n) 𝕜) = ∑ a, single a a c := by
    rw [← Matrix.sum_single_one, Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [smul_single, smul_eq_mul, mul_one]
  rw [← D_sum, e]
  exact congrArg (D · _ _) (map_sum (mulL (1 : GL (Fin n) 𝕜).val) (fun a => (single a a c : Matrix (Fin n) (Fin n) 𝕜)) _).symm

theorem trc (cd2 : GodementJacquet.ColumnDeterminantCoefficients₂) (hn : 0 < n) {l} (h : InfAt j φ l) (g : H) :
    l.sum * φ g = (lie j ((1 : 𝕜) • 1) φ g - I * lie j ((RCLike.I : 𝕜) • 1) φ g) / Module.finrank ℝ 𝕜 := by
  have hs := (smoothAt_iff_forall_translate₂ j φ).1 h.2.1 g
  let f : V 𝕜 n := ⟨fun x => φ (g * j x), hs⟩
  obtain ⟨T, hT, -, hT1, -⟩ := cd2 (Module.End ℂ (V 𝕜 n)) n ElementaryMatrixOperator₃ _ fun _ _ => rfl
  have hco := GodementJacquet.CasimirEigenvalue₂.coef n l h.1 (fun i => (T i f).1 1) (φ g) (fun u => by
    rw [← h.2.2 u g, capelli_eq_capelli_id_at_one, ← ArchimedeanBounds_res.cap_val u f, hT, LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply]
    rfl) 1 hn
  rw [GodementJacquet.CasimirEigenvalue₂.es1] at hco
  rw [← hco, hT1, LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply, lie_eq_lie_translate_at_one (j := j), lie_eq_lie_translate_at_one (j := j), ← lsum hs, ← lsum hs, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  have e : ∀ a : Fin n, ((ElementaryMatrixOperator₃ a a + if a = a then algebraMap ℂ (Module.End ℂ (V 𝕜 n)) (((n : ℂ) - 1) / 2 - a.val) else 0 : Module.End ℂ (V 𝕜 n)) f).1 1 =
      elementaryLieDerivative (J 𝕜 n) a a f.1 1 + (GodementJacquet.CasimirEigenvalue₂.rho n a : ℂ) * f.1 1 := fun a => by
    rw [if_pos rfl, LinearMap.add_apply, Module.algebraMap_end_apply, GodementJacquet.CasimirEigenvalue₂.rho_c, ← Ev_val]; rfl
  rw [Finset.sum_congr rfl fun a _ => e a, Finset.sum_add_distrib, ← Finset.sum_mul, ← ofReal_sum, GodementJacquet.CasimirEigenvalue₂.rho_sum, ofReal_zero, zero_mul, add_zero]
  rfl

theorem exp_smul_one_val_eq_diagonal (c : 𝕜) (t : ℝ) : (ex (c • (1 : Matrix (Fin n) (Fin n) 𝕜)) t).val = diagonal fun _ => NormedSpace.exp ((t : 𝕜) * c) := by
  have h : (t : 𝕜) • c • (1 : Matrix (Fin n) (Fin n) 𝕜) = diagonal fun _ => (t : 𝕜) * c := by
    rw [smul_smul, smul_one_eq_diagonal]
  show NormedSpace.exp _ = _
  rw [h, Matrix.exp_diagonal]
  congr
  funext a
  simp [Pi.coe_exp]

theorem imag (hs : SmoothAt j φ) (g : H) (hz : ∀ z, ‖φ (g * j (blockScalarDiagonal n z))‖ = ‖φ g‖) (s : ℂ) (h0 : φ g ≠ 0) (e : s * φ g = lie j ((1 : 𝕜) • 1) φ g) : s.re = 0 := by
  have h1 := curve ((smoothAt_iff_forall_translate₂ j φ).1 hs g) 1 (ex_zero _) (ex_deriv ((1 : 𝕜) • 1))
  rw [← lie_eq_lie_translate_at_one, ← e] at h1
  have h2 := h1.mul h1.star
  have e2 : ∀ t : ℝ, ‖φ (g * j (1 * ex ((1 : 𝕜) • 1) t))‖ = ‖φ g‖ := fun t => by
    rw [← hz (NormedSpace.isUnit_exp ((t : 𝕜) * 1)).unit, one_mul]
    congr 4
    exact Units.ext ((exp_smul_one_val_eq_diagonal _ _).trans (by simp [blockScalarDiagonal]))
  have h3 := h2.unique ((hasDerivAt_const (0 : ℝ) ((‖φ g‖ : ℂ) ^ 2)).congr_of_eventuallyEq (.of_forall fun t => by
    show φ _ * conj (φ _) = _
    rw [mul_conj', e2]))
  simp only [ex_zero, Complex.star_def, mul_one, MonoidHom.map_one, map_mul (starRingEnd ℂ)] at h3
  have h4 : (s + conj s) * (φ g * conj (φ g)) = 0 := by linear_combination h3
  have h5 := (mul_eq_zero.1 h4).resolve_right (mul_ne_zero h0 ((_root_.map_ne_zero _).2 h0))
  rw [add_conj] at h5
  simpa using h5

theorem main : GodementJacquet.ColumnDeterminantCoefficients₂ → AdelicAnalysis.St_char → CayleyRelation.CompletionRealOrComplex → PoincareParseval.AllPlaceFactorProperties → PoincareParseval.InfinitePlaceFactorExists → ExactTransfers.ConjugateInfinitesimalRealPartZero := by
  intro cd2 chr exE pc pcI k _ _ f τ l l' h1 h2
  obtain ⟨g, hg⟩ := Function.ne_iff.1 f.cusp.ne
  have hg : f.φ g ≠ 0 := hg
  obtain ⟨η, e1, e2, -⟩ := (chr k).1 f
  have hz : ∀ (𝕜 : Type) [RCLike 𝕜] (P : AdelicFactorPlace k 𝕜) z, ‖f.φ (g * P.j (blockScalarDiagonal f.n z))‖ = ‖f.φ g‖ := fun 𝕜 _ P z => by
    rw [(pc k 𝕜 P f.n).dg.2.1, ← FourierCoefficientOneStep.scalarMatrix_mul_comm₁₁, e2, norm_mul, e1.abs, one_mul]
  have mk := InfinitePlace.mk_conjugate_eq τ
  rw [Multiset.sum_add]
  rcases (exE k τ).2.2 with ⟨⟨e⟩⟩ | ⟨e, a1, a2⟩
  · obtain ⟨P, -, p2, p3⟩ := (pcI k _ τ rfl).1 e
    obtain ⟨P', -, q2, q3⟩ := (pcI k _ _ mk).1 e
    have key : ∀ m, InfAt P.j f.φ m → m.sum.re = 0 := fun m hm => imag hm.2.1 g (hz ℝ P) _ hg (by
      rw [trc cd2 f.pos hm g]; simp [lie])
    rw [add_re, key l ((p2 _ _ _).1 h1), key l' (by rw [p3, ← q3]; exact (q2 _ _ _).1 h2), add_zero]
  · obtain ⟨P, -, p2, p3⟩ := (pcI k _ τ rfl).2 e a1 a2
    obtain ⟨P', -, q2, q3⟩ := (pcI k _ _ mk).2 (e.trans starRingAut) (continuous_conj.comp a1) fun x => congrArg conj (a2 x)
    have i1 := (p2 _ _ _).1 h1
    have i2 := (q2 _ _ _).1 h2
    have jj : ∀ (c : ℂ) (t : ℝ), P'.j (ex (c • (1 : Matrix (Fin f.n) (Fin f.n) ℂ)) t) = P.j (ex (conj c • 1) t) := fun c t => by
      rw [p3, q3]
      refine Units.ext (Matrix.ext fun a b => ?_)
      have : conj (((ex (c • (1 : Matrix (Fin f.n) (Fin f.n) ℂ)) t).val - 1) a b) = ((ex (conj c • (1 : Matrix (Fin f.n) (Fin f.n) ℂ)) t).val - 1) a b := by
        rw [exp_smul_one_val_eq_diagonal, exp_smul_one_val_eq_diagonal, Matrix.sub_apply, Matrix.sub_apply, diagonal_apply, diagonal_apply, one_apply, ← Complex.exp_eq_exp_ℂ]
        split_ifs <;> simp [← Complex.exp_conj]
      exact congrArg (fun x : ℂ => (1 : Matrix (Fin f.n) (Fin f.n) (Ad k)) a b + (show Ad k from (Pi.single (M := fun w : InfinitePlace k => w.Completion) _ (e.symm x), 0))) this
    have l1 : lie P'.j ((1 : ℂ) • 1) f.φ g = lie P.j ((1 : ℂ) • 1) f.φ g := by
      show deriv (fun t => f.φ (g * P'.j (ex _ t))) 0 = deriv (fun t => f.φ (g * P.j (ex _ t))) 0
      simp only [jj, map_one]
    have l2 : lie P'.j ((RCLike.I : ℂ) • 1) f.φ g = -lie P.j ((RCLike.I : ℂ) • 1) f.φ g := by
      show deriv (fun t => f.φ (g * P'.j (ex _ t))) 0 = -deriv (fun t => f.φ (g * P.j (ex _ t))) 0
      rw [← neg_zero (G := ℝ), ← deriv_comp_neg, neg_zero]
      refine congrArg (deriv · 0) (funext fun t => ?_)
      rw [jj]
      congr 3
      exact Units.ext (by rw [exp_smul_one_val_eq_diagonal, exp_smul_one_val_eq_diagonal]; simp)
    refine imag i1.2.1 g (hz ℂ P) _ hg ?_
    rw [add_mul, trc cd2 f.pos i1 g, trc cd2 f.pos i2 g, l1, l2, Complex.finrank_real_complex]
    push_cast
    ring

end GeneralLinearForms.Proofs₂.ExactTransfers_trI
