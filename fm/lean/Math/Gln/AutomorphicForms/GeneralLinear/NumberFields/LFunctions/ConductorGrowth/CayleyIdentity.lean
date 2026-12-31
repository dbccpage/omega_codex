import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.UnconditionalLemmas
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.Basic

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Growth.Shift
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top GeneralLinearForms.CayleyRelation GeneralLinearForms.DeterminantOperators
open GeneralLinearForms.Arcs (Bump zInf archMatrixCharacterTwist)
open GeneralLinearForms.ArchimedeanModels (tE)
open GeneralLinearForms.MatrixZetaIntegrals (vec)
open GeneralLinearForms.LocalZetaFunction (AdelicPrincipalCongruenceSet)
open Grand.Jacquet (RealMat realMat)
variable {k : Type} [Field k] [NumberField k] {n : ℕ}

def co : RealMat n n k ≃L[ℝ] (Fin (n * n) → EE k) := (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ => EE k) finProdFinEquiv.symm).symm
theorem co_apply (x : RealMat n n k) (i) : co x i = x (finProdFinEquiv.symm i) := rfl
theorem bump_comp_iff_testFunction {b : (Fin (n * n) → EE k) → ℂ} : Bump (b ∘ co) ↔ IsArchimedeanTestFunction₂ b := by
  have e : ∀ x : RealMat n n k, IsUnit (of x.curry) ↔ IsUnit (coordinateDet (co x)) := fun x => by
    rw [isUnit_iff_isUnit_det, coordinateDet]; simp only [co_apply, Equiv.symm_apply_apply]; rfl
  have t : tsupport (b ∘ co) = co ⁻¹' tsupport b := tsupport_comp_eq_preimage b co.toHomeomorph
  refine and_congr ⟨fun h => by simpa [Function.comp_def] using h.comp (co (k := k) (n := n)).symm.contDiff, fun h => h.comp (co (k := k) (n := n)).contDiff⟩ (and_congr ?_ ?_)
  · rw [HasCompactSupport, t]; exact co.toHomeomorph.isCompact_preimage
  · rw [t]; exact ⟨fun h x hx => by simpa using (e _).1 (h (co.symm x) (by simpa using hx)), fun h x hx => (e x).2 (h hx)⟩
def del (B : RealMat n n k → ℂ) : RealMat n n k → ℂ := ProductSquaredCayleyOperator (B ∘ co.symm) ∘ co
theorem eq_co (B : RealMat n n k → ℂ) : (B ∘ co.symm) ∘ co = B := funext fun x => by simp
theorem testFunction_of_bump {B : RealMat n n k → ℂ} (h : Bump B) : IsArchimedeanTestFunction₂ (B ∘ co.symm) := bump_comp_iff_testFunction.1 (by rwa [eq_co])
theorem bump_del {B : RealMat n n k → ℂ} (h : Bump B) : Bump (del B) := bump_comp_iff_testFunction.2 ((s_CayleyRelation_St_tDe k n _ (testFunction_of_bump h).1 (testFunction_of_bump h).2.1).2.2.1 (testFunction_of_bump h))

theorem tr_eq (x : EE k) : Automorphic.Tate.tr x = Algebra.trace ℝ (EE k) x :=
  LinearMap.congr_fun ((mixedEmbedding.latticeBasis k).ext (f₁ := (Automorphic.Tate.tr (F := k)).toLinearMap) (f₂ := Algebra.trace ℝ (EE k)) fun i => by
    rw [mixedEmbedding.latticeBasis_apply, GeneralLinearForms.Proofs₂.QuadraticExtensionData.trace_mixedEmbedding₂]; exact Automorphic.Tate.tr_embedding _) x
theorem integral_archMatrixCharacterTwist_eq (b : (Fin (n * n) → EE k) → ℂ) (y : G k n) : ∫ x, archMatrixCharacterTwist (b ∘ co) (-y.valᵀ) x = tE b (vec (glInfiniteComponent y).val) := by
  rw [tE, ← (volume_preserving_arrowCongr' finProdFinEquiv (MeasurableEquiv.refl (EE k)) (.id _)).integral_comp']
  refine integral_congr_ae (.of_forall fun x => ?_)
  have : ((-y.valᵀ).map GaussianFoundations.Ideles.arch * of x.curry).trace = -(co x ⬝ᵥ vec (glInfiniteComponent y).val) := by
    rw [dotProduct, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type_right, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    have h := finProdFinEquiv.symm_apply_apply (c, a)
    rw [co_apply, h, MatrixZetaIntegrals.vec, show (finProdFinEquiv (c, a)).divNat = c from congrArg Prod.fst h, show (finProdFinEquiv (c, a)).modNat = a from congrArg Prod.snd h, mul_comm (x _), ← neg_mul]
    exact congrArg (· * _) (map_neg GaussianFoundations.Ideles.arch (y.val c a))
  simp only [archMatrixCharacterTwist, this]
  rw [mul_comm, tr_eq, Real.fourierChar_apply, ee, ← Complex.exp_conj, map_neg]
  congr 2
  change _ = conj (2 * Real.pi * I * ((Algebra.trace ℝ (EE k) (co x ⬝ᵥ vec (glInfiniteComponent y).val) : ℝ) : ℂ))
  simp only [_root_.map_mul, conj_ofReal, conj_I, map_ofNat]; push_cast; ring
theorem mem_one_iff_mem_unitsOff {y : G k n} : y ∈ AdelicPrincipalCongruenceSet n 1 ↔ y ∈ Grand.Cusp.unitsOff n ∅ := by
  rw [Grand.Cusp.mem_unitsOff]
  refine ⟨fun h v _ => (h v).1, fun h v => ⟨h v (by simp), fun a b => ?_⟩⟩
  have := (((adelic_analysis_basis_statement k).nrm v ((gv v y).val a b)).2.2 (-(1 : Matrix _ _ _) a b)).2
  rw [Matrix.sub_apply, sub_eq_add_neg]
  refine this.trans (max_le (by simpa using (((adelicAnalysis_aux_three_holds k n).ko v (gv v y)).1 (h v (by simp)) a b).1) ?_)
  rw [one_apply]; split_ifs <;> simp
theorem power_eq (w : ℂ) (y : G k n) : Grand.Edge.power w y = exp (w * lnd y) := by simp [Grand.Edge.power, Steinberg.Base.detPos_eq]
theorem integral_del_matrixCharacter_dual {B : RealMat n n k → ℂ} (h : Bump B) {y : G k n} (hy : y ∈ Grand.Cusp.unitsOff n ∅) : ∫ x, archMatrixCharacterTwist (del B) (-y.valᵀ) x =
    ((2 * Real.pi * I) ^ n) ^ (2 * Fintype.card (k →+* ℂ)) * Grand.Edge.power 2 y * ∫ x, archMatrixCharacterTwist B (-y.valᵀ) x := by
  conv_rhs => rw [← eq_co B, integral_archMatrixCharacterTwist_eq, power_eq, ← s_CayleyRelation_St_nrm k n 1 y (mem_one_iff_mem_unitsOff.2 hy)]
  rw [del, integral_archMatrixCharacterTwist_eq, (s_CayleyRelation_St_tDe k n _ (testFunction_of_bump h).1 (testFunction_of_bump h).2.1).2.2.2]
  congr 3
  refine congrArg Matrix.det (Matrix.ext fun a c => ?_)
  have h := finProdFinEquiv.symm_apply_apply (a, c)
  rw [of_apply, MatrixZetaIntegrals.vec, show (finProdFinEquiv (a, c)).divNat = a from congrArg Prod.fst h, show (finProdFinEquiv (a, c)).modNat = c from congrArg Prod.snd h]

theorem arch_eq (y : GL (Fin n) (EE k)) : RamanujanBound.Cusp.Spectrum.archGL y = jE y :=
  have C := adelicAnalysis_aux_three_holds k n
  C.ext _ _ ((RamanujanBound.Cusp.Spectrum.compArch_archGL y).trans (C.jE y).1.symm) fun v => (RamanujanBound.Cusp.Spectrum.comp_archGL y).trans ((C.jE y).2 v).symm
variable [AdeleTopologyProperties k]
theorem zInf_eq (b : (Fin (n * n) → EE k) → ℂ) (s : ℂ) (φ : G k n → ℂ) (g : G k n) : zInf (b ∘ co) s φ g =
    ∫ y in AdelicPrincipalCongruenceSet n 1, b (vec (glInfiniteComponent y).val) * φ (g * jE (glInfiniteComponent y)) * exp ((s + ((n : ℂ) - 1) / 2) * lnd y) ∂Measure.haar := by
  rw [show AdelicPrincipalCongruenceSet n 1 = ((Grand.Cusp.unitsOff n ∅ : Subgroup (G k n)) : Set (G k n)) from Set.ext fun _ => mem_one_iff_mem_unitsOff]
  simp only [zInf, power_eq, arch_eq, mul_right_comm _ (exp _)]
  rfl
theorem cont {φ : G k n → ℂ} (c : Continuous φ) (g : G k n) : Continuous fun y => φ (g * jE (glInfiniteComponent y)) :=
  c.comp (continuous_const.mul ((adelicAnalysis_aux_three_holds k n).cont.2.1.comp (adelicAnalysis_aux_three_holds k n).cont.1))
theorem zInf_del {B : RealMat n n k → ℂ} (h : Bump B) {φ : G k n → ℂ} (c : Continuous φ) {l} (w : HasWeakInfinitesimalCharacter φ l) (s : ℂ) (g : G k n) :
    zInf (del B) s φ g = ((∑ σ, l σ).map fun z => (s - 1 + z) * (s - 2 + z)).prod * zInf B (s - 2) φ g := by
  have C := adelicAnalysis_aux_three_holds k n
  have e : ∀ y : G k n, (∀ v, gv v (1 * y) = gv v 1) → jE (glInfiniteComponent y) = y := fun y h => C.ext _ _ (C.jE _).1 fun v => by simpa [(C.jE _).2 v] using (h v).symm
  have hW : HasWeakInfinitesimalCharacter (fun y => φ (g * jE (glInfiniteComponent y))) l := fun σ => ⟨(w σ).1, fun i μ m β x y t => by
    simpa only [ArchimedeanModels.GodementJacquetIntegralLeft, _root_.map_mul, e _ ((cayley_relation_godement_jacquet k n σ).1 i 1 _).2, mul_assoc g] using (w σ).2.1 i μ m β x (g * jE (glInfiniteComponent y)) t,
    fun i a b μ m β x y t => by
    simpa only [ArchimedeanModels.GodementJacquetIntegralLeft, _root_.map_mul, e _ ((cayley_relation_godement_jacquet k n σ).2 i a b 1 _).2, mul_assoc g] using (w σ).2.2 i a b μ m β x (g * jE (glInfiniteComponent y)) t⟩
  have f := (Proofs₂.CayleyDeltaRecursion.fold s_DeterminantOperators_St_DsT s_CayleyRelation_St_step 1 _ l (cont c g) hW s (testFunction_of_bump h) _ (Finset.nodup_toList Finset.univ)).2 0 fun _ _ => rfl
  conv_rhs => rw [← eq_co B, zInf_eq]
  rw [show ((0 : (k →+* ℂ) → ℕ) + fun τ => if τ ∈ (Finset.univ : Finset (k →+* ℂ)).toList then 2 else 0) = fun _ => 2 by funext τ; simp, Finset.prod_map_toList,
    ← ProductSquaredCayleyOperator, ← Multiset.prod_sum] at f
  rw [del, zInf_eq]
  convert f using 2
  · simp [A1, sP]
  · exact congrArg _ (map_sum (Multiset.mapAddMonoidHom _) l _)
  · refine setIntegral_congr_fun (s_CayleyRelation_St_dsC k n 1 ∅).1.isOpen.measurableSet fun y hy => ?_
    simp only
    rw [s_CayleyRelation_St_nrm k n 1 y hy, mul_div_assoc, ← Complex.exp_sub]
    congr 2; ring
theorem zInf_ne {φ : G k n → ℂ} (c : Arcs.Bc φ) {g : G k n} (h : φ g ≠ 0) (s : ℂ) : ∃ B, Bump B ∧ zInf B s φ g ≠ 0 := by
  obtain ⟨δ, hδ, hs⟩ := Proofs₂.CayleyInvertibleBallTestFunction.unitBall (k := k) (n := n)
  obtain ⟨b, hb, -, w, hw⟩ := Proofs₂.CayleyInvertibleBallTestFunction.core' (adelicAnalysis_aux_three_holds k n) (reduction_theory_aux_two k n) (adelic_analysis_logarithm_statement k) (fun y => φ (g * jE (glInfiniteComponent y)))
    ⟨cont c.1 g, c.2.imp fun _ h _ => h _⟩ (by simpa using h) 1 (fun v => by simp) (fun y x e => by
      have : glInfiniteComponent y = 1 := by simpa [sub_eq_zero] using e.1
      simp [this]) (s_CayleyRelation_St_dsC k n 1 ∅).1.isOpen.measurableSet δ hδ
  have B := bump_comp_iff_testFunction.2 (Proofs₂.CayleyInvertibleBallTestFunction.tf b hb hs)
  refine ⟨_, Arcs.BoundAtInfinity.bump_archMatrixCharacter_of_bump (Arcs.BoundAtInfinity.bump_tw B (w - (n - 1) / 2 - s)) 0, ?_⟩
  rw [← Arcs.BoundAtInfinity.zInf_tw, show ∀ B : RealMat n n k → ℂ, archMatrixCharacterTwist B 0 = B from fun B => funext fun x => by simp [archMatrixCharacterTwist], zInf_eq, sub_add_cancel]
  exact hw

open GeneralLinearForms.AdaptedFunctions in
theorem wi {f : Form k} {φ} (hCl : WhittakerRays.InCuspidalClass f φ) (c : Continuous φ) {l : (k →+* ℂ) → Multiset ℂ}
    (hI : ∀ σ, ∃ g : Form k, ConverseTheoremPreliminaries.Same f g ∧ RamanujanSelberg.HasInfinitesimalCharacter σ g.φ (l σ)) : HasWeakInfinitesimalCharacter φ l := by
  have key : ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (P : AdelicFactorPlace k 𝕜) σ, P.Inf → P.InfinitesimalCharacterCompatible σ → (l σ).card = f.n ∧ DeterminantOperators.WAt P.j φ (l σ) := by
    intro 𝕜 _ _ _ P σ p1 p2
    obtain ⟨ν, hν⟩ := (haar_measure_and_test_functions_exist 𝕜 f.n).1
    obtain ⟨g', h1, h2⟩ := hI σ
    have h := (globalArchimedeanVectors_kil_holds k 𝕜 P f ν _ p1 hν).2.1 g' φ h1 ((p2 _ _ _).1 h2) hCl
    exact ⟨h.1, (((archimedean_bounds_aux_one 𝕜 f.n ν _ P.j φ _ hν).2 h).2 fun x => c.comp (continuous_const.mul (poincare_parseval_aux_one k 𝕜 P f.n).cont.1)).2.2.2⟩
  have pcI := s_PoincareParseval_St_pcI
  refine fun σ => ⟨?_, fun e => ?_, fun e he hx => ?_⟩
  · rcases (s_CayleyRelation_St_exE k σ).2.2 with ⟨⟨e⟩⟩ | ⟨e, e1, e2⟩
    · obtain ⟨P, p1, p2, -⟩ := (pcI k _ σ rfl).1 e
      exact (key ℝ P σ p1 p2).1
    · obtain ⟨P, p1, p2, -⟩ := (pcI k _ σ rfl).2 e e1 e2
      exact (key ℂ P σ p1 p2).1
  · obtain ⟨P, p1, p2, p3⟩ := (pcI k _ σ rfl).1 e
    exact p3 _ ▸ (key ℝ P σ p1 p2).2
  · obtain ⟨P, p1, p2, p3⟩ := (pcI k _ σ rfl).2 e he hx
    exact p3 _ ▸ (key ℂ P σ p1 p2).2

end GeneralLinearForms.Growth.Shift
