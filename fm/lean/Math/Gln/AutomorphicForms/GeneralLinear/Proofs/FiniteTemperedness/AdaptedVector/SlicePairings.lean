import Gln.AutomorphicForms.GeneralLinear.Proofs.FiniteTemperedness.AdaptedVector.MeanLowerBound
import Gln.AutomorphicForms.GeneralLinear.Proofs.FiniteTemperedness.AdaptedVector.PolynomialExponentialBound
import Gln.AutomorphicForms.GeneralLinear.Proofs.FiniteTemperedness.LocalFunctionalEquation.Lemmas

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.FiniteTemperedness_good
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.AdelicAnalysis GeneralLinearForms.LocalZetaFunction

open GeneralLinearForms.Proofs₂.TorusLaurentExpansion GeneralLinearForms.Proofs₂.FactorisationAtPlaces

variable {k : Type} [Field k] [NumberField k] {n m : ℕ} {v : Pl k}

open scoped Matrix.Norms.Operator in
theorem near_on {S : Finset (Pl k)} {M : (Ad k)ˣ} {y : G k n} (h : Near (S : Set (Pl k)) 0 M y) : IsTrivialOffPlaces S y := ⟨Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 h.1)), h.2.1⟩

theorem lev_v {S : Set (Pl k)} {M : (Ad k)ˣ} {φ : G k n → ℂ} (h : Lev Set.univ M φ) : Lev S M φ := fun y g hy => h y g ⟨hy.1, fun u hu => absurd (Set.mem_univ u) hu, hy.2.2⟩

variable [AdeleTopologyProperties k]

theorem loc (B : St_base) (h4 : MirabolicExpansion.CoefficientFourierRelation) (hfkl : LocalWhittakerFactorHasLevel) {f : Form k} {ψ} (hCl : InCuspidalClass f ψ) {c : k} (hc : c ≠ 0) {w κ} (hF : WhittakerFactorsAtPlace₂ v c ψ w κ) {t : v.adicCompletion k} (hL : HasLevelAlong v (finitePlaceEmbedding v) t ψ) :
    w ≠ 0 ∧ IsLocalWhittakerType v c w ∧ IsRightCongruenceInvariant t w ∧ w ∈ LocalFunctionSpan v c f t := by
  have C := B.cmp k f.n
  have hCl' := hCl
  obtain ⟨hcf, -, M, -, hM⟩ := hCl'
  obtain ⟨g₀, hg⟩ := Function.ne_iff.1 (GeneralLinearForms.Proofs₂.TemperednessLocalFunctionalEquation.fourierCoeff_ne_zero_of_isCuspForm h4 B.cusp hc hcf)
  rw [hF.1] at hg
  have h1 : w (gv v g₀) ≠ 0 := left_ne_zero_of_mul hg
  have h2 : κ g₀ ≠ 0 := right_ne_zero_of_mul hg
  have hy : gv v (g₀ * finitePlaceEmbedding v (gv v g₀)⁻¹) = 1 := by rw [map_mul, (C.jF v _).2.1, mul_inv_cancel]
  have e : ∀ x, lw v c ψ (g₀ * finitePlaceEmbedding v (gv v g₀)⁻¹) x = w x * κ g₀ := fun x => by
    unfold AdaptedFunctions.lw; rw [hF.1, map_mul, hy, one_mul, (C.jF v _).2.1, hF.2, hF.2]
  refine ⟨fun h => h1 (congrFun h _), (hfkl k v _ c ψ w κ M hcf.cont (fun γ g _ => hcf.inv γ g) hM hF fun h => h2 (congrFun h _)).1, fun x hx g => ?_, ?_⟩
  · apply mul_right_cancel₀ h2
    rw [← e, ← e]
    unfold AdaptedFunctions.lw
    rw [map_mul, ← mul_assoc, ← (B.co1 k f.n c).rt 0 ψ (finitePlaceEmbedding v x), show (fun z => ψ (z * finitePlaceEmbedding v x)) = ψ from funext (hL x hx)]
  · have : w = (κ g₀)⁻¹ • lw v c ψ (g₀ * finitePlaceEmbedding v (gv v g₀)⁻¹) := by
      funext x; rw [Pi.smul_apply, e, smul_eq_mul]; field_simp
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨ψ, _, hCl, hL, hy, rfl⟩)

theorem proj (B : St_base) {A φ : G k m → ℂ} (hφ : IsCuspForm φ) (ε : G k m →₀ ℂ) (h1 : act ε (fun _ => 1) = fun _ => 1) (c : Continuous A) (ne : ConverseTheoremPreliminaries.IsUnipotentEquivariant₃ 1 A) (hi : Integrable A (qm k m 0))
    (h : ∀ y ∈ ε.support, ∀ g, A (g * y) = A g) : ∫ g, A g * act ε φ g ∂qm k m 0 = ∫ g, A g * φ g ∂qm k m 0 := by
  obtain ⟨C0, hC0⟩ := hφ.bdd
  have iq : IsInvariantRationalUnipotentFromRow 0 fun g => A g * φ g := fun γ g hγ => by
    have m1 := ((B.mat k m).map (Ad k) (algebraMap k (Ad k))).2.2.2 γ
    show A (rat γ * g) * φ (rat γ * g) = _
    rw [ne (rat γ) g (((B.mat _ m).z0 _).1.2 (m1.2.2.1 0 hγ)), show sup 0 (rat γ : G k m) = _ from m1.2.1 0, ← map_mul, (B.psi k).2.2.2.1, one_mul]
    exact congrArg _ (hφ.inv γ g)
  have hi' : Integrable (fun g => A g * φ g) (qm k m 0) := hi.mul_bdd hφ.cont.aestronglyMeasurable (Eventually.of_forall hC0)
  have R := rtC B.trans B.right (Ψ := fun g => A g * φ g) (c.mul hφ.cont).measurable iq
  have e : ∀ g, A g * act ε φ g = ∑ y ∈ ε.support, ε y * (A (g * y) * φ (g * y)) := fun g => by
    unfold act Finsupp.sum
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y hy => by rw [h y hy]; ring
  simp only [e]
  rw [integral_finsetSum _ fun y _ => ((R y).1.2 hi').const_mul _]
  have s1 : ∑ y ∈ ε.support, ε y = 1 := by simpa [act, Finsupp.sum] using congrFun h1 1
  simp only [integral_const_mul]
  rw [Finset.sum_congr rfl fun y _ => congrArg (ε y * ·) (R y).2, ← Finset.sum_mul, s1, one_mul]

theorem hyp (B : St_base) (h4 : MirabolicExpansion.CoefficientFourierRelation) (hfkl : LocalWhittakerFactorHasLevel) (hP : GlobalIntegralFactorisation₂) (hwh : ConverseTheoremPreliminaries.WhittakerReplacementInIntegral) (heM : ClassAdmissibility.St_eM) (hclA : ClassAdmissibility.ClassFiniteTranslateCombination) (hlev : LevelIffLocalLevel) (hssm : FiniteTemperedness.LevelVectorSumOfSimpleVectors)
    (hj : Continuous (finitePlaceEmbedding v : GL (Fin m) (v.adicCompletion k) → G k m)) {ϖ : (v.adicCompletion k)ˣ} {t : v.adicCompletion k} (hl : LabelledPrincipalSeries.IsUniformiserAndLevel v ϖ t) {D : ℕ}
    {W : GL (Fin (m + 1)) (v.adicCompletion k) → ℂ} (W1 : IsLocalWhittakerType v 1 W) (W2 : IsRightCongruenceInvariant t W) (W3 : Sp ϖ D W) {h : 0 < m} {φ : G k m → ℂ} {hφ : IsCuspForm φ} (hCl : InCuspidalClass ⟨m, h, φ, hφ⟩ φ)
    {r : ℝ} (hE : ∀ ψ w κ, InCuspidalClass ⟨m, h, φ, hφ⟩ ψ → WhittakerFactorsAtPlace₂ v (-1) ψ w κ → EventuallyRecurrentNoZeroInDisc r (AdaptedFunctions.cf v ϖ W w))
    {b : G k m → ℂ} (b1 : Continuous b) (b2 : ∀ x h, b (h * finitePlaceEmbedding v x) = b h)
    (b3 : ∀ y g, Uni y → psi (algebraMap k (Ad k) 1 * ev v (sup 0 (gv v y))) * b (y * g) = psi (algebraMap k (Ad k) 1 * sup 0 y) * b g)
    (hi : ∀ j, Integrable (fun g => fj W j (gv v g) * b g) (qm k m 0)) :
    ∃ w ∈ LocalFunctionSpan v (-1) ⟨m, h, φ, hφ⟩ t, EventuallyRecurrentNoZeroInDisc r (AdaptedFunctions.cf v ϖ W w) ∧ ∀ j, ∫ g, fj W j (gv v g) * b g * φ g ∂qm k m 0 = AdaptedFunctions.cf v ϖ W w j := by
  have C := B.cmp k m
  obtain ⟨M, -, hM, -⟩ := GeneralLinearForms.Proofs₂.LocalZetaFourierTransformCutoff.exists_idele_with_components₂ (B.bas k) 1 {v} (Function.update (β := fun u : Pl k => u.adicCompletion k) (fun _ => 1) v t) fun u hu => by
    rw [Finset.mem_singleton.1 hu, Function.update_self]; exact hl.2.1
  have hM : pv v M.val = t := by rw [hM v (Finset.mem_singleton_self v), Function.update_self]
  have hCl' := hCl
  obtain ⟨-, -, M', -, hM'⟩ := hCl'
  obtain ⟨ε, e1, e2, e3⟩ := heM k m {v} M M'
  have e4 : Lev {v} M (act ε φ) := by simpa using (e2 φ (lev_v hM')).1
  obtain ⟨N, ψ, hs, hψ⟩ : ∃ (N : ℕ) (ψ : Fin N → G k m → ℂ), act ε φ = ∑ r, ψ r ∧ ∀ r, InCuspidalClass ⟨m, h, φ, hφ⟩ (ψ r) ∧ IsSimpleVector v M (ψ r) ∧ ∀ c : k, c ≠ 0 → ∃ w κ, WhittakerFactorsAtPlace₂ v c (ψ r) w κ := by
    by_cases h0 : act ε φ = 0
    · exact ⟨0, Fin.elim0, by simp [h0], fun r => r.elim0⟩
    · exact hssm k v ⟨m, h, φ, hφ⟩ _ M (hclA k ⟨m, h, φ, hφ⟩ φ {v} ε hCl (fun y hy => near_on (e1 y hy)) h0) (by rw [hM]; exact hl.2.2.le) e4
  choose w κ hF using fun r => (hψ r).2.2 (-1) (by simp)
  have L := fun r => loc B h4 hfkl (hψ r).1 (by simp) (hF r) (t := t) (by rw [← hM]; exact (hlev k v m M _).1 (hψ r).2.1.1)
  have hc : ∀ r, IsCuspForm (ψ r) := fun r => (hψ r).1.1
  choose z hz using fun r => pair B hP hwh hj hl.1 hl.2.1 (hc r) (hF r) (L r).1 (L r).2.1 (L r).2.2.1 b1 b2 b3
  have ec := adaptedCoeff_sum_smul B hl.2.1 W3 W2 w (fun r => (L r).2.2.1) z
  refine ⟨∑ r, z r • w r, Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (L r).2.2.2, ?_, fun j => ?_⟩
  · rw [funext ec]
    exact ev0_sum _ _ _ fun r => hE _ _ _ (hψ r).1 (hF r)
  have f1 := wh_fj_of_wh B W1 j
  have f2 := lt_fj_of_lt B W2 j
  rw [← proj B (A := fun g => fj W j (gv v g) * b g) hφ ε (e3 _ fun _ _ _ => rfl) (((f2.cont B hl.2.1).comp (C.cont.2.2 v)).mul b1) (fun y g hy => ?_) (hi j) fun y hy g => ?_, hs, ec]
  · simp only [Finset.sum_apply, Finset.mul_sum]
    rw [integral_finsetSum _ fun r _ => ?_]
    · exact Finset.sum_congr rfl fun r _ => by rw [← localZeta_mul_eq_coeff B hl.1 W3]; exact hz r _ f1 f2 (hi j)
    · obtain ⟨C0, hC0⟩ := (hc r).bdd
      exact (hi j).mul_bdd (hc r).cont.aestronglyMeasurable (Eventually.of_forall hC0)
  · show fj W j (gv v (y * g)) * b (y * g) = _ * (fj W j (gv v g) * b g)
    rw [map_mul, f1 _ _ (unipotent_localComponent₄ B hy)]
    linear_combination fj W j (gv v g) * b3 y g hy
  · refine (hlev k v m M fun g => fj W j (gv v g) * b g).2 (fun x hx g => ?_) y g (by simpa using e1 y hy)
    beta_reduce
    rw [b2, map_mul, (C.jF v _).2.1, f2 x (hM ▸ hx)]

end GeneralLinearForms.Proofs₂.FiniteTemperedness_good
