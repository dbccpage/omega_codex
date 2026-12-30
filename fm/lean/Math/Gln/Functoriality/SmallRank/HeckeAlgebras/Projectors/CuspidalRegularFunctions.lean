import Gln.Functoriality.SmallRank.HeckeAlgebras.Projectors.CosetSums
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.AscentDescent
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.SmoothRepresentations
import Gln.Functoriality.SmallRank.PadicGroups.Characters.GeneralLinearGroup
section
open scoped Topology Classical
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
noncomputable section
namespace UnitaryBaseChange.CosetSumOperator
def CuspidalHeckeFunctionExistence : Prop := SimpleTraceFormula.SupercuspidalCoefficients → ∀ (F : Type) [Field F] [NumberField F] (v : Pl F) (n : ℕ) (σ : Rp (GLv (Fin n) v))
  (J : Subgroup (GLv (Fin n) v)), 0 < n → AutomorphicRepresentationsGL.SC σ → SymplecticTransfer.Admis σ.π → IsOpen (J : Set (GLv (Fin n) v)) → J ≤ SymplecticTransfer.IntegralGLSubgroup v (Fin n) →
  ∃ f : GLv (Fin n) v → ℂ, (∀ k ∈ J, ∀ x, f (k * x) = f x) ∧ IsFiniteCosetFunction J f ∧ (∀ y ∈ fx σ J, Tq J σ f y = y) ∧
    ∀ (s : Finset (GLv (Fin n) v)) (a : GLv (Fin n) v → ℂ), SimpleTraceFormula.CuspLoc fun g => ∑ h ∈ s, a h * f (h * g)
def IwahoriDoubleCosetSeparable : Prop := ∀ (F : Type) [Field F] [NumberField F] (v : Pl F) (n : ℕ) (a : Fin n → ℤ), StrictAnti a →
  ∀ g ∈ DoubleCosetSet₃ (AutomorphicRepresentationsGL.Iw v n) (SymplecticTransfer.tμ _ v a), g.val.charpoly.Separable
end UnitaryBaseChange.CosetSumOperator
end
end
section
open scoped Topology Classical
open MeasureTheory
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.CosetSumOperator
open SimpleTraceFormula.SmoothConvolutionOperator
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} {f : GLv (Fin n) v → ℂ}
theorem int_N (hf : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ f) (c : Fin n) [MeasurableSpace (SimpleTraceFormula.MaximalUnipotentRadical v c)] [BorelSpace (SimpleTraceFormula.MaximalUnipotentRadical v c)]
    (ν : Measure (SimpleTraceFormula.MaximalUnipotentRadical v c)) [ν.IsHaarMeasure] (x y : GLv (Fin n) v) :
    Integrable (fun u : SimpleTraceFormula.MaximalUnipotentRadical v c => f (x * u.1 * y)) ν := by
  have hcl : IsClosed (SimpleTraceFormula.MaximalUnipotentRadical v c : Set (GLv (Fin n) v)) := SymplecticTransfer.isClosed_unipotentRadicalGL _
  have e : Topology.IsClosedEmbedding (fun u : SimpleTraceFormula.MaximalUnipotentRadical v c => x * u.1 * y) :=
    ((Homeomorph.mulLeft x).trans (Homeomorph.mulRight y)).isClosedEmbedding.comp hcl.isClosedEmbedding_subtypeVal
  exact (hf.1.continuous.comp e.continuous).integrable_of_hasCompactSupport (hf.2.comp_isClosedEmbedding e)
theorem cusp_sum {ι : Type} (s : Finset ι) (c : ι → ℂ) (H : ι → GLv (Fin n) v → ℂ) (h : ∀ i ∈ s, SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (H i))
    (hc : ∀ i ∈ s, SimpleTraceFormula.CuspLoc (H i)) : SimpleTraceFormula.CuspLoc fun g => ∑ i ∈ s, c i * H i g := fun b hb _ _ ν hν x y => by
  rw [integral_finsetSum _ fun i hi => (int_N (h i hi) b ν x y).const_mul _]
  exact Finset.sum_eq_zero fun i hi => by rw [integral_const_mul, hc i hi b hb ν hν x y, mul_zero]
theorem cusp_left (hf : SimpleTraceFormula.CuspLoc f) (h : GLv (Fin n) v) : SimpleTraceFormula.CuspLoc fun g => f (h * g) := fun b hb _ _ ν hν x y => by
  have := hf b hb ν hν (h * x) y
  simpa only [mul_assoc] using this
theorem locallyConstantCompact_sum₃ [MeasurableSpace (GLv (Fin n) v)] [SimpleTraceFormula.LG (GLv (Fin n) v)] {ι : Type} (s : Finset ι) (c : ι → ℂ) (H : ι → GLv (Fin n) v → ℂ) (h : ∀ i ∈ s, SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (H i)) :
    SimpleTraceFormula.IsLocallyConstantCompactSupport₂ fun g => ∑ i ∈ s, c i * H i g := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨IsLocallyConstant.const 0, HasCompactSupport.zero⟩
  | insert i s hi ih =>
    have := IsLocallyConstantCompactSupport.lin (h i (by simp)) (ih fun j hj => h j (by simp [hj])) (c i)
    convert this using 1
    funext g
    simp [Finset.sum_insert hi]
theorem detValuation_eq_zero_of_mem_integralGL {k : GLv (Fin n) v} (hk : k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n)) : SimpleTraceFormula.SupercuspidalOrbitalVanishing.vd k = 0 :=
  SimpleTraceFormula.SupercuspidalOrbitalVanishing.detValuation_eq_iff.2 (by simpa using (SymplecticTransfer.mem_integralGL_iff_norm_det.1 hk).2)
theorem mul_integral_mem_fundamentalSet_iff (hn : 0 < n) {k : GLv (Fin n) v} (hk : k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n)) (x) : x * k ∈ SimpleTraceFormula.GLUniformizerDomain v n ↔ x ∈ SimpleTraceFormula.GLUniformizerDomain v n := by
  rw [SimpleTraceFormula.SupercuspidalOrbitalVanishing.mem_glUniformizerDomain_iff hn, SimpleTraceFormula.SupercuspidalOrbitalVanishing.mem_glUniformizerDomain_iff hn, SimpleTraceFormula.SupercuspidalOrbitalVanishing.detValuation_mul, detValuation_eq_zero_of_mem_integralGL hk, add_zero]
theorem integral_mul_mem_fundamentalSet_iff (hn : 0 < n) {k : GLv (Fin n) v} (hk : k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n)) (x) : k * x ∈ SimpleTraceFormula.GLUniformizerDomain v n ↔ x ∈ SimpleTraceFormula.GLUniformizerDomain v n := by
  rw [SimpleTraceFormula.SupercuspidalOrbitalVanishing.mem_glUniformizerDomain_iff hn, SimpleTraceFormula.SupercuspidalOrbitalVanishing.mem_glUniformizerDomain_iff hn, SimpleTraceFormula.SupercuspidalOrbitalVanishing.detValuation_mul, detValuation_eq_zero_of_mem_integralGL hk, zero_add]
variable {ρ : Rp (GLv (Fin n) v)} {J : Subgroup (GLv (Fin n) v)} {l : ρ.Y →ₗ[ℂ] ℂ} {y : ρ.Y}
theorem fW_mul_right_of_mem (hn : 0 < n) (hJ : J ≤ SymplecticTransfer.IntegralGLSubgroup v (Fin n)) (hl : ∀ k ∈ J, ∀ y, l (ρ.π k y) = l y) {k} (hk : k ∈ J) (x) :
    SimpleTraceFormula.fW ρ l y (x * k) = SimpleTraceFormula.fW ρ l y x := by
  unfold SimpleTraceFormula.fW
  by_cases m : x ∈ SimpleTraceFormula.GLUniformizerDomain v n
  · rw [if_pos ((mul_integral_mem_fundamentalSet_iff hn (hJ hk) x).2 m), if_pos m, mul_inv_rev, map_mul, Module.End.mul_apply, hl _ (inv_mem hk)]
  · rw [if_neg (mt (mul_integral_mem_fundamentalSet_iff hn (hJ hk) x).1 m), if_neg m]
theorem fW_mul_left_of_mem (hn : 0 < n) (hJ : J ≤ SymplecticTransfer.IntegralGLSubgroup v (Fin n)) (hy : y ∈ fx ρ J) {k} (hk : k ∈ J) (x) :
    SimpleTraceFormula.fW ρ l y (k * x) = SimpleTraceFormula.fW ρ l y x := by
  unfold SimpleTraceFormula.fW
  by_cases m : x ∈ SimpleTraceFormula.GLUniformizerDomain v n
  · rw [if_pos ((integral_mul_mem_fundamentalSet_iff hn (hJ hk) x).2 m), if_pos m, mul_inv_rev, map_mul, Module.End.mul_apply,
      (InertHeckeOperators.mem_fixedVectors_iff₄ ρ).1 hy _ (inv_mem hk)]
  · rw [if_neg (mt (integral_mul_mem_fundamentalSet_iff hn (hJ hk) x).1 m), if_neg m]
theorem projector_cuspidal : CuspidalHeckeFunctionExistence := by
  intro hS F _ _ v n σ J hn hσ hA ho hJ
  let : MeasurableSpace (GLv (Fin n) v) := borel _
  have : BorelSpace (GLv (Fin n) v) := ⟨rfl⟩
  have : SimpleTraceFormula.LG (GLv (Fin n) v) := SimpleTraceFormula.locallyCompactGroup_generalLinear
  obtain ⟨μ, hμ⟩ : ∃ μ : Measure (GLv (Fin n) v), SimpleTraceFormula.IsTwoSidedHaarMeasure μ := SimpleTraceFormula.exists_isTwoSidedHaarMeasure_generalLinear
  obtain ⟨-, -, -, -, e, e0, H⟩ := (hS F v n μ hn).2 σ hσ
  have hc : IsCompact (J : Set (GLv (Fin n) v)) :=
    SymplecticTransfer.integralGLSubgroup_compact.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ ho) hJ
  have hs : SymplecticTransfer.Smooth σ.π := hA.1
  obtain ⟨W, fdW, hW⟩ := hA.2 J ho
  have : FiniteDimensional ℂ (fx σ J) := Submodule.finiteDimensional_of_le (S₂ := W) fun y hy => hW y ((InertHeckeOperators.mem_fixedVectors_iff₄ σ).1 hy)
  obtain ⟨d, Y, L, hY, hL, hsum⟩ := dual_sys μ ho hc hs
  have hm : (μ.real J : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (ENNReal.toReal_pos (ho.measure_pos μ ⟨1, one_mem _⟩).ne' hc.measure_lt_top.ne).ne'
  set m : ℂ := (μ.real J : ℂ) with hmdef
  let Hi : Fin d → GLv (Fin n) v → ℂ := fun i => SimpleTraceFormula.fW σ (L i) (Y i)
  have sml : ∀ i, SimpleTraceFormula.IsSmoothFunctional₂ σ (L i) := fun i =>
    Filter.mem_of_superset (ho.mem_nhds (one_mem J)) fun k hk y => hL i k hk y
  have lcc : ∀ i, SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (Hi i) := fun i => (H (L i) (Y i) (sml i)).1
  have csp : ∀ i, SimpleTraceFormula.CuspLoc (Hi i) := fun i => (H (L i) (Y i) (sml i)).2.1
  have fsi : ∀ i, IsFiniteCosetFunction J (Hi i) := fun i => Fs_of_LCC_of_right_invariant ho (lcc i) fun k hk x => fW_mul_right_of_mem hn hJ (hL i) hk x
  let f : GLv (Fin n) v → ℂ := ∑ i, (m / e) • Hi i
  have hf : f = fun g => ∑ i, (m / e) * Hi i g := by
    funext g
    simp [f, Finset.sum_apply]
  have lf : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ f := by rw [hf]; exact locallyConstantCompact_sum₃ _ _ Hi fun i _ => lcc i
  have cf : SimpleTraceFormula.CuspLoc f := by rw [hf]; exact cusp_sum _ _ Hi (fun i _ => lcc i) fun i _ => csp i
  have ft : ∀ i ∈ (Finset.univ : Finset (Fin d)), IsFiniteCosetFunction J ((m / e) • Hi i) := fun i _ => (fsi i).smul _
  refine ⟨f, fun k hk x => ?_, fs_sum _ ft, fun y hy => ?_, fun s a => ?_⟩
  · rw [hf]
    exact Finset.sum_congr rfl fun i _ => by simp only [Hi, fW_mul_left_of_mem hn hJ (hY i) hk x]
  · show Tq J σ (∑ i, (m / e) • Hi i) y = y
    rw [cosetSumOp_sum _ ft, LinearMap.sum_apply]
    conv_rhs => rw [← hsum y hy]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [cosetSumOp_smul (fsi i), LinearMap.smul_apply]
    have h1 := integralOp_eq_smul_cosetSumOp (μ := μ) ho hc hs (fsi i) hy
    rw [(H (L i) (Y i) (sml i)).2.2.1 y] at h1
    have h2 : Tq J σ (Hi i) y = m⁻¹ • (e * L i y) • Y i := by
      rw [show (e * L i y) • Y i = m • Tq J σ (Hi i) y from h1, smul_smul, inv_mul_cancel₀ hm, one_smul]
    rw [h2, smul_smul, smul_smul]
    congr 1
    field_simp
  · refine cusp_sum s a (fun h g => f (h * g)) (fun h _ => ?_) fun h _ => cusp_left cf h
    simpa using IsLocallyConstantCompactSupport.left lf h⁻¹
end UnitaryBaseChange.CosetSumOperator
end
end
