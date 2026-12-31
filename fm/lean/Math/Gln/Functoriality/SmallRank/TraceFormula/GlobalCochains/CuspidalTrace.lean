import Gln.Functoriality.SmallRank.TraceFormula.GlobalCochains.TraceIdentity
import Gln.Functoriality.SmallRank.TraceFormula.GlobalCochains.ScalarTestFunctionTrace
import Gln.Functoriality.SmallRank.TraceFormula.GlobalCochains.KernelEntries
import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.Differentials
import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.HomotopyToIdentity
import Gln.Functoriality.SmallRank.RealGroups.SymmetricSpaces.Products
import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.LocalCalculus
import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.ChainDefect
import Gln.Functoriality.SmallRank.RealGroups.ChainMapKernels.Defs
import Gln.Functoriality.SmallRank.TraceFormula.MatrixLatticeDatum.ProductCoefficientSystem
import Gln.Functoriality.SmallRank.TraceFormula.GlobalCochains.DiagonalBlockSum
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula SymplecticTransfer EisensteinContinuation.N S
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ}
attribute [local instance] complexPlaceLinearOrder
namespace S
theorem ker_cont {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] {w : (SymmetricComplexGL N).CoefficientSystem δ} {k : GC N → CochainMatrix N δ}
    (hk : Ker w k) : Continuous k := by
  refine continuous_pi fun P => continuous_pi fun Q => continuous_iff_continuousAt.2 fun x => ?_
  obtain ⟨F, hF, hev⟩ := hk.sm P Q x
  exact (hF.continuous.continuousAt.comp Units.continuous_val.continuousAt).congr (hev.mono fun y hy => hy.symm)
theorem aB_cont {δ : (A0 E n).I → Type} [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)]
    {w : ∀ i, (SymmetricComplexGL (n + 1)).CoefficientSystem (δ i)} {B : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (δ i)} (hB : ∀ i, Ker (w i) (B i)) :
    Continuous (aB w B) ∧ HasCompactSupport (aB w B) := by
  refine ⟨continuous_finset_prod _ fun i _ =>
    ((continuous_const.matrix_mul (ker_cont (hB i))).matrix_trace).comp (continuous_apply i), ?_⟩
  refine HasCompactSupport.intro (isCompact_univ_pi fun i => (hB i).cs) fun x hx => ?_
  simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hx
  obtain ⟨i, hi⟩ := hx
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp [fk, image_eq_zero_of_notMem_tsupport hi]
end S
def LocTr : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (d : LatticeDatumChoices E n) (l : AlgebraicWeight₂ (A0 E n))
  (μ : Measure (GC (n + 1))), μ.IsHaarMeasure →
  (∀ s : (A0 E n).I → Set (GC (n + 1)), (∀ i, MeasurableSet (s i)) → d.μG (Set.univ.pi s) = ∏ i, μ (s i)) →
  TwistedSetting (A0 E n) d.g (symP (n + 1) (A0 E n).I) (cfP l.hw) 1 (fun i g => (l.ξ i g).trace) →
  ∀ B : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (Fin (l.d i) × Fin (l.d i)),
    (∀ i, HtOne (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) μ (B i)) →
    haveI := d.lgH; S.TrA (cfP l.hw) d.g.μG (S.aB (fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) B)
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula SymplecticTransfer EisensteinContinuation.N S
attribute [local instance] complexPlaceLinearOrder
theorem exists_isP0 {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (d : LatticeDatumChoices E n) :
    ∃ P0 : (L2A d).E →L[ℂ] (L2A d).E, IsCuspidalProjection₂ d P0 := by
  haveI : CompleteSpace (cuspidalL2Submodule d) := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  exact ⟨(cuspidalL2Submodule d).starProjection, fun v => (cuspidalL2Submodule d).starProjection_apply_mem v,
    fun v hv => (cuspidalL2Submodule d).starProjection_eq_self_iff.2 hv, fun v => (cuspidalL2Submodule d).sub_starProjection_mem_orthogonal v⟩
set_option maxHeartbeats 1000000 in
theorem cuspTr'_of (hSR : StrRed) (hL : LocTr) : CuspTr' := by
  intro E _ _ n d l M i I μ hμ hprod hU hSet hH B φ Iθ Pc A hB hφ hIθ hPc hA T hT t ht
  haveI := d.lgH; haveI := d.lgF
  obtain ⟨I₀, hI₀, hact⟩ := hH.act
  obtain ⟨J, hJr, hJe, hJI⟩ := cuspIso E n d
  have hJI' : ∀ u, J (I₀ u) = Iθ (J u) := hJI I₀ Iθ hI₀ hIθ
  obtain ⟨P0, hP0⟩ := exists_isP0 d
  have hφ' : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (φ ∘ e0 E (n + 1)) :=
    ⟨hφ.1.comp_continuous (e0 E (n + 1)).continuous, hφ.2.comp_homeomorph (e0 E (n + 1)).toHomeomorph⟩
  have hKer : ∀ j, Ker (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw j)) (B j) := fun j => (hB j).1.1
  obtain ⟨hac, has⟩ := aB_cont hKer
  have hφi : Integrable (aB (fun j => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw j)) B) d.g.μG := by
    haveI := d.hG; exact hac.integrable_of_hasCompactSupport has
  have h1 := hSR E n d μ hμ hprod _ _ B (φ ∘ e0 E (n + 1)) Iθ Pc A T P0 t hKer hφ' hIθ hPc hP0 hA hT ht
  have h2 := trCusp d J hJr hJe I₀ Iθ hJI' _ hφi _ hφ' P0 hP0 h1
  have lg := TwistedTraceFormula.ProductIntegratedOperator.lgF d
  have h3 := trM d.g (cfP l.hw) eulerPoincareExists_holds eulerPoincare_casimir_eigenvalue eulerPoincare_homotopic_id eulerPoincare_decomposition lg hSet.th hI₀ hac has hφi
    (hL E n d l μ hμ hprod hSet B hB) hφ' h2
  rw [h3]
  exact (finiteRankTrace_eq_of_intertwiner d.g (cfP l.hw) eulerPoincareExists_holds eulerPoincare_casimir_eigenvalue eulerPoincare_homotopic_id lg hSet.th hI₀ hH hact hφ').symm
end TwistedTraceFormula
end
end
section
open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S
open UnitaryBaseChange UnitaryBaseChange.SP
section pm
variable {I : Type} [Fintype I] [DecidableEq I] {X : I → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
theorem pm_update_apply (F : ∀ i, Matrix (X i) (X i) ℂ) (i0 : I) (C : Matrix (X i0) (X i0) ℂ) (a b : ∀ i, X i) :
    pm (Function.update F i0 C) a b = C (a i0) (b i0) * ∏ i ∈ Finset.univ.erase i0, F i (a i) (b i) := by
  rw [piKronecker_apply₂, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i0), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
theorem sum_pm_update (F : ∀ i, Matrix (X i) (X i) ℂ) (i0 : I) {J : Type} (s : Finset J)
    (C : J → Matrix (X i0) (X i0) ℂ) :
    ∑ j ∈ s, pm (Function.update F i0 (C j)) = pm (Function.update F i0 (∑ j ∈ s, C j)) := by
  ext a b
  simp only [Matrix.sum_apply, pm_update_apply, Finset.sum_mul]
theorem pm_update_add (F : ∀ i, Matrix (X i) (X i) ℂ) (i0 : I) (C C' : Matrix (X i0) (X i0) ℂ) :
    pm (Function.update F i0 C) + pm (Function.update F i0 C') = pm (Function.update F i0 (C + C')) := by
  ext a b; simp only [Matrix.add_apply, pm_update_apply, add_mul]
theorem pm_upd_neg (F : ∀ i, Matrix (X i) (X i) ℂ) (i0 : I) (C : Matrix (X i0) (X i0) ℂ) :
    -pm (Function.update F i0 C) = pm (Function.update F i0 (-C)) := by
  ext a b; simp only [Matrix.neg_apply, pm_update_apply, neg_mul]
theorem pm_update_zero (F : ∀ i, Matrix (X i) (X i) ℂ) (i0 : I) : pm (Function.update F i0 0) = 0 := by
  ext a b; simp [pm_update_apply]
theorem D1_mul_pm_eq_pm_update (i0 : I) (M : Matrix (X i0) (X i0) ℂ) (F : ∀ i, Matrix (X i) (X i) ℂ) :
    D1 i0 M * pm F = pm (Function.update F i0 (M * F i0)) := by
  rw [D1, piKronecker_mul₄]
  congr 1; funext i
  by_cases h : i = i0
  · subst h; simp
  · rw [Pi.mulSingle_eq_of_ne h, one_mul, Function.update_of_ne h]
theorem pm_mul_D1_eq_pm_update (i0 : I) (M : Matrix (X i0) (X i0) ℂ) (F : ∀ i, Matrix (X i) (X i) ℂ) :
    pm F * D1 i0 M = pm (Function.update F i0 (F i0 * M)) := by
  rw [D1, piKronecker_mul₄]
  congr 1; funext i
  by_cases h : i = i0
  · subst h; simp
  · rw [Pi.mulSingle_eq_of_ne h, mul_one, Function.update_of_ne h]
end pm
theorem diag_comm {Y : Type} [Fintype Y] [DecidableEq Y] (A : Matrix Y Y ℂ) (f : Y → ℂ)
    (h : ∀ a b, A a b ≠ 0 → f a = f b) : diagonal f * A = A * diagonal f := by
  ext a b
  rw [diagonal_mul, mul_diagonal]
  by_cases hab : A a b = 0
  · simp [hab]
  · rw [h a b hab, mul_comm]
end TwistedTraceFormula.S
end
end
section
open Matrix
open scoped Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S
open UnitaryBaseChange UnitaryBaseChange.SP
variable {I : Type} [Fintype I] [LinearOrder I] {ι : I → Type} [∀ i, Fintype (ι i)] [∀ i, LinearOrder (ι i)]
  {δ : I → Type} [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)]
def Φe : Finset (Σₗ i, ι i) × (∀ i, δ i) ≃ ∀ i, Finset (ι i) × δ i where
  toFun p i := (fe p.1 i, p.2 i)
  invFun u := (fe.symm fun i => (u i).1, fun i => (u i).2)
  left_inv p := by simp
  right_inv u := by funext i; simp
def ProductKernelMatrix (F : ∀ i, Matrix (Finset (ι i) × δ i) (Finset (ι i) × δ i) ℂ) :
    Matrix (Finset (Σₗ i, ι i) × (∀ i, δ i)) (Finset (Σₗ i, ι i) × (∀ i, δ i)) ℂ :=
  of fun p q => ∏ i, F i (fe p.1 i, p.2 i) (fe q.1 i, q.2 i)
theorem productKernelMatrix_sub (F : ∀ i, Matrix (Finset (ι i) × δ i) (Finset (ι i) × δ i) ℂ) :
    (ProductKernelMatrix F).submatrix Φe.symm Φe.symm = pm F := by
  ext u v; simp [ProductKernelMatrix, Φe, piKronecker_apply₂]
def sg (i0 : I) (v : ∀ i, Finset (ι i) × δ i) : ℂ := (-1) ^ (∑ i ∈ Finset.univ.filter (· < i0), (v i).1.card)
theorem eps_sub (i0 : I) (j : ι i0) (C : Matrix (δ i0) (δ i0) ℂ) :
    (eps ℂ (toLex ⟨i0, j⟩) ⊗ₖ D1 i0 C).submatrix Φe.symm Φe.symm = D1 i0 (eps ℂ j ⊗ₖ C) * diagonal (sg i0) := by
  ext u v
  simp only [submatrix_apply, kroneckerMap_apply, mul_diagonal, D1_apply, eps_lex, Φe, Equiv.coe_fn_symm_mk,
    Equiv.apply_symm_apply, sg]
  simp only [one_apply, Prod.ext_iff, ite_and]
  have e : ∀ i ∈ Finset.univ.erase i0, (if (u i).1 = (v i).1 then if (u i).2 = (v i).2 then (1 : ℂ) else 0 else 0) =
      (if (u i).1 = (v i).1 then 1 else 0) * (if (u i).2 = (v i).2 then 1 else 0) := fun i _ => by
    split_ifs <;> simp
  rw [Finset.prod_congr rfl e, Finset.prod_mul_distrib]
  ring
theorem sg_eq_of_pm_ne_zero (i0 : I) (F : ∀ i, Matrix (Finset (ι i) × δ i) (Finset (ι i) × δ i) ℂ)
    (hF : ∀ i ≠ i0, ∀ a b, F i a b ≠ 0 → a.1.card = b.1.card) (a b : ∀ i, Finset (ι i) × δ i) (h : pm F a b ≠ 0) :
    sg i0 a = sg i0 b := by
  rw [piKronecker_apply₂, Finset.prod_ne_zero_iff] at h
  unfold sg
  congr 1
  refine Finset.sum_congr rfl fun i hi => hF i (ne_of_lt (Finset.mem_filter.1 hi).2) _ _ (h i (Finset.mem_univ i))
end TwistedTraceFormula.S
end
end
section
open MeasureTheory Matrix Filter Topology
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
open scoped Kronecker InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S
open UnitaryBaseChange UnitaryBaseChange.SmoothVectorEstimates
variable {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {ι κ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] {S : Sym G A ι κ} {π : UnitaryContinuousRep G} {δ : Type}
  [Fintype δ] [DecidableEq δ] (w : S.CoefficientSystem δ)
theorem lefschetz_trace_eq_casimir_part (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {c : ℝ} (hc : S.CasimirActsByScalar π c)
    (hF : FiniteDimensional ℂ (w.RelativeLieCochains π)) {a : G → ℂ} (h : Integrable a μ) {M : π.E →L[ℂ] π.E}
    (hM : ∀ x v, M (π.ρ x v) = π.ρ (S.θ x) (M v)) (T : Module.End ℂ (Finset ι × δ → π.E))
    (hop : ∀ v, M (π.op μ h v) = ∑ p, w.sθ M.toLinearMap (T (Pi.single p v)) p) (hmem : ∀ x, T x ∈ w.RelativeLieCochains π)
    (hdd : ∀ x x' z : Finset ι × δ → SmoothVectors₄ S π, val x' = T (val x) → val z = T (val (dd π w x)) → z = dd π w x')
    (hid : c = w.cas → ∀ x ∈ w.RelativeLieCochains π, T x = x) :
    ∃ hM' : ∀ x ∈ w.RelativeLieCochains π, w.sθ M.toLinearMap x ∈ w.RelativeLieCochains π, FTr (M ∘L π.op μ h).toLinearMap
      (if c = w.cas then LinearMap.trace ℂ _ ((w.sθ M.toLinearMap).restrict hM') else 0) := by
  have : FiniteDimensional ℂ ((SmoothInvariantCochains π w).map val) := Submodule.finiteDimensional_of_le (Submodule.map_comap_le _ _)
  have lift : ∀ X ∈ w.RelativeLieCochains π, ∃ x ∈ SmoothInvariantCochains π w, val x = X := fun X hX => by rwa [← Co_eq w μ] at hX
  have en : ∀ x ∈ SmoothInvariantCochains π w, ∑ p, ‖ds π w x p‖ ^ 2 + ∑ p, ‖dd π w x p‖ ^ 2 = (w.cas - c) * ∑ p, ‖x p‖ ^ 2 := fun x hx => by
    have := congrArg (ip x) (kuga w hc hx)
    rw [map_add, ip_dd_eq_ip_ds, ip_conj_symm₂ (ds π w (dd π w x)) x, ← ip_dd_eq_ip_ds w (dd π w x), ← ip_conj_symm₂] at this
    simp only [map_smul, ip_self_eq_sum_norm_sq, smul_eq_mul] at this
    exact_mod_cast this
  have z0 : c = w.cas → ∀ x ∈ SmoothInvariantCochains π w, dd π w x = 0 ∧ ds π w x = 0 := fun e x hx => by
    have := en x hx
    rw [e, sub_self, zero_mul, add_eq_zero_iff_of_nonneg (by positivity) (by positivity)] at this
    exact ⟨eq_zero_of_ip_self_eq_zero (by rw [ip_self_eq_sum_norm_sq, this.2]; rfl), eq_zero_of_ip_self_eq_zero (by rw [ip_self_eq_sum_norm_sq, this.1]; rfl)⟩
  have hN : ∀ x, (w.sθ M.toLinearMap * T) x ∈ w.RelativeLieCochains π := fun x => sθ_mem w hM _ (hmem x)
  refine ⟨sθ_mem w hM, ?_⟩
  convert finiteRankTrace_partialTrace _ _ hN (M ∘L π.op μ h).toLinearMap hop using 1
  split_ifs with e
  · congr 1
    refine LinearMap.ext fun X => Subtype.ext (congrArg (w.sθ M.toLinearMap) ?_)
    exact (hid e X.1 X.2).symm
  · let ε : SmoothInvariantCochains π w ≃ₗ[ℂ] w.RelativeLieCochains π := .ofBijective (val.restrict fun _ h => h) ⟨fun a b e =>
      Subtype.ext (val_inj (congrArg Subtype.val e)), fun X => let ⟨x, hx, e⟩ := lift X X.2; ⟨⟨x, hx⟩, Subtype.ext e⟩⟩
    have cj : ∀ T x, ε.conj T (ε x) = ε (T x) := fun T x => by simp [LinearEquiv.conj_apply]
    refine (tr_zero _ (ε.conj ((dd π w).restrict fun _ => dd_mem_smoothInvariantCochains w)) (ε.conj ((ds π w).restrict fun _ => ds_mem_smoothInvariantCochains w))
      (c := (w.cas - c : ℝ)) (by exact_mod_cast sub_ne_zero.2 (Ne.symm e)) (LinearMap.ext fun X => ?_)
      (LinearMap.ext fun X => ?_)).symm
    · obtain ⟨x, rfl⟩ := ε.surjective X
      obtain ⟨x', hx', ex'⟩ := lift _ (hmem (val x.1))
      obtain ⟨z, hz, ez⟩ := lift _ (hmem (val (dd π w x.1)))
      obtain ⟨y, hy⟩ := ε.surjective (((w.sθ M.toLinearMap * T).restrict fun x _ => hN x) (ε x))
      rw [LinearMap.neg_apply, Module.End.mul_apply, Module.End.mul_apply, ← hy, cj, cj]
      refine Subtype.ext ?_
      show w.sθ M.toLinearMap (T (val (dd π w x.1))) = -val (dd π w y.1)
      rw [val_dd_eq_neg_twist w hM (x := x') (x' := y.1) (by rw [ex']; exact congrArg Subtype.val hy), neg_neg, ← ez,
        hdd _ _ _ ex' ez]
    · obtain ⟨x, rfl⟩ := ε.surjective X
      simp only [LinearMap.add_apply, Module.End.mul_apply, cj, LinearMap.smul_apply, Module.End.one_apply,
        ← map_add, ← map_smul]
      exact congrArg ε (Subtype.ext (kuga w hc x.2))
end TwistedTraceFormula.S
end
end
section
open MeasureTheory Matrix Filter Topology
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
open scoped Kronecker InnerProductSpace Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.ProductCochainKernel
open UnitaryBaseChange UnitaryBaseChange.SmoothVectorEstimates UnitaryBaseChange.SP TwistedTraceFormula
variable {N : ℕ} {I : Type} [Fintype I] [LinearOrder I] {δ : I → Type} [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)]
def cΦ : (Finset (Σₗ _ : I, Sy.ιP N) × ∀ i, δ i) ≃ ∀ i, (Finset (Sy.ιP N) × δ i) where
  toFun p i := (fe p.1 i, p.2 i)
  invFun f := (fe.symm fun i => (f i).1, fun i => (f i).2)
  left_inv p := by simp
  right_inv f := by funext i; simp
def tp (M : ∀ i, Matrix (Finset (Sy.ιP N) × δ i) (Finset (Sy.ιP N) × δ i) ℂ) :
    Matrix (Finset (Σₗ _ : I, Sy.ιP N) × ∀ i, δ i) (Finset (Σₗ _ : I, Sy.ιP N) × ∀ i, δ i) ℂ :=
  (pm M).submatrix cΦ cΦ
theorem tp_apply₂ (M : ∀ i, Matrix (Finset (Sy.ιP N) × δ i) (Finset (Sy.ιP N) × δ i) ℂ) (p q) :
    tp M p q = ∏ i, M i (fe p.1 i, p.2 i) (fe q.1 i, q.2 i) := rfl
theorem tp_mul_tp (M M' : ∀ i, Matrix (Finset (Sy.ιP N) × δ i) (Finset (Sy.ιP N) × δ i) ℂ) :
    tp M * tp M' = tp fun i => M i * M' i := by
  rw [tp, tp, submatrix_mul_equiv, piKronecker_mul₄]; rfl
theorem trace_tp_eq_prod (M : ∀ i, Matrix (Finset (Sy.ιP N) × δ i) (Finset (Sy.ιP N) × δ i) ℂ) :
    (tp M).trace = ∏ i, (M i).trace := by
  rw [← trace_piKronecker]; exact cΦ.sum_comp fun f => pm M f f
variable (w : ∀ i, (SymmetricComplexGL N).CoefficientSystem (δ i)) {B : ∀ i, GC N → CochainMatrix N (δ i)}
abbrev ProductCoefficientSystem : (symP N I).CoefficientSystem (∀ i, δ i) := Sym.CoefficientSystem.pi (fun _ => complexGLSymmetricSpace N) (-1) (Or.inr rfl) (generalLinearSymmetricSpace_sign N I) w
def bp (B : ∀ i, GC N → CochainMatrix N (δ i)) (x : I → GC N) := tp fun i => B i (x i)
include w in
theorem LS_bp_entry (hB : ∀ i, Ker (w i) (B i)) (p q) : SmoothVectorEstimates.IsLocallySmooth (symP N I).toLG fun g => bp B g p q := fun x => by
  choose F hF hev using fun i => (hB i).sm (fe p.1 i, p.2 i) (fe q.1 i, q.2 i) (x i)
  refine ⟨fun z => ∏ i, F i (z i), contDiff_prod fun i _ => (hF i).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => Matrix (Fin N) (Fin N) ℂ) i).contDiff, ?_⟩
  have : ∀ᶠ y in 𝓝 x, ∀ i, B i (y i) (fe p.1 i, p.2 i) (fe q.1 i, q.2 i) = F i ((y i : GC N) : Matrix (Fin N) (Fin N) ℂ) :=
    Filter.eventually_all.2 fun i => ((continuous_apply i).tendsto x).eventually (hev i)
  exact this.mono fun y hy => Finset.prod_congr rfl fun i _ => hy i
include w in
theorem hasCompactSupport_bp₂ (hB : ∀ i, Ker (w i) (B i)) : HasCompactSupport (bp B) := by
  refine HasCompactSupport.intro (isCompact_univ_pi fun i => (hB i).cs) fun x hx => ?_
  simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hx
  obtain ⟨i, hi⟩ := hx
  refine Matrix.ext fun p q => Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp [image_eq_zero_of_notMem_tsupport hi]
theorem LC_kronecker_W_eq_tp_kA (k : I → GC N) : LC (symP N I) k ⊗ₖ (ProductCoefficientSystem w).W k = tp fun i => kA (w i) (k i) := by
  refine Matrix.ext fun p q => ?_
  rw [tp_apply₂, kroneckerMap_apply, LC, Matrix.map_apply, Sym.pi_adp_eq_blockDiagonal, Lam_bd, exteriorTensorMatrix_apply, Complex.ofReal_prod, Sym.CoefficientSystem.pi_W, piKronecker_apply₂,
    ← Finset.prod_mul_distrib]
  rfl
theorem bp_mul_left_of_mem (hB : ∀ i, Ker (w i) (B i)) {k : I → GC N} (hk : k ∈ (symP N I).K) (g : I → GC N) :
    bp B (k * g) = (LC (symP N I) k ⊗ₖ (ProductCoefficientSystem w).W k) * bp B g := by
  rw [LC_kronecker_W_eq_tp_kA, bp, bp, tp_mul_tp]
  congr 1; funext i
  exact (hB i).eqL (k i) ((Sym.pi_mem_K _ _ _ _).1 hk i) (g i)
theorem sL (ι : Type) [Fintype ι] [LinearOrder ι] : exteriorParityMatrix ℂ * Lam (((-1 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) = 1 := by
  rw [Lam_smul_one, exteriorParityMatrix, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext P
  rw [← mul_pow]; simp
theorem sC_P : sC (symP N I) = 1 := by rw [sC_eq]; exact sL _
theorem sI_eq_one_kronecker {d : Type} [Fintype d] [DecidableEq d] (v : (SymmetricComplexGL N).CoefficientSystem d) : sI v = 1 ⊗ₖ v.I := by
  rw [sI]; congr 1; exact sL _
theorem sC_kronecker_I_eq_tp_sI : sC (symP N I) ⊗ₖ (ProductCoefficientSystem w).I = tp fun i => sI (w i) := by
  refine Matrix.ext fun p q => ?_
  rw [sC_P, tp_apply₂]
  simp only [sI_eq_one_kronecker, kroneckerMap_apply, Finset.prod_mul_distrib, Sym.CoefficientSystem.pi_I, piKronecker_apply₂]
  congr 1
  by_cases h : p.1 = q.1
  · rw [h]; simp
  · rw [one_apply_ne h]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (fe.injective.ne h)
    refine Eq.symm (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
    exact Matrix.one_apply_ne hi
theorem prod_fk_eq_trace (g : I → GC N) : ∏ i, fk (w i) (B i) (g i) = ((sC (symP N I) ⊗ₖ (ProductCoefficientSystem w).I) * bp B g).trace := by
  rw [sC_kronecker_I_eq_tp_sI, bp, tp_mul_tp, trace_tp_eq_prod]; rfl
end UnitaryTraceFormula.ProductCochainKernel
end
end
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula SymplecticTransfer EisensteinContinuation.N S UnitaryBaseChange.SmoothVectorEstimates
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ}
attribute [local instance] complexPlaceLinearOrder
namespace S
abbrev IxP (l : AlgebraicWeight₂ (A0 E n)) : Type :=
  Finset (Σₗ _ : (A0 E n).I, Sy.ιP (n + 1)) × (∀ i, Fin (l.d i) × Fin (l.d i))
def ProductKernel₂ (l : AlgebraicWeight₂ (A0 E n)) (B : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (Fin (l.d i) × Fin (l.d i))) (x : (A0 E n).ArchimedeanGLProduct) :
    Matrix (IxP l) (IxP l) ℂ :=
  Matrix.of fun p q => ∏ i, B i (x i) (SP.fe p.1 i, p.2 i) (SP.fe q.1 i, q.2 i)
def ProductKernelOperator (d : LatticeDatumChoices E n) (l : AlgebraicWeight₂ (A0 E n)) (B : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (Fin (l.d i) × Fin (l.d i)))
    (π : UnitaryContinuousRep (A0 E n).ArchimedeanGLProduct) : Module.End ℂ (IxP l → π.E) :=
  haveI := d.lgH
  LinearMap.pi fun p => ∑ q, (SimpleTraceFormula.Op π d.μG (fun x => ProductKernel₂ l B x p q)).toLinearMap ∘ₗ LinearMap.proj q
end S
def OpPartB : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (d : LatticeDatumChoices E n) (l : AlgebraicWeight₂ (A0 E n))
  (μ : Measure (GC (n + 1))), μ.IsHaarMeasure →
  (∀ s : (A0 E n).I → Set (GC (n + 1)), (∀ i, MeasurableSet (s i)) → d.μG (Set.univ.pi s) = ∏ i, μ (s i)) →
  ∀ B : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (Fin (l.d i) × Fin (l.d i)), (∀ i, Ker (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) (B i)) →
  haveI := d.lgH; ∀ (π : UnitaryContinuousRep (A0 E n).ArchimedeanGLProduct) (h : Integrable (S.aB (fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) B) d.g.μG) (M : π.E →L[ℂ] π.E) (v : π.E),
    M (π.op d.g.μG h v) = ∑ p, (cfP l.hw).sθ M.toLinearMap (S.ProductKernelOperator d l B π (Pi.single p v)) p
def ChainKernelPreservesCochains : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (d : LatticeDatumChoices E n) (l : AlgebraicWeight₂ (A0 E n))
  (μ : Measure (GC (n + 1))), μ.IsHaarMeasure →
  (∀ s : (A0 E n).I → Set (GC (n + 1)), (∀ i, MeasurableSet (s i)) → d.μG (Set.univ.pi s) = ∏ i, μ (s i)) →
  ∀ B : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (Fin (l.d i) × Fin (l.d i)), (∀ i, Chain (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) (B i)) →
  haveI := d.lgH; ∀ π : UnitaryContinuousRep (A0 E n).ArchimedeanGLProduct, (∀ x, S.ProductKernelOperator d l B π x ∈ (cfP l.hw).RelativeLieCochains π) ∧
    ∀ x x' z : S.IxP l → SmoothVectorEstimates.SmoothVectors₄ (symP (n + 1) (A0 E n).I) π, val x' = S.ProductKernelOperator d l B π (val x) →
      val z = S.ProductKernelOperator d l B π (val (dd π (cfP l.hw) x)) → z = dd π (cfP l.hw) x'
def HomotopicKernelActsAsIdentity : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (d : LatticeDatumChoices E n) (l : AlgebraicWeight₂ (A0 E n))
  (μ : Measure (GC (n + 1))), μ.IsHaarMeasure →
  (∀ s : (A0 E n).I → Set (GC (n + 1)), (∀ i, MeasurableSet (s i)) → d.μG (Set.univ.pi s) = ∏ i, μ (s i)) →
  TwistedSetting (A0 E n) d.g (symP (n + 1) (A0 E n).I) (cfP l.hw) 1 (fun i g => (l.ξ i g).trace) →
  ∀ B : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (Fin (l.d i) × Fin (l.d i)), (∀ i, HtOne (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) μ (B i)) →
  haveI := d.lgH; ∀ (π : UnitaryContinuousRep (A0 E n).ArchimedeanGLProduct) (c : ℝ), (symP (n + 1) (A0 E n).I).CasimirActsByScalar π c → FiniteDimensional ℂ ((cfP l.hw).RelativeLieCochains π) →
    c = (cfP l.hw).cas → ∀ x ∈ (cfP l.hw).RelativeLieCochains π, S.ProductKernelOperator d l B π x = x
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula SymplecticTransfer EisensteinContinuation.N S UnitaryBaseChange.SmoothVectorEstimates
attribute [local instance] complexPlaceLinearOrder
set_option maxHeartbeats 1000000 in
theorem locTr_of (h1 : OpPartB) (h2 : ChainKernelPreservesCochains) (h3 : HomotopicKernelActsAsIdentity) : LocTr := by
  intro E _ _ n d l μ hμ hbox hSet B hB
  haveI := d.lgH
  have := d.hG
  intro π c hc hF h M hM
  obtain ⟨hmem, hdd⟩ := h2 E n d l μ hμ hbox B (fun i => (hB i).1) π
  exact lefschetz_trace_eq_casimir_part (cfP l.hw) d.g.μG hc hF h hM (S.ProductKernelOperator d l B π) (h1 E n d l μ hμ hbox B (fun i => (hB i).1.1) π h M)
    hmem hdd (h3 E n d l μ hμ hbox hSet B hB π c hc hF)
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator Kronecker
open NumberField MeasureTheory Filter LocalHarmonicAnalysis Matrix
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula SymplecticTransfer EisensteinContinuation.N S UnitaryBaseChange.SP
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ}
attribute [local instance] complexPlaceLinearOrder
namespace S
theorem D1_one {I : Type} [Fintype I] [DecidableEq I] {X : I → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (i0 : I) : D1 i0 (1 : Matrix (X i0) (X i0) ℂ) = 1 := by
  rw [D1, Pi.mulSingle_one]
  ext a b
  rw [piKronecker_apply₂]
  by_cases h : a = b
  · subst h; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    rw [one_apply_ne h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [one_apply_ne hi])
variable (l : AlgebraicWeight₂ (A0 E n)) (B : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (Fin (l.d i) × Fin (l.d i)))
theorem productKernel_eq_productKernelMatrix (x : (A0 E n).ArchimedeanGLProduct) : ProductKernel₂ l B x = ProductKernelMatrix (fun i => B i (x i)) := rfl
theorem dLg_sub (x : (A0 E n).ArchimedeanGLProduct) (i0 : (A0 E n).I) (j : Sy.ιP (n + 1)) :
    (UnitaryTraceFormula.ProductCochainKernel.dLg (symP (n + 1) (A0 E n).I) (toLex ⟨i0, j⟩) (ProductKernel₂ l B) x).submatrix Φe.symm Φe.symm =
      pm (Function.update (fun i => B i (x i)) i0 (entrywiseLeftDeriv ((SymmetricComplexGL (n + 1)).Y j) (B i0) (x i0))) := by
  ext u v
  rw [pm_update_apply]
  simp only [submatrix_apply, UnitaryTraceFormula.ProductCochainKernel.dLg, of_apply, ProductKernel₂, Sym.pi_ex_Y, Φe, Equiv.coe_fn_symm_mk,
    Equiv.apply_symm_apply, entrywiseLeftDeriv]
  have e : ∀ t : ℝ, (∏ i, B i (((Pi.mulSingle i0 ((complexGLSymmetricSpace (n + 1)).ex ((complexGLSymmetricSpace (n + 1)).Y j) t) : (A0 E n).ArchimedeanGLProduct) * x) i) (u i) (v i)) =
      B i0 ((complexGLSymmetricSpace (n + 1)).ex ((complexGLSymmetricSpace (n + 1)).Y j) t * x i0) (u i0) (v i0) *
        ∏ i ∈ Finset.univ.erase i0, B i (x i) (u i) (v i) := fun t => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
    congr 1
    · simp
    · exact Finset.prod_congr rfl fun i hi => by
        rw [Pi.mul_apply, Pi.mulSingle_eq_of_ne (Finset.ne_of_mem_erase hi), one_mul]
  simp only [Prod.mk.eta]
  rw [funext e, deriv_mul_const_field]
theorem dRg_sub (x : (A0 E n).ArchimedeanGLProduct) (i0 : (A0 E n).I) (j : Sy.ιP (n + 1)) :
    (UnitaryTraceFormula.ProductCochainKernel.entrywiseRightDerivative (symP (n + 1) (A0 E n).I) (toLex ⟨i0, j⟩) (ProductKernel₂ l B) x).submatrix Φe.symm Φe.symm =
      pm (Function.update (fun i => B i (x i)) i0 (dRm ((SymmetricComplexGL (n + 1)).Y j) (B i0) (x i0))) := by
  ext u v
  rw [pm_update_apply]
  simp only [submatrix_apply, UnitaryTraceFormula.ProductCochainKernel.entrywiseRightDerivative, of_apply, ProductKernel₂, Sym.pi_ex_Y, Φe, Equiv.coe_fn_symm_mk,
    Equiv.apply_symm_apply, dRm]
  have e : ∀ t : ℝ, (∏ i, B i ((x * (Pi.mulSingle i0 ((complexGLSymmetricSpace (n + 1)).ex ((complexGLSymmetricSpace (n + 1)).Y j) t) : (A0 E n).ArchimedeanGLProduct)) i) (u i) (v i)) =
      B i0 (x i0 * (complexGLSymmetricSpace (n + 1)).ex ((complexGLSymmetricSpace (n + 1)).Y j) t) (u i0) (v i0) *
        ∏ i ∈ Finset.univ.erase i0, B i (x i) (u i) (v i) := fun t => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
    congr 1
    · simp
    · exact Finset.prod_congr rfl fun i hi => by
        rw [Pi.mul_apply, Pi.mulSingle_eq_of_ne (Finset.ne_of_mem_erase hi), mul_one]
  simp only [Prod.mk.eta]
  rw [funext e, deriv_mul_const_field]
end S
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator Kronecker
open NumberField MeasureTheory Filter LocalHarmonicAnalysis Matrix
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula SymplecticTransfer EisensteinContinuation.N S UnitaryBaseChange.SP
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ}
attribute [local instance] complexPlaceLinearOrder
namespace S
def pmU {I : Type} [Fintype I] [DecidableEq I] {X : I → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (F : ∀ i, Matrix (X i) (X i) ℂ) (i0 : I) : Matrix (X i0) (X i0) ℂ →+ Matrix (∀ i, X i) (∀ i, X i) ℂ where
  toFun C := pm (Function.update F i0 C)
  map_zero' := pm_update_zero F i0
  map_add' C C' := (pm_update_add F i0 C C').symm
set_option maxHeartbeats 1000000 in
theorem dKg_Bg_eq_zero (l : AlgebraicWeight₂ (A0 E n)) (B : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (Fin (l.d i) × Fin (l.d i)))
    (hB : ∀ i, Chain (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) (B i)) (x : (A0 E n).ArchimedeanGLProduct) :
    UnitaryTraceFormula.ProductCochainKernel.chainDefectKernel (cfP l.hw) (ProductKernel₂ l B) x = 0 := by
  let ρ := Matrix.reindexAlgEquiv ℂ ℂ
    (Φe (ι := fun _ : (A0 E n).I => Sy.ιP (n + 1)) (δ := fun i => Fin (l.d i) × Fin (l.d i)))
  have hs : ∀ M, ρ M = M.submatrix Φe.symm Φe.symm := fun M => rfl
  apply ρ.injective
  rw [map_zero, UnitaryTraceFormula.ProductCochainKernel.chainDefectKernel, UnitaryBaseChange.sum_lex, map_sum]
  refine Finset.sum_eq_zero fun i0 _ => ?_
  rw [map_sum]
  set F : ∀ i, CochainMatrix (n + 1) (Fin (l.d i) × Fin (l.d i)) := fun i => B i (x i) with hFdef
  have hF : ∀ i ≠ i0, ∀ a b, F i a b ≠ 0 → a.1.card = b.1.card := fun i _ a b h => ((hB i).2.1 (x i) a b h).symm
  have cm : ∀ C, diagonal (sg i0) * pm (Function.update F i0 C) = pm (Function.update F i0 C) * diagonal (sg i0) :=
    fun C => diag_comm _ _ (sg_eq_of_pm_ne_zero i0 _ fun i hi a b h => by rw [Function.update_of_ne hi] at h; exact hF i hi a b h)
  have he1 : ∀ j, ρ (eps ℂ (toLex ⟨i0, j⟩) ⊗ₖ (1 : Matrix (∀ i, Fin (l.d i) × Fin (l.d i)) _ ℂ)) =
      D1 i0 (eps ℂ j ⊗ₖ (1 : Matrix (Fin (l.d i0) × Fin (l.d i0)) _ ℂ)) * diagonal (sg i0) := fun j => by
    have := eps_sub (ι := fun _ : (A0 E n).I => Sy.ιP (n + 1)) (δ := fun i => Fin (l.d i) × Fin (l.d i)) i0 j (1 : Matrix (Fin (l.d i0) × Fin (l.d i0)) _ ℂ)
    rw [D1_one] at this
    rw [hs]; exact this
  have heW : ∀ j, ρ (eps ℂ (toLex ⟨i0, j⟩) ⊗ₖ (cfP l.hw).dW ((symP (n + 1) (A0 E n).I).Y (toLex ⟨i0, j⟩))) =
      D1 i0 (eps ℂ j ⊗ₖ (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i0)).dW ((SymmetricComplexGL (n + 1)).Y j)) * diagonal (sg i0) := fun j => by
    rw [hs, Sym.CoefficientSystem.pi_coefficientLieAction_noncompactBasis]
    exact eps_sub (ι := fun _ : (A0 E n).I => Sy.ιP (n + 1)) (δ := fun i => Fin (l.d i) × Fin (l.d i)) i0 j _
  have eB : ρ (ProductKernel₂ l B x) = pm (Function.update F i0 (F i0)) := by
    rw [Function.update_eq_self, hs, productKernel_eq_productKernelMatrix]; exact productKernelMatrix_sub _
  have eL : ∀ j, ρ (UnitaryTraceFormula.ProductCochainKernel.dLg (symP (n + 1) (A0 E n).I) (toLex ⟨i0, j⟩) (ProductKernel₂ l B) x) =
      pm (Function.update F i0 (entrywiseLeftDeriv ((SymmetricComplexGL (n + 1)).Y j) (B i0) (x i0))) := fun j => by rw [hs]; exact dLg_sub l B x i0 j
  have eR : ∀ j, ρ (UnitaryTraceFormula.ProductCochainKernel.entrywiseRightDerivative (symP (n + 1) (A0 E n).I) (toLex ⟨i0, j⟩) (ProductKernel₂ l B) x) =
      pm (Function.update F i0 (dRm ((SymmetricComplexGL (n + 1)).Y j) (B i0) (x i0))) := fun j => by rw [hs]; exact dRg_sub l B x i0 j
  have up : ∀ C M, pm (Function.update F i0 C) * D1 i0 M = pm (Function.update F i0 (C * M)) := fun C M => by
    rw [pm_mul_D1_eq_pm_update, Function.update_idem, Function.update_self]
  have dn : ∀ C M, D1 i0 M * pm (Function.update F i0 C) = pm (Function.update F i0 (M * C)) := fun C M => by
    rw [D1_mul_pm_eq_pm_update, Function.update_self, Function.update_idem]
  have term : ∀ j, ρ ((-((eps ℂ (toLex ⟨i0, j⟩) ⊗ₖ (1 : Matrix (∀ i, Fin (l.d i) × Fin (l.d i)) _ ℂ)) *
      UnitaryTraceFormula.ProductCochainKernel.dLg (symP (n + 1) (A0 E n).I) (toLex ⟨i0, j⟩) (ProductKernel₂ l B) x) +
      (eps ℂ (toLex ⟨i0, j⟩) ⊗ₖ (cfP l.hw).dW ((symP (n + 1) (A0 E n).I).Y (toLex ⟨i0, j⟩))) * ProductKernel₂ l B x) -
      (-(UnitaryTraceFormula.ProductCochainKernel.entrywiseRightDerivative (symP (n + 1) (A0 E n).I) (toLex ⟨i0, j⟩) (ProductKernel₂ l B) x *
        (eps ℂ (toLex ⟨i0, j⟩) ⊗ₖ (1 : Matrix (∀ i, Fin (l.d i) × Fin (l.d i)) _ ℂ))) +
      ProductKernel₂ l B x * (eps ℂ (toLex ⟨i0, j⟩) ⊗ₖ (cfP l.hw).dW ((symP (n + 1) (A0 E n).I).Y (toLex ⟨i0, j⟩))))) =
      pmU F i0 ((-((eps ℂ j ⊗ₖ (1 : Matrix (Fin (l.d i0) × Fin (l.d i0)) _ ℂ)) * entrywiseLeftDeriv ((SymmetricComplexGL (n + 1)).Y j) (B i0) (x i0)) +
        (eps ℂ j ⊗ₖ (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i0)).dW ((SymmetricComplexGL (n + 1)).Y j)) * B i0 (x i0)) -
        (-(dRm ((SymmetricComplexGL (n + 1)).Y j) (B i0) (x i0) * (eps ℂ j ⊗ₖ (1 : Matrix (Fin (l.d i0) × Fin (l.d i0)) _ ℂ))) +
          B i0 (x i0) * (eps ℂ j ⊗ₖ (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i0)).dW ((SymmetricComplexGL (n + 1)).Y j)))) * diagonal (sg i0) := fun j => by
    simp only [map_sub, map_add, map_neg, map_mul, he1, heW, eB, eL, eR]
    rw [mul_assoc (D1 i0 _) (diagonal _), cm, ← mul_assoc, dn, mul_assoc (D1 i0 _) (diagonal _), cm, ← mul_assoc, dn,
      ← mul_assoc, up, ← mul_assoc, up]
    have hFi : F i0 = B i0 (x i0) := rfl
    simp only [hFi, pmU, AddMonoidHom.coe_mk, ZeroHom.coe_mk, sub_mul, add_mul, neg_mul]
  rw [Finset.sum_congr rfl fun j _ => term j, ← Finset.sum_mul, ← map_sum]
  have hdK : (∑ j, ((-((eps ℂ j ⊗ₖ (1 : Matrix (Fin (l.d i0) × Fin (l.d i0)) _ ℂ)) * entrywiseLeftDeriv ((SymmetricComplexGL (n + 1)).Y j) (B i0) (x i0)) +
        (eps ℂ j ⊗ₖ (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i0)).dW ((SymmetricComplexGL (n + 1)).Y j)) * B i0 (x i0)) -
        (-(dRm ((SymmetricComplexGL (n + 1)).Y j) (B i0) (x i0) * (eps ℂ j ⊗ₖ (1 : Matrix (Fin (l.d i0) × Fin (l.d i0)) _ ℂ))) +
          B i0 (x i0) * (eps ℂ j ⊗ₖ (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i0)).dW ((SymmetricComplexGL (n + 1)).Y j))))) =
      dK (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i0)) 0 (B i0) (x i0) := by
    simp only [dK, TwistedTraceFormula.e1, TwistedTraceFormula.eW, pow_zero, one_smul]
  rw [hdK, (hB i0).2.2 (x i0), map_zero, zero_mul]
end S
end TwistedTraceFormula
end
end
section
namespace TwistedTraceFormula
theorem cuspidalTrace_of_homotopicKernelActsAsIdentity (h1 : OpPartB) (h2 : ChainKernelPreservesCochains) (h3 : HomotopicKernelActsAsIdentity) : CuspTr' := cuspTr'_of strRed (locTr_of h1 h2 h3)
end TwistedTraceFormula
end
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula SymplecticTransfer EisensteinContinuation.N S UnitaryBaseChange.SmoothVectorEstimates UnitaryTraceFormula.ProductCochainKernel
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ}
attribute [local instance] complexPlaceLinearOrder
theorem bg_eq (l : AlgebraicWeight₂ (A0 E n)) (B : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (Fin (l.d i) × Fin (l.d i))) : S.ProductKernel₂ l B = bp B :=
  funext fun x => Matrix.ext fun _ _ => rfl
theorem integrable_productKernel (d : LatticeDatumChoices E n) (l : AlgebraicWeight₂ (A0 E n)) {B : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (Fin (l.d i) × Fin (l.d i))}
    (hB : ∀ i, Ker (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) (B i)) (p q) :
    haveI := d.lgH; Integrable (fun g => bp B g p q) d.μG := by
  have := d.lgH; have := d.hG
  refine (LS_bp_entry _ hB p q).cont.integrable_of_hasCompactSupport ?_
  exact (hasCompactSupport_bp₂ _ hB).comp_left (g := fun M : Matrix _ _ ℂ => M p q) rfl
theorem opPartB : OpPartB := by
  intro E _ _ n d l μ hμ hprod B hB
  have := d.lgH; have := d.hG
  intro π h M v
  rw [show S.ProductKernelOperator d l B π = CochainKernelOperator π d.μG (bp B) by rw [← bg_eq]; rfl]
  exact map_op_eq_sum_Tk_single (cfP l.hw) (integrable_productKernel d l hB) h (fun g => prod_fk_eq_trace _ g) M v
theorem tBch' (h0 : ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (l : AlgebraicWeight₂ (A0 E n))
    (B : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (Fin (l.d i) × Fin (l.d i))), (∀ i, Chain (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) (B i)) →
    ∀ x, chainDefectKernel (cfP l.hw) (S.ProductKernel₂ l B) x = 0) : ChainKernelPreservesCochains := by
  intro E _ _ n d l μ hμ hprod B hB
  have := d.lgH; have := d.hG
  intro π
  have hK := fun i => (hB i).1
  rw [show S.ProductKernelOperator d l B π = CochainKernelOperator π d.μG (bp B) by rw [← bg_eq]; rfl]
  refine ⟨fun x => Tk_mem_Co (cfP l.hw) (integrable_productKernel d l hK) (fun k hk g => bp_mul_left_of_mem _ hK hk g) x, fun x x' z h h' => ?_⟩
  exact eq_dd_of_val_eq_Tk (cfP l.hw) (integrable_productKernel d l hK) (LS_bp_entry _ hK) (hasCompactSupport_bp₂ _ hK) (fun g => by rw [← bg_eq]; exact h0 E n l B hB g) h h'
theorem chainKernelPreservesCochains_holds₂ : ChainKernelPreservesCochains := tBch' fun E _ _ n l B hB x => S.dKg_Bg_eq_zero l B hB x
end TwistedTraceFormula
end
end
