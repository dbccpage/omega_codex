import Gln.Functoriality.SmallRank.RealGroups.UnitaryCohomology.BurnsideCommutant
import Gln.Functoriality.SmallRank.RealGroups.SymmetricSpaces.Products
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.MeasureLemmas
import Gln.Functoriality.SmallRank.RealGroups.ComplexGLnCohomology.Statements
import Gln.Functoriality.SmallRank.TraceFormula.MatrixLatticeDatum.ProductCoefficientSystem
section
open MeasureTheory Matrix Filter Topology
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
open scoped Kronecker InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.Sw
open UnitaryBaseChange.SmoothVectorEstimates SP
theorem sum_sum_update_eq_card_mul₂ {I : Type} [Fintype I] [DecidableEq I] {J : I → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (i : I) (f : (∀ i, J i) → ℝ) :
    ∑ e, ∑ q, f (Function.update e i q) = (Fintype.card (J i) : ℝ) * ∑ e, f e := by
  simp only [← sum_fiber]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e' _ => ?_
  have : ∀ e : ∀ i, J i, (if Function.update e i (e' i) = e' then f e' else 0) = if Function.update e' i (e i) = e then f e' else 0 :=
    fun e => by simp only [update_eq_iff_update_eq_symm e e' i]
  simp only [this]
  rw [sum_fiber e' i fun _ => f e']
  simp
variable {I : Type} [Fintype I] [LinearOrder I] {G A ι κ : I → Type} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  [∀ i, IsTopologicalGroup (G i)] [∀ i, LocallyCompactSpace (G i)] [∀ i, T2Space (G i)]
  [∀ i, SecondCountableTopology (G i)] [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
  [∀ i, NormedRing (A i)] [∀ i, NormedAlgebra ℝ (A i)] [∀ i, FiniteDimensional ℝ (A i)]
  [∀ i, Fintype (ι i)] [∀ i, LinearOrder (ι i)] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
  (S : ∀ i, Sym (G i) (A i) (ι i) (κ i)) (s : ℝ) (hs : s = 1 ∨ s = -1) (hS : ∀ i, (S i).s = s)
  {δ : I → Type} [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)] (w : ∀ i, (S i).CoefficientSystem (δ i)) (π : UnitaryContinuousRep (∀ i, G i))
def eJ : (∀ i, Finset (ι i) × δ i) ≃ Finset (Σₗ i, ι i) × (∀ i, δ i) where
  toFun e := (fe.symm fun i => (e i).1, fun i => (e i).2)
  invFun p i := (fe p.1 i, p.2 i)
  left_inv e := by funext i; simp
  right_inv p := by simp
theorem eJ_update (e : ∀ i, Finset (ι i) × δ i) (i : I) (q : Finset (ι i) × δ i) :
    eJ (Function.update e i q) = (fe.symm (Function.update (fun j => (e j).1) i q.1), Function.update (fun j => (e j).2) i q.2) := by
  have a : (fun j => (Function.update e i q j).1) = Function.update (fun j => (e j).1) i q.1 := by
    funext j; rcases eq_or_ne j i with rfl | h <;> simp [*]
  have b : (fun j => (Function.update e i q j).2) = Function.update (fun j => (e j).2) i q.2 := by
    funext j; rcases eq_or_ne j i with rfl | h <;> simp [*]
  simp only [eJ, Equiv.coe_fn_mk, a, b]
abbrev Sp := Sym.pi S s hs hS
abbrev wp := Sym.CoefficientSystem.pi S s hs hS w
variable {S s hs hS w π}
def ent (i : I) (v : SmoothVectors₄ (Sp S s hs hS) π) : SmoothVectors₄ (S i) (πi π i) := ⟨v.1, Sym.smoothVector_factor_of_pi S s hs hS π v.2 i⟩
def slS (x : Finset (Σₗ i, ι i) × (∀ i, δ i) → SmoothVectors₄ (Sp S s hs hS) π) (i : I) (e : ∀ i, Finset (ι i) × δ i) :
    Finset (ι i) × δ i → SmoothVectors₄ (S i) (πi π i) := fun q => ent i (x (eJ (Function.update e i q)))
theorem slice_mem_cochains {x} (hx : x ∈ SmoothInvariantCochains π (wp S s hs hS w)) (i : I) (e : ∀ i, Finset (ι i) × δ i) : slS x i e ∈ SmoothInvariantCochains (πi π i) (w i) := by
  have := (Sym.CoefficientSystem.pi_mem_Co S s hs hS w π (val x)).1 hx i (fun j => (e j).1) (fun j => (e j).2)
  have e2 : val (slS x i e) = slc (val x) (fun j => (e j).1) (fun j => (e j).2) i := by
    funext q
    show (x (eJ (Function.update e i q))).1 = (x (fe.symm (Function.update (fun j => (e j).1) i q.1), Function.update (fun j => (e j).2) i q.2)).1
    rw [eJ_update]
  show val (slS x i e) ∈ (w i).RelativeLieCochains (πi π i)
  rw [e2]; exact this
theorem Cas_pi (v : SmoothVectors₄ (Sp S s hs hS) π) : (CasimirOnSmoothVectors (Sp S s hs hS) π v).1 = ∑ i, (CasimirOnSmoothVectors (S i) (πi π i) (ent i v)).1 := by
  simp only [Cas_coe]
  rw [sum_lex, Fintype.sum_sigma]
  simp only [Sym.pi_lieDerivative_noncompactBasis, Sym.pi_lieDerivative_compactBasis]
  rw [← Finset.sum_sub_distrib]
  rfl
end UnitaryBaseChange.Sw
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
namespace UnitaryBaseChange.Sw
open UnitaryBaseChange.SmoothVectorEstimates SP
section one
variable {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {ι κ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] {S : Sym G A ι κ} {π : UnitaryContinuousRep G} {δ : Type} [Fintype δ] [DecidableEq δ] (w : S.CoefficientSystem δ)
def qf (v : SmoothVectors₄ S π) : ℝ := (⟪v.1, (w.cas : ℂ) • v.1 - (CasimirOnSmoothVectors S π v).1⟫_ℂ).re
theorem sum_quadraticForm_eq_norm_sq_add {y} (hy : y ∈ SmoothInvariantCochains π w) :
    ∑ p, qf w (y p) = ∑ p, ‖ds π w y p‖ ^ 2 + ∑ p, ‖dd π w y p‖ ^ 2 := by
  have h := congrArg Complex.re (lap w hy)
  rw [ip_self_eq_sum_norm_sq, ip_self_eq_sum_norm_sq, ← Complex.ofReal_add, Complex.ofReal_re, ip_eq_sum_inner, Complex.re_sum] at h
  refine Eq.trans (Finset.sum_congr rfl fun p _ => ?_) h
  simp only [qf, Pi.sub_apply, Pi.smul_apply, PP_apply₂, Submodule.coe_inner, Submodule.coe_sub, Submodule.coe_smul]
end one
variable {I : Type} [Fintype I] [LinearOrder I] {G A ι κ : I → Type} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  [∀ i, IsTopologicalGroup (G i)] [∀ i, LocallyCompactSpace (G i)] [∀ i, T2Space (G i)]
  [∀ i, SecondCountableTopology (G i)] [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
  [∀ i, NormedRing (A i)] [∀ i, NormedAlgebra ℝ (A i)] [∀ i, FiniteDimensional ℝ (A i)]
  [∀ i, Fintype (ι i)] [∀ i, LinearOrder (ι i)] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
  {S : ∀ i, Sym (G i) (A i) (ι i) (κ i)} {s : ℝ} {hs : s = 1 ∨ s = -1} {hS : ∀ i, (S i).s = s}
  {δ : I → Type} [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)] {w : ∀ i, (S i).CoefficientSystem (δ i)} {π : UnitaryContinuousRep (∀ i, G i)}
theorem sum_quadraticForm_factors (v : SmoothVectors₄ (Sp S s hs hS) π) : ∑ i, qf (w i) (ent i v) = qf (wp S s hs hS w) v := by
  simp only [qf]
  have key : ∑ i, (((w i).cas : ℂ) • v.1 - (CasimirOnSmoothVectors (S i) (πi π i) (ent i v)).1 : π.E) =
      ((wp S s hs hS w).cas : ℂ) • v.1 - (CasimirOnSmoothVectors (Sp S s hs hS) π v).1 := by
    rw [Cas_pi, Sym.CoefficientSystem.pi_casimir_eq_sum, Finset.sum_sub_distrib, Complex.ofReal_sum, Finset.sum_smul]
  rw [← Complex.re_sum]
  show (∑ i, ⟪(v.1 : π.E), (((w i).cas : ℂ) • v.1 - (CasimirOnSmoothVectors (S i) (πi π i) (ent i v)).1 : π.E)⟫_ℂ).re = _
  rw [← inner_sum, key]
theorem ent_lap (hcl : ∀ x ∈ SmoothInvariantCochains π (wp S s hs hS w), dd π (wp S s hs hS w) x = 0) {x} (hx : x ∈ SmoothInvariantCochains π (wp S s hs hS w)) (i : I)
    (e0 : ∀ i, Finset (ι i) × δ i) : ds (πi π i) (w i) (slS x i e0) = 0 ∧ dd (πi π i) (w i) (slS x i e0) = 0 := by
  let f : ∀ i, (∀ i, Finset (ι i) × δ i) → ℝ := fun i e => qf (w i) (ent i (x (eJ e)))
  let N : ∀ i, (∀ i, Finset (ι i) × δ i) → ℝ := fun i e => ∑ p, ‖ds (πi π i) (w i) (slS x i e) p‖ ^ 2 + ∑ p, ‖dd (πi π i) (w i) (slS x i e) p‖ ^ 2
  have hN : ∀ i e, 0 ≤ N i e := fun i e => add_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
  have hf : ∀ i e, ∑ q, f i (Function.update e i q) = N i e := fun i e => sum_quadraticForm_eq_norm_sq_add (w i) (slice_mem_cochains hx i e)
  have hs2 : ∀ i, ∑ e, N i e = (Fintype.card (Finset (ι i) × δ i) : ℝ) * ∑ e, f i e := fun i => by
    simp only [← hf]; exact sum_sum_update_eq_card_mul₂ i (f i)
  have hc : ∀ i, 0 < (Fintype.card (Finset (ι i) × δ i) : ℝ) := fun i => by
    haveI : Nonempty (Finset (ι i) × δ i) := ⟨e0 i⟩
    exact_mod_cast Fintype.card_pos
  have ha : ∀ i, 0 ≤ ∑ e, f i e := fun i => by
    have : 0 ≤ ∑ e, N i e := Finset.sum_nonneg fun e _ => hN i e
    rw [hs2] at this
    exact nonneg_of_mul_nonneg_right this (hc i)
  have h0 : ∑ i, ∑ e, f i e = 0 := by
    rw [Finset.sum_comm]
    simp only [f, sum_quadraticForm_factors]
    rw [Fintype.sum_equiv eJ _ (fun p => qf (wp S s hs hS w) (x p)) fun _ => rfl, sum_quadraticForm_eq_norm_sq_add _ hx, hcl x hx]
    have h2 : ds π (wp S s hs hS w) x = 0 := by
      have := ip_dd_eq_ip_ds (wp S s hs hS w) x (ds π (wp S s hs hS w) x)
      rw [hcl _ (ds_mem_smoothInvariantCochains _ hx), map_zero] at this
      exact eq_zero_of_ip_self_eq_zero this.symm
    simp [h2]
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => ha i).1 h0 i (Finset.mem_univ _)
  have h2 : ∑ e, N i e = 0 := by rw [hs2, h1, mul_zero]
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun e _ => hN i e).1 h2 e0 (Finset.mem_univ _)
  have n1 : 0 ≤ ∑ p, ‖ds (πi π i) (w i) (slS x i e0) p‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  have n2 : 0 ≤ ∑ p, ‖dd (πi π i) (w i) (slS x i e0) p‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  have z1 : ∑ p, ‖ds (πi π i) (w i) (slS x i e0) p‖ ^ 2 = 0 := by
    have : N i e0 = _ := rfl
    linarith
  have z2 : ∑ p, ‖dd (πi π i) (w i) (slS x i e0) p‖ ^ 2 = 0 := by
    have : N i e0 = _ := rfl
    linarith
  exact ⟨eq_zero_of_ip_self_eq_zero (by rw [ip_self_eq_sum_norm_sq, z1]; simp), eq_zero_of_ip_self_eq_zero (by rw [ip_self_eq_sum_norm_sq, z2]; simp)⟩
theorem casimir_factor_entry_eq_smul (hcl : ∀ x ∈ SmoothInvariantCochains π (wp S s hs hS w), dd π (wp S s hs hS w) x = 0) {x} (hx : x ∈ SmoothInvariantCochains π (wp S s hs hS w)) (i : I) (p) :
    (CasimirOnSmoothVectors (S i) (πi π i) (ent i (x p))).1 = ((w i).cas : ℂ) • (x p).1 := by
  let e0 := eJ.symm p
  obtain ⟨a, b⟩ := ent_lap hcl hx i e0
  have h := kuga_gen (w i) (slice_mem_cochains hx i e0)
  rw [a, b, map_zero, map_zero, add_zero] at h
  have h1 := congrArg Subtype.val (congrFun h (e0 i))
  have e : Function.update e0 i (e0 i) = e0 := Function.update_eq_self _ _
  have e' : slS x i e0 (e0 i) = ent i (x p) := by
    simp only [slS, e]
    show ent i (x (eJ (eJ.symm p))) = _
    rw [Equiv.apply_symm_apply]
  simp only [Pi.sub_apply, Pi.smul_apply, PP_apply₂, e'] at h1
  exact (sub_eq_zero.1 h1.symm).symm
end UnitaryBaseChange.Sw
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
namespace UnitaryBaseChange.Sw
open UnitaryBaseChange.SmoothVectorEstimates SP
variable {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {ι κ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] {S : Sym G A ι κ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : S.CoefficientSystem δ)
  (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
  {Y : SymplecticTransfer.URep G} {σ : UnitaryContinuousRep G} {T : Y.E →L[ℂ] σ.E} (hT : ∀ g u, T (Y.ρ g u) = σ.ρ g (T u))
include hT
omit μ in
theorem adj_int (g : G) (x : σ.E) : ContinuousLinearMap.adjoint T (σ.ρ g x) = Y.ρ g (ContinuousLinearMap.adjoint T x) := by
  refine ext_inner_left ℂ fun u => ?_
  have h := hT g⁻¹ u
  rw [ContinuousLinearMap.adjoint_inner_right, r_adj σ, r_adj (ur Y) g u, ContinuousLinearMap.adjoint_inner_right]
  show _ = ⟪T (Y.ρ g⁻¹ u), x⟫_ℂ
  rw [h]
theorem intertwiner_mem_smoothVectors {a : Y.E} (h : a ∈ SmoothVectors₄ S (ur Y)) : T a ∈ SmoothVectors₄ S σ := by
  have := IsLocallySmooth.comp (L := S.toLG) h (Θ := fun z => T z) (T.restrictScalars ℝ).contDiff
  show IsLocallySmooth S.toLG fun y => σ.ρ y (T a)
  simpa only [← hT] using this
theorem adjoint_mem_smoothVectors {v : σ.E} (h : v ∈ SmoothVectors₄ S σ) : ContinuousLinearMap.adjoint T v ∈ SmoothVectors₄ S (ur Y) := by
  have := IsLocallySmooth.comp (L := S.toLG) h (Θ := fun z => ContinuousLinearMap.adjoint T z) ((ContinuousLinearMap.adjoint T).restrictScalars ℝ).contDiff
  show IsLocallySmooth S.toLG fun y => Y.ρ y (ContinuousLinearMap.adjoint T v)
  simpa only [adj_int hT] using this
theorem lieDerivative_intertwiner {a : Y.E} (h : a ∈ SmoothVectors₄ S (ur Y)) (Z) : S.DL σ Z (T a) = T (S.DL (ur Y) Z a) := by
  have := cL T (hD0 h Z)
  have e : (fun t => T ((ur Y).ρ (S.ex Z t) a)) = fun t => σ.ρ (S.ex Z t) (T a) := funext fun t => hT _ _
  rw [e] at this
  exact this.deriv
theorem T_Cas (a : SmoothVectors₄ S (ur Y)) : (CasimirOnSmoothVectors S σ ⟨T a.1, intertwiner_mem_smoothVectors hT a.2⟩).1 = T (CasimirOnSmoothVectors S (ur Y) a).1 := by
  rw [Cas_coe, Cas_coe]
  simp only [map_sub, map_sum]
  have e : ∀ Z Z', S.DL σ Z (S.DL σ Z' (T a.1)) = T (S.DL (ur Y) Z (S.DL (ur Y) Z' a.1)) := fun Z Z' => by
    rw [lieDerivative_intertwiner hT a.2, lieDerivative_intertwiner hT (DL_mem_smooth a.2 _)]
  simp only [e]
theorem adjoint_mem_Zc_of_casimir_eigenvector (v : SmoothVectors₄ S σ) {c : ℝ} (hv : (CasimirOnSmoothVectors S σ v).1 = (c : ℂ) • v.1) : ContinuousLinearMap.adjoint T v.1 ∈ WeakCasimirEigenspace S (ur Y) c := fun a => by
  rw [ContinuousLinearMap.adjoint_inner_right, ← T_Cas hT a]
  have := Cas_sym (⟨T a.1, intertwiner_mem_smoothVectors hT a.2⟩ : SmoothVectors₄ S σ) v
  simp only [Submodule.coe_inner] at this
  rw [this, hv, inner_smul_right, inner_smul_right, ContinuousLinearMap.adjoint_inner_right]
include μ in
theorem casimirActsByScalar_of_adjoint_ne_zero (v : SmoothVectors₄ S σ) {c : ℝ} (hv : (CasimirOnSmoothVectors S σ v).1 = (c : ℂ) • v.1) (h0 : ContinuousLinearMap.adjoint T v.1 ≠ 0) : S.CasimirActsByScalar (ur Y) c := by
  have ci := CI_Zc (S := S) (π := ur Y) c
  rcases Y.irr _ ci.1 ci.2 with e | e
  · exfalso; apply h0
    have := adjoint_mem_Zc_of_casimir_eigenvector hT v hv
    rw [e] at this
    exact (Submodule.mem_bot ℂ).1 this
  · intro a ha
    have := casimir_eq_smul_of_mem_Zc μ (v := ⟨a, ha⟩) (c := c) (by rw [e]; trivial)
    rwa [Cas_coe] at this
theorem Cs_map {x} (hx : x ∈ SmoothInvariantCochains σ w) : (fun p => (⟨ContinuousLinearMap.adjoint T (x p).1, adjoint_mem_smoothVectors hT (x p).2⟩ : SmoothVectors₄ S (ur Y))) ∈ SmoothInvariantCochains (ur Y) w := by
  show val _ ∈ w.RelativeLieCochains (ur Y)
  have h : val x ∈ w.RelativeLieCochains σ := hx
  refine (mem_Co w).2 fun k hk => ?_
  have := (mem_Co w).1 h k hk
  funext p
  have e := congrArg (ContinuousLinearMap.adjoint T) (congrFun this p)
  simp only [matrixTensorOperator_apply, map_sum, map_smul] at e
  simp only [matrixTensorOperator_apply]
  refine Eq.trans (Finset.sum_congr rfl fun q _ => ?_) e
  congr 1
  exact (adj_int hT k _).symm
end UnitaryBaseChange.Sw
end
end
section
open MeasureTheory Matrix Filter Topology Module
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
open scoped Kronecker InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.Sw
open UnitaryBaseChange.SmoothVectorEstimates SP
variable {I : Type} [Fintype I] [LinearOrder I] {G A ι κ : I → Type} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  [∀ i, IsTopologicalGroup (G i)] [∀ i, LocallyCompactSpace (G i)] [∀ i, T2Space (G i)]
  [∀ i, SecondCountableTopology (G i)] [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
  [∀ i, NormedRing (A i)] [∀ i, NormedAlgebra ℝ (A i)] [∀ i, FiniteDimensional ℝ (A i)]
  [∀ i, Fintype (ι i)] [∀ i, LinearOrder (ι i)] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
  {S : ∀ i, Sym (G i) (A i) (ι i) (κ i)} {s : ℝ} {hs : s = 1 ∨ s = -1} {hS : ∀ i, (S i).s = s}
  {δ : I → Type} [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)] (w : ∀ i, (S i).CoefficientSystem (δ i)) {π : UnitaryContinuousRep (∀ i, G i)}
def dS : FactorSubgroupMatrixData G (fun i => Finset (ι i) × δ i) where
  K i := (S i).K
  τ i k := LC (S i) k ⊗ₖ (w i).W k
  hτ i k hk := by rw [conjTranspose_kronecker, LC_conjTranspose hk, W_inv (w i) hk]
theorem Ci_eq (i : I) (σ : UnitaryContinuousRep (G i)) : (dS w).FactorInvariantCochains₂ i σ = (w i).RelativeLieCochains σ := by
  ext c; rw [mem_Ci, mem_Co]; rfl
theorem mem_W_iff {D : FactorSubgroupMatrixData G (fun i => Finset (ι i) × δ i)} {i : I} {c : (∀ i, Finset (ι i) × δ i) → π.E} :
    c ∈ D.W π i ↔ ∀ e, (fun q => c (Function.update e i q)) ∈ D.FactorInvariantCochains₂ i (πi π i) := by
  constructor
  · intro h e
    refine (mem_Ci D).2 fun k hk => funext fun q => ?_
    have := congrFun ((mem_W D).1 h k hk) (Function.update e i q)
    rw [U_ap] at this
    simp only [Function.update_self, Function.update_idem] at this
    rw [matrixTensorOperator_apply]
    exact this
  · intro h
    refine (mem_W D).2 fun k hk => funext fun e => ?_
    have := congrFun ((mem_Ci D).1 (h e) k hk) (e i)
    rw [matrixTensorOperator_apply] at this
    rw [U_ap]
    simp only [Function.update_eq_self] at this
    exact this
theorem Co_iff (c : Finset (Σₗ i, ι i) × (∀ i, δ i) → π.E) : c ∈ (wp S s hs hS w).RelativeLieCochains π ↔ (fun e => c (eJ e)) ∈ (dS w).JointInvariantCochains π := by
  have key : ∀ (i : I) (e : ∀ i, Finset (ι i) × δ i), slc c (fun j => (e j).1) (fun j => (e j).2) i =
      fun q => c (eJ (Function.update e i q)) := fun i e => by
    funext q; rw [eJ_update]; rfl
  rw [Sym.CoefficientSystem.pi_mem_Co, mem_Cc]
  constructor
  · intro h i
    refine mem_W_iff.2 fun e => ?_
    rw [Ci_eq, ← key]
    exact h i _ _
  · intro h i F d
    have := mem_W_iff.1 (h i) fun j => (F j, d j)
    rw [Ci_eq, ← key] at this
    exact this
theorem bd_gen (X : SymplecticTransfer.URep (∀ i, G i)) (Y : ∀ i, SymplecticTransfer.URep (G i)) (hT : ∀ i, ∃ T ∈ FactorIntertwiners X (Y i), T ≠ 0)
    (hfd : ∀ i, FiniteDimensional ℂ ((w i).RelativeLieCochains (ur (Y i)))) :
    FiniteDimensional ℂ ((wp S s hs hS w).RelativeLieCochains (ur X)) ∧
      finrank ℂ ((wp S s hs hS w).RelativeLieCochains (ur X)) ≤ ∏ i, finrank ℂ ((w i).RelativeLieCochains (ur (Y i))) := by
  haveI : ∀ i, FiniteDimensional ℂ (FactorRepCochains (dS w) (Y i)) := fun i => by
    show FiniteDimensional ℂ ((dS w).FactorInvariantCochains₂ i (ur (Y i)))
    rw [Ci_eq]; exact hfd i
  obtain ⟨a, b⟩ := bound (D := dS w) X Y hT
  let f := LinearEquiv.funCongrLeft ℂ (ur X).E (eJ (ι := ι) (δ := δ))
  have hm : ((wp S s hs hS w).RelativeLieCochains (ur X)).map f.toLinearMap = (dS w).JointInvariantCochains (ur X) := by
    ext c
    constructor
    · rintro ⟨c', h, rfl⟩
      exact (Co_iff w c').1 h
    · intro h
      refine ⟨f.symm c, (Co_iff w _).2 ?_, f.apply_symm_apply c⟩
      have : (fun e => f.symm c (eJ e)) = c := f.apply_symm_apply c
      rw [this]; exact h
  let E := LinearEquiv.ofSubmodules f _ _ hm
  refine ⟨E.symm.finiteDimensional, ?_⟩
  rw [E.finrank_eq]
  refine b.trans (le_of_eq (Finset.prod_congr rfl fun i _ => ?_))
  show finrank ℂ ((dS w).FactorInvariantCochains₂ i (ur (Y i))) = _
  rw [Ci_eq]
variable {w} (μ : ∀ i, Measure (G i)) [∀ i, (μ i).IsHaarMeasure] [∀ i, (μ i).IsMulRightInvariant]
  (μp : Measure (∀ i, G i)) [μp.IsHaarMeasure] [μp.IsMulRightInvariant]
include μp in
theorem Cs_ne {x : Finset (Σₗ i, ι i) × (∀ i, δ i) → π.E} (hx : x ∈ (wp S s hs hS w).RelativeLieCochains π) (h0 : x ≠ 0) :
    ∃ y ∈ SmoothInvariantCochains π (wp S s hs hS w), y ≠ 0 := by
  by_contra hn
  push Not at hn
  have e : (((SmoothInvariantCochains π (wp S s hs hS w)).map val : Submodule ℂ _) : Set (Finset (Σₗ i, ι i) × (∀ i, δ i) → π.E)) ⊆ {0} := by
    rintro _ ⟨y, hy, rfl⟩
    rw [hn y hy]; exact map_zero val
  have := closure_mono e (Co_dense (wp S s hs hS w) μp hx)
  rw [closure_singleton] at this
  exact h0 this
include μ μp in
theorem wt_gen (X : SymplecticTransfer.URep (∀ i, G i))
    (hne : (wp S s hs hS w).RelativeLieCochains (ur X) ≠ ⊥)
    (hcl : ∀ c ∈ (wp S s hs hS w).RelativeLieCochains (ur X), (∀ p, (Sp S s hs hS).SmV (ur X) (c p)) → (wp S s hs hS w).d (ur X) c = 0)
    (i : I) (Y : SymplecticTransfer.URep (G i)) {T} (hT : T ∈ FactorIntertwiners X Y) (n : T ≠ 0) :
    (∃ y ∈ SmoothInvariantCochains (ur Y) (w i), y ≠ 0) ∧ ∀ y ∈ SmoothInvariantCochains (ur Y) (w i), dd (ur Y) (w i) y = 0 := by
  have cl : ∀ x ∈ SmoothInvariantCochains (ur X) (wp S s hs hS w), dd (ur X) (wp S s hs hS w) x = 0 := fun x hx =>
    val_inj (by rw [← d_val, map_zero]; exact hcl _ hx fun p => (x p).2)
  obtain ⟨c, hc, c0⟩ := (Submodule.ne_bot_iff _).1 hne
  obtain ⟨x, hx, x0⟩ := Cs_ne μp hc c0
  obtain ⟨p, hp⟩ : ∃ p, x p ≠ 0 := by
    by_contra hn
    push Not at hn
    exact x0 (funext hn)
  have hp' : (x p).1 ≠ 0 := fun e => hp (Subtype.ext e)
  obtain ⟨T', hT', h0⟩ : ∃ T' ∈ FactorIntertwiners X Y, ContinuousLinearMap.adjoint T' (x p).1 ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hp' (sep X hT n hn)
  have hT2 : ∀ g u, T' (Y.ρ g u) = (πi (ur X) i).ρ g (T' u) := hT'
  have hv := casimir_factor_entry_eq_smul cl hx i p
  have hc' := casimirActsByScalar_of_adjoint_ne_zero (μ i) hT2 (ent i (x p)) hv h0
  refine ⟨⟨_, Cs_map (w i) hT2 (slice_mem_cochains hx i (eJ.symm p)), fun e => ?_⟩, fun y hy => dd_eq_zero_of_casimirActsByScalar (w i) hc' hy⟩
  have := congrArg Subtype.val (congrFun e ((eJ.symm p) i))
  apply h0
  have e2 : eJ (Function.update (eJ.symm p) i ((eJ.symm p) i)) = p := by
    rw [Function.update_eq_self, Equiv.apply_symm_apply]
  simp only [slS, e2] at this
  exact this
end UnitaryBaseChange.Sw
end
end
section
open MeasureTheory MeasureTheory.Measure Matrix
noncomputable section
namespace UnitaryBaseChange
open LocalHarmonicAnalysis.Lr.A LocalHarmonicAnalysis.Lr
theorem gl_right {𝕜 : Type} [RCLike 𝕜] (n : ℕ) (μ : Measure (G 𝕜 n)) [μ.IsHaarMeasure] :
    μ.IsMulRightInvariant := by
  have : SecondCountableTopology (G 𝕜 n) := (isOpenEmbedding_eG (𝕜 := 𝕜) (n := n)).isEmbedding.secondCountableTopology
  have h1 := νG_haar (𝕜 := 𝕜) (n := n) addHaar
  have h2 := νG_right (𝕜 := 𝕜) (n := n) addHaar
  rw [isMulLeftInvariant_eq_smul μ (νG (𝕜 := 𝕜) (n := n) addHaar)]
  infer_instance
theorem complexGL_haar_isMulRightInvariant (N : ℕ) [MeasurableSpace (GL (Fin N) ℂ)] [BorelSpace (GL (Fin N) ℂ)]
    (μ : MeasureTheory.Measure (GL (Fin N) ℂ)) [μ.IsHaarMeasure] : μ.IsMulRightInvariant := by
  have hm : ‹MeasurableSpace (GL (Fin N) ℂ)› = borel _ := BorelSpace.measurable_eq
  subst hm
  exact gl_right (𝕜 := ℂ) N μ
end UnitaryBaseChange
end
end
section
open MeasureTheory Matrix Filter Topology Module
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
open scoped Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange
open UnitaryBaseChange.SmoothVectorEstimates UnitaryBaseChange.Sw UnitaryBaseChange.SP UnitaryBaseChange.Wt
variable {N : ℕ} {I : Type} [Fintype I] [LinearOrder I] {d : I → ℕ} {ξ : ∀ i, GL (Fin N) ℂ →* WeilDeligneTheory.Mat (d i) ℂ}
  {a : I → Fin N → ℤ} (hw : ∀ i, DefiniteUnitaryGroup.IsHighestWeightRep (a i) (ξ i))
abbrev cfP : (symP N I).CoefficientSystem (∀ i, Fin (d i) × Fin (d i)) :=
  Sym.CoefficientSystem.pi (fun _ => complexGLSymmetricSpace N) (-1) (Or.inr rfl) (generalLinearSymmetricSpace_sign N I) fun i => generalLinearCoefficientSystem (hw i)
theorem Co_of_Cs {dd : ℕ} {w : (complexGLSymmetricSpace N).CoefficientSystem (Fin dd × Fin dd)} {Y : SymplecticTransfer.URep (GL (Fin N) ℂ)} (b : ℕ)
    (h : FiniteDimensional ℂ (SmoothInvariantCochains (ur Y) w) ∧ finrank ℂ (SmoothInvariantCochains (ur Y) w) ≤ b) :
    FiniteDimensional ℂ (w.RelativeLieCochains (ur Y)) ∧ finrank ℂ (w.RelativeLieCochains (ur Y)) ≤ b := by
  obtain ⟨f, hb⟩ := h
  haveI := complexGL_haar_isMulRightInvariant N (Measure.haar : Measure (GL (Fin N) ℂ))
  have e := Co_eq (π := ur Y) w (Measure.haar : Measure (GL (Fin N) ℂ))
  rw [← e]
  exact ⟨inferInstance, (Submodule.finrank_map_le _ _).trans hb⟩
theorem archimedeanWeightProperties_pi (h1 : W1) (h3 : W3S) (h4 : W4S) : ArchimedeanWeightProperties a (symP N I) (cfP hw) := by
  haveI := complexGL_haar_isMulRightInvariant N (Measure.haar : Measure (GL (Fin N) ℂ))
  refine ⟨fun X hne hcl i Y ⟨T, hT, n⟩ u₀ hu₀ φ hφ => ?_, fun hz X hcl hocc hb => ?_⟩
  · obtain ⟨c1, c2⟩ := wt_gen (fun _ : I => (Measure.haar : Measure (GL (Fin N) ℂ))) (Measure.pi fun _ : I => Measure.haar) X hne hcl i Y hT n
    exact h3 h1 N (d i) (a i) (ξ i) (hw i) Y c1 c2 u₀ hu₀ φ hφ
  · by_cases hne : (cfP hw).RelativeLieCochains (ur X) = ⊥
    · rw [hne]
      exact ⟨inferInstance, by simp⟩
    obtain rfl : a = 0 := funext hz
    choose Y hY using hocc
    have main : ∀ i, FiniteDimensional ℂ ((generalLinearCoefficientSystem (hw i)).RelativeLieCochains (ur (Y i))) ∧ finrank ℂ ((generalLinearCoefficientSystem (hw i)).RelativeLieCochains (ur (Y i))) ≤ 2 ^ N := fun i => by
      obtain ⟨⟨T, hT, n⟩, u₀, hu₀, φ, hφ⟩ := hY i
      obtain ⟨c1, c2⟩ := wt_gen (fun _ : I => (Measure.haar : Measure (GL (Fin N) ℂ))) (Measure.pi fun _ : I => Measure.haar) X hne hcl i (Y i) hT n
      exact Co_of_Cs _ (h4 h1 N (d i) (ξ i) (hw i) (Y i) c2 u₀ hu₀ φ hφ (hb i (Y i) ⟨T, hT, n⟩ u₀ hu₀ φ hφ))
    obtain ⟨f, hf⟩ := bd_gen (fun i => generalLinearCoefficientSystem (hw i)) X Y (fun i => (hY i).1) fun i => (main i).1
    refine ⟨f, hf.trans ((Finset.prod_le_prod' fun i _ => (main i).2).trans ?_)⟩
    rw [Finset.prod_const, Finset.card_univ, ← pow_mul]
end UnitaryBaseChange
end
end
