import Gln.Functoriality.SmallRank.RealGroups.SymmetricSpaces.CayleyTransform
import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.Differentials
import Gln.Functoriality.SmallRank.RealGroups.ChainMapKernels.FockAlgebra
import Gln.Functoriality.SmallRank.RealGroups.ChainMapKernels.Convolution
import Gln.Functoriality.SmallRank.RealGroups.ChainMapKernels.Defs
import Gln.Functoriality.SmallRank.RealGroups.ChainMapKernels.FrobeniusNorm
import Gln.Functoriality.SmallRank.RealGroups.ChainMapKernels.LinearCombinations
section
open Matrix Filter Topology
open scoped ComplexOrder MatrixOrder
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.FockAlgebraHomotopy
open UnitaryBaseChange Sy
variable {n : ℕ}
theorem sq_cont : ContinuousOn (fun a : Matrix (Fin n) (Fin n) ℂ => CFC.sqrt a) {a | a.PosDef} := by
  open scoped Matrix.Norms.L2Operator in
  exact (CFC.continuousOn_sqrt (A := Matrix (Fin n) (Fin n) ℂ)).mono fun a ha =>
    Matrix.nonneg_iff_posSemidef.2 (Set.mem_setOf.1 ha).posSemidef
open scoped Matrix.Norms.Operator
theorem continuous_hY : Continuous (hY (n := n)) := by
  unfold hY; fun_prop
theorem sq_spec {a : Matrix (Fin n) (Fin n) ℂ} (h : a.PosDef) : CFC.sqrt a * (CFC.sqrt a)ᴴ = a := by
  have h0 : 0 ≤ a := Matrix.nonneg_iff_posSemidef.2 h.posSemidef
  have hs : IsSelfAdjoint (CFC.sqrt a) := (CFC.sqrt_nonneg a).isSelfAdjoint
  rw [← star_eq_conjTranspose, hs.star_eq]
  exact CFC.sqrt_mul_sqrt_self a h0
theorem sq_unit {a : Matrix (Fin n) (Fin n) ℂ} (h : a.PosDef) : IsUnit (CFC.sqrt a) := by
  have e := sq_spec h
  have u : IsUnit a := h.isUnit
  rw [← e] at u
  exact isUnit_of_mul_isUnit_left u
theorem sec_ex : ∃ σ : (ιP n → ℝ) → GL (Fin n) ℂ, ContinuousOn σ (Uset n) ∧ ∀ w ∈ Uset n, act (σ w).val 0 = w := by
  classical
  let σ : (ιP n → ℝ) → GL (Fin n) ℂ := fun w => if h : w ∈ Uset n then (sq_unit (a := hY w) h).unit else 1
  have e : ∀ w ∈ Uset n, (σ w).val = CFC.sqrt (hY w) := fun w h => by simp [σ, h]
  refine ⟨σ, ?_, fun w h => ?_⟩
  · refine ((complexGLSymmetricSpace n).emb.continuousOn_iff).2 ?_
    exact (sq_cont.comp continuous_hY.continuousOn fun w h => h).congr e
  · rw [act_zero, e w h, sq_spec h, crd_half_hY_sub_one]
def Lw (a : M n) : (ιP n → ℝ) →ₗ[ℝ] (ιP n → ℝ) where
  toFun w := hermitianCoordinateVector (a * (∑ i, w i • HermitianBasisMatrix₂ i) * aᴴ)
  map_add' u v := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, mul_add, add_mul, hermitianCoordinate_add]
  map_smul' c u := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, mul_smul_comm, smul_mul_assoc, hermitianCoordinate_smul, RingHom.id_apply]
theorem chart_action_affine (a : M n) (w : ιP n → ℝ) : act a w = act a 0 + Lw a w := by
  rw [act, act, hY, hY_zero_eq_one, Lw, LinearMap.coe_mk, AddHom.coe_mk, ← hermitianCoordinate_add]
  congr 1
  simp only [mul_add, add_mul, mul_one, mul_smul_comm, smul_mul_assoc, smul_add, smul_smul, smul_sub]
  norm_num
  abel
theorem smul_mem_Uset {w : ιP n → ℝ} (h : w ∈ Uset n) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : t • w ∈ Uset n := by
  have e : hY (t • w) = (1 - t) • (1 : M n) + t • hY w := by
    simp only [hY, smul_add, Pi.smul_apply, Finset.smul_sum, smul_smul, sub_smul, one_smul, smul_eq_mul]
    rw [show ∀ a b c : M n, a - b + (b + c) = a + c from fun a b c => by abel]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1; ring
  rcases h0.eq_or_lt with rfl | ht
  · show (hY _).PosDef
    rw [zero_smul, hY_zero_eq_one]; exact PosDef.one
  · show (hY _).PosDef
    rw [e, add_comm]
    exact (PosDef.smul h ht).add_posSemidef (PosSemidef.one.smul (sub_nonneg.2 h1))
end TwistedTraceFormula.FockAlgebraHomotopy
end
end
section
open Matrix Filter Topology MeasureTheory Set
open scoped ContDiff Kronecker Matrix.Norms.Operator Pointwise unitInterval Nat
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.FockAlgebraHomotopy
open UnitaryBaseChange LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas TwistedTraceFormula.RingValuedConvolution
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ]
theorem aff (N : ℕ) : Aff (SymmetricComplexGL N) where
  lin := ⟨fun x => Lw x.val, fun x w => chart_action_affine x.val w⟩
  sec := sec_ex
  cvx w h t h0 h1 := smul_mem_Uset h h0 h1
def rho : RealExteriorMatrix (Sy.ιP N) →ₐ[ℝ] CochainMatrix N δ := AlgHom.ofLinearMap
  { toFun := fun m => m.map Complex.ofReal ⊗ₖ (1 : Matrix δ δ ℂ)
    map_add' := fun a b => by ext p q; simp [kroneckerMap_apply, add_mul]
    map_smul' := fun c a => by ext p q; simp [kroneckerMap_apply, mul_assoc] }
  (by simp [Matrix.map_one])
  (fun a b => by
    show (a * b).map Complex.ofReal ⊗ₖ (1 : Matrix δ δ ℂ) = (a.map Complex.ofReal ⊗ₖ (1 : Matrix δ δ ℂ)) * (b.map Complex.ofReal ⊗ₖ (1 : Matrix δ δ ℂ))
    rw [mapM, ← mul_kronecker_mul, Matrix.mul_one])
theorem rho_ap (m : RealExteriorMatrix (Sy.ιP N)) : (rho m : CochainMatrix N δ) = m.map Complex.ofReal ⊗ₖ (1 : Matrix δ δ ℂ) := rfl
def oneTensorMatrix (D : Matrix δ δ ℂ) : CochainMatrix N δ := (1 : Matrix (Finset (Sy.ιP N)) (Finset (Sy.ιP N)) ℂ) ⊗ₖ D
theorem oD_map_mul (a b : Matrix δ δ ℂ) : (oneTensorMatrix (a * b) : CochainMatrix N δ) = oneTensorMatrix a * oneTensorMatrix b := by
  rw [oneTensorMatrix, oneTensorMatrix, oneTensorMatrix, ← mul_kronecker_mul, Matrix.mul_one]
theorem oneTensorMatrix_one : (oneTensorMatrix 1 : CochainMatrix N δ) = 1 := by simp [oneTensorMatrix]
theorem rho_mul_oD_comm (m : RealExteriorMatrix (Sy.ιP N)) (D : Matrix δ δ ℂ) : (rho m : CochainMatrix N δ) * oneTensorMatrix D = oneTensorMatrix D * rho m := by
  rw [rho_ap, oneTensorMatrix, ← mul_kronecker_mul, ← mul_kronecker_mul]; simp
variable (w : (SymmetricComplexGL N).CoefficientSystem δ)
def wW (g : GC N) : CochainMatrix N δ := oneTensorMatrix (w.W g)
theorem wW_map_mul (g g' : GC N) : wW w (g * g') = wW w g * wW w g' := by simp [wW, oD_map_mul]
theorem wW_map_one : wW w 1 = 1 := by simp [wW, oneTensorMatrix_one]
theorem wW_mul_wW_inv (g : GC N) : wW w g * wW w g⁻¹ = 1 := by rw [← wW_map_mul, mul_inv_cancel, wW_map_one]
theorem wW_inv_mul_wW (g : GC N) : wW w g⁻¹ * wW w g = 1 := by rw [← wW_map_mul, inv_mul_cancel, wW_map_one]
theorem tW_eq_rho_mul (Φ : GC N → RealExteriorMatrix (Sy.ιP N)) (x) : tW w Φ x = rho (Φ x) * wW w x := by
  rw [tW, rho_ap, wW, oneTensorMatrix, ← mul_kronecker_mul]; simp
theorem kA_eq_rho_exteriorAdjoint_mul (g : GC N) : kA w g = rho (Lam ((SymmetricComplexGL N).adp g)) * wW w g := by
  rw [kA, rho_ap, wW, oneTensorMatrix, ← mul_kronecker_mul]; simp
theorem e1_eq (i : Sy.ιP N) : (e1 i : CochainMatrix N δ) = rho (ep i) := by
  rw [rho_ap, e1, ep]; congr 1; exact (eps_map Complex.ofRealHom i).symm
def dWm (Z : (SymmetricComplexGL N).g) : CochainMatrix N δ := oneTensorMatrix (w.dW Z)
theorem eW_eq_e1_mul (i : Sy.ιP N) : eW w i = e1 i * dWm w ((SymmetricComplexGL N).Y i) := by
  rw [eW, e1, dWm, oneTensorMatrix, ← mul_kronecker_mul]; simp
theorem wW_eq_tW_one : wW w = tW w fun _ => 1 := by
  funext x; rw [tW_eq_rho_mul, map_one, one_mul]
theorem sm_LL_wW : IsLocallySmoothRestriction (LL N) (wW w) := smM fun p q x => by
  have e2 : IsLocallySmoothRestriction (LL N) fun x => w.W x p.2 q.2 := fun x => w.sm p.2 q.2 x
  have := (((smooth_const_lieGroup (L := LL N) (((1 : Matrix (Finset (Sy.ιP N)) (Finset (Sy.ιP N)) ℂ) p.1 q.1))).mul e2) x)
  exact this
theorem dL_wW_eq_dWm_mul (Z x) : dL (LL N) Z (wW w) x = dWm w Z * wW w x := by
  rw [← dLm_eq (sm_LL_wW w), wW_eq_tW_one, entrywiseLeftDeriv_tW (smooth_const_lieGroup _)]
  simp [dL, wW, dWm, oneTensorMatrix, ← mul_kronecker_mul, tW, Matrix.map_one]
theorem dR_wW_eq_mul_dWm (Z x) : rightLieDerivative₂ (LL N) Z (wW w) x = wW w x * dWm w Z := by
  rw [← dRm_eq (sm_LL_wW w), wW_eq_tW_one, dRm_tW (smooth_const_lieGroup _)]
  simp [rightLieDerivative₂, wW, dWm, oneTensorMatrix, ← mul_kronecker_mul, tW, Matrix.map_one]
end TwistedTraceFormula.FockAlgebraHomotopy
end
end
section
open Matrix Filter Topology MeasureTheory Set
open scoped ContDiff Kronecker Matrix.Norms.Operator Pointwise unitInterval Nat
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.FockAlgebraHomotopy
open UnitaryBaseChange LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas TwistedTraceFormula.RingValuedConvolution
section deg
variable {X Y Z : Type} {ι : Type} [Fintype ι] [LinearOrder ι]
def IsMatrixOfDegree {R : Type} [Zero R] {X Y : Type} (d : X → ℤ) (d' : Y → ℤ) (c : ℤ) (m : Matrix X Y R) : Prop := ∀ P Q, m P Q ≠ 0 → d' Q = d P + c
theorem IsMatrixOfDegree.mul {R : Type} [Semiring R] [Fintype Y] {d : X → ℤ} {d' : Y → ℤ} {d'' : Z → ℤ} {c c' : ℤ} {a : Matrix X Y R} {b : Matrix Y Z R}
    (h : IsMatrixOfDegree d d' c a) (h' : IsMatrixOfDegree d' d'' c' b) : IsMatrixOfDegree d d'' (c + c') (a * b) := fun P Q e => by
  obtain ⟨R, _, r⟩ := Finset.exists_ne_zero_of_sum_ne_zero e
  have := h P R (left_ne_zero_of_mul r)
  have := h' R Q (right_ne_zero_of_mul r)
  omega
abbrev dc (P : Finset ι) : ℤ := P.card
theorem Dz_neg_one_ep (i : ι) : IsMatrixOfDegree dc dc (-1) (ep i : RealExteriorMatrix ι) := fun P Q e => by
  have := eps_deg i P Q e
  simp only [dc]; omega
theorem Dz_one_io (i : ι) : IsMatrixOfDegree dc dc 1 (io i : RealExteriorMatrix ι) := fun P Q e => by
  have := eps_deg i Q P e
  simp only [dc]; omega
theorem Dz_zero_of_card_ne {m : RealExteriorMatrix ι} (h : ∀ P Q : Finset ι, P.card ≠ Q.card → m P Q = 0) : IsMatrixOfDegree dc dc 0 m := fun P Q e => by
  by_contra c
  exact e (h P Q fun d => c (by simp [dc, d]))
theorem IsMatrixOfDegree.add {c : ℤ} {a b : RealExteriorMatrix ι} (h : IsMatrixOfDegree dc dc c a) (h' : IsMatrixOfDegree dc dc c b) : IsMatrixOfDegree dc dc c (a + b) := fun P Q e => by
  by_cases x : a P Q = 0
  · exact h' P Q fun y => e (by simp [x, y])
  · exact h P Q x
theorem IsMatrixOfDegree.smul {c : ℤ} {a : RealExteriorMatrix ι} (h : IsMatrixOfDegree dc dc c a) (s : ℝ) : IsMatrixOfDegree dc dc c (s • a) := fun P Q e =>
  h P Q fun y => e (by simp [y])
theorem IsMatrixOfDegree.sum {c : ℤ} {T : Type} (s : Finset T) {f : T → RealExteriorMatrix ι} (h : ∀ t ∈ s, IsMatrixOfDegree dc dc c (f t)) : IsMatrixOfDegree dc dc c (∑ t ∈ s, f t) := fun P Q e => by
  rw [Matrix.sum_apply] at e
  obtain ⟨t, ht, r⟩ := Finset.exists_ne_zero_of_sum_ne_zero e
  exact h t ht P Q r
theorem IsMatrixOfDegree.par {c : ℤ} {a : RealExteriorMatrix ι} (h : IsMatrixOfDegree dc dc c a) : IsMatrixOfDegree dc dc c (par a) := by
  have s : IsMatrixOfDegree dc dc 0 (sg : RealExteriorMatrix ι) := Dz_zero_of_card_ne fun P Q e => diagonal_apply_ne _ fun d => e (d ▸ rfl)
  have t := (s.mul h).mul s
  rw [zero_add, add_zero] at t
  exact t
theorem IsMatrixOfDegree.degree_preserved {c : ℤ} {a : RealExteriorMatrix ι} (h : IsMatrixOfDegree dc dc c a) : IsMatrixOfDegree dc dc c (FockContractionOperator a) := by
  rw [fockContractionOperator_apply]
  refine IsMatrixOfDegree.sum _ fun j _ => ?_
  have t := ((Dz_neg_one_ep j).mul h.par).mul (Dz_one_io j)
  rw [show -1 + c + 1 = c by ring] at t
  exact t
theorem IsMatrixOfDegree.eS {c : ℤ} {a : RealExteriorMatrix ι} (h : IsMatrixOfDegree dc dc c a) (s : ℝ) : IsMatrixOfDegree dc dc c (eS s a) := by
  have t : ∀ k : ℕ, IsMatrixOfDegree dc dc c ((TwistedTraceFormula.FockAlgebraHomotopy.FockContractionOperator ^ k) a) := fun k => by
    induction k with
    | zero => simpa using h
    | succ k ih => rw [pow_succ', Module.End.mul_apply]; exact IsMatrixOfDegree.degree_preserved ih
  rw [eS_apply_eq_sum]
  exact IsMatrixOfDegree.sum _ fun k _ => IsMatrixOfDegree.smul (t k) _
theorem Dz_one_ioL (w : ι → ℝ) : IsMatrixOfDegree dc dc 1 (ioL w : RealExteriorMatrix ι) := IsMatrixOfDegree.sum _ fun i _ => (Dz_one_io i).smul _
theorem IsMatrixOfDegree.rev {c : ℤ} {a : RealExteriorMatrix ι} (h : IsMatrixOfDegree dc dc c a) : IsMatrixOfDegree dc dc c (rev a) := fun P Q e => by
  rw [rev_ap] at e
  have := h Qᶜ Pᶜ fun y => e (by simp [y])
  simp only [dc, Finset.card_compl] at this ⊢
  have := Finset.card_le_univ P; have := Finset.card_le_univ Q
  omega
end deg
variable {G A ι κ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] {S : Sym G A ι κ} {Ψ : G → RealExteriorMatrix ι}
  {se : (ι → ℝ) → G}
theorem Dz_one_Bm (e : HomotopyKernelHypotheses S Ψ) (z) : IsMatrixOfDegree dc dc 1 (HomotopyMatrixDensity S Ψ se z) := by
  have a : IsMatrixOfDegree dc dc 0 (XX S Ψ z.2 * τ (z.1 : ℝ)) := by
    have t := ((Dz_zero_of_card_ne (e.dg z.2)).mul (Dz_zero_of_card_ne (Lam_deg (S.D z.2)ᵀ))).mul (Dz_zero_of_card_ne (τ_deg (z.1 : ℝ)))
    rw [add_zero, add_zero] at t
    exact t
  have t := ((a.eS (1 - (z.1 : ℝ))).mul (Dz_one_ioL (S.pt z.2))).mul (Dz_zero_of_card_ne (Lam_deg (S.D (se (wz S z)))ᵀ⁻¹))
  rw [zero_add, add_zero] at t
  exact t
section lin
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
  (l : RealExteriorMatrix ι →ₐ[ℝ] (V →L[ℝ] V))
theorem i_ap {F : G → RealExteriorMatrix ι} {ψ : G → V} (hF : Continuous F) (c : HasCompactSupport F) (hψ : Continuous ψ) :
    Integrable (fun y => l (F y) (ψ y)) μ :=
  Continuous.integrable_of_hasCompactSupport (cz l hF hψ) (HasCompactSupport.intro c.isCompact fun x hx => by
    simp [image_eq_zero_of_notMem_tsupport hx])
variable (h : Aff S) (e : HomotopyKernelHypotheses S Ψ) (cs : HasCompactSupport Ψ) (hc : ContinuousOn se S.U)
include h e cs hc
theorem i_T {g : G → V} (cg : Continuous g) : Integrable (fun z : I × G => l (HomotopyMatrixDensity S Ψ se z) (g (se (wz S z)))) (volume.prod μ) :=
  Continuous.integrable_of_hasCompactSupport (cz l (continuous_homotopyMatrixDensity h e hc) (cg.comp (c_s h e hc)))
    (cs_Z cs fun z c => by simp [HomotopyMatrixDensity, PP_eq_zero_of_eq_zero c])
theorem Tf_comp_continuousLinearMap {g : G → V} (cg : Continuous g) (C : V →L[ℝ] V) (cm : ∀ m v, C (l m v) = l m (C v)) :
    FormHomotopyOperator S Ψ μ l se (fun x => C (g x)) = C (FormHomotopyOperator S Ψ μ l se g) := by
  rw [FormHomotopyOperator, FormHomotopyOperator, ← C.integral_comp_comm (i_T μ l h e cs hc cg)]
  simp only [cm]
theorem Tf_add_of_continuous {g g' : G → V} (cg : Continuous g) (cg' : Continuous g') :
    FormHomotopyOperator S Ψ μ l se (fun x => g x + g' x) = FormHomotopyOperator S Ψ μ l se g + FormHomotopyOperator S Ψ μ l se g' := by
  rw [FormHomotopyOperator, FormHomotopyOperator, FormHomotopyOperator, ← integral_add (i_T μ l h e cs hc cg) (i_T μ l h e cs hc cg')]
  simp only [map_add]
theorem Tf_sub_of_continuous {g g' : G → V} (cg : Continuous g) (cg' : Continuous g') :
    FormHomotopyOperator S Ψ μ l se (fun x => g x - g' x) = FormHomotopyOperator S Ψ μ l se g - FormHomotopyOperator S Ψ μ l se g' := by
  rw [FormHomotopyOperator, FormHomotopyOperator, FormHomotopyOperator, ← integral_sub (i_T μ l h e cs hc cg) (i_T μ l h e cs hc cg')]
  simp only [map_sub]
theorem Tf_finset_sum {T : Type} (s : Finset T) {g : T → G → V} (cg : ∀ t, Continuous (g t)) :
    FormHomotopyOperator S Ψ μ l se (fun x => ∑ t ∈ s, g t x) = ∑ t ∈ s, FormHomotopyOperator S Ψ μ l se (g t) := by
  simp only [FormHomotopyOperator, map_sum]
  exact integral_finset_sum _ fun t _ => i_T μ l h e cs hc (cg t)
end lin
end TwistedTraceFormula.FockAlgebraHomotopy
end
end
section
open Matrix Filter Topology MeasureTheory Set
open scoped ContDiff Kronecker Matrix.Norms.Operator Pointwise unitInterval Nat
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.FockAlgebraHomotopy
open UnitaryBaseChange LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas TwistedTraceFormula.RingValuedConvolution
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ]
section gen
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
abbrev EndV (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] := V →L[ℝ] V
def toE (f : V →ₗ[ℝ] V) : EndV V := LinearMap.toContinuousLinearMap f
theorem toE_apply₂ (f : V →ₗ[ℝ] V) (v : V) : toE f v = f v := rfl
end gen
def lM (c : CochainMatrix N δ) : EndV (CochainMatrix N δ) := toE (LinearMap.mulLeft ℝ c)
def rM (c : CochainMatrix N δ) : EndV (CochainMatrix N δ) := toE (LinearMap.mulRight ℝ c)
theorem leftMul_cochainMatrix_apply (c v : CochainMatrix N δ) : lM c v = c * v := rfl
theorem rM_apply₂ (c v : CochainMatrix N δ) : rM c v = v * c := rfl
theorem continuous_leftMul_cochainMatrix {Z : Type} [TopologicalSpace Z] {c : Z → CochainMatrix N δ} (h : Continuous c) : Continuous fun z => lM (c z) :=
  continuous_clm_apply.2 fun v => h.mul continuous_const
theorem continuous_rightMul_cochainMatrix {Z : Type} [TopologicalSpace Z] {c : Z → CochainMatrix N δ} (h : Continuous c) : Continuous fun z => rM (c z) :=
  continuous_clm_apply.2 fun v => continuous_const.mul h
def lL : RealExteriorMatrix (Sy.ιP N) →ₐ[ℝ] EndV (CochainMatrix N δ) := AlgHom.ofLinearMap
  { toFun := fun m => lM (rho m)
    map_add' := fun a b => by ext1 v; change rho (a + b) * v = rho a * v + rho b * v; rw [map_add, add_mul]
    map_smul' := fun c a => by ext1 v; change rho (c • a) * v = c • (rho a * v); rw [map_smul, smul_mul_assoc] }
  (by ext1 v; change rho 1 * v = v; rw [map_one, one_mul])
  (fun a b => by ext1 v; change rho (a * b) * v = rho a * (rho b * v); rw [map_mul, mul_assoc])
theorem lL_apply₂ (m : RealExteriorMatrix (Sy.ιP N)) (v : CochainMatrix N δ) : lL m v = rho m * v := rfl
variable (w : (SymmetricComplexGL N).CoefficientSystem δ) (μ : Measure (GC N)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
def pL (g : GC N) : EndV (CochainMatrix N δ) := lM (wW w g)
theorem pL_apply₂ (g : GC N) (v : CochainMatrix N δ) : pL w g v = wW w g * v := rfl
theorem continuous_pL : Continuous (pL w) := continuous_leftMul_cochainMatrix (sm_LL_wW w).cont
variable {Φ : GC N → RealExteriorMatrix (Sy.ιP N)} (hΦ : EulerPoincareKernel (SymmetricComplexGL N) μ Φ) {se : (Sy.ιP N → ℝ) → GC N}
  (hc : ContinuousOn se (SymmetricComplexGL N).U) (hs : ∀ w ∈ (SymmetricComplexGL N).U, (SymmetricComplexGL N).pt (se w) = w)
include hΦ in
theorem ev : HomotopyKernelHypotheses (SymmetricComplexGL N) Φ := ⟨hΦ.eulerPoincareKernel_smooth, hΦ.ch, hΦ.deg⟩
def fl (A : GC N → CochainMatrix N δ) (x g : GC N) : CochainMatrix N δ := pL w g (A (g⁻¹ * x * 1))
variable (Φ) (se) in
def hl (A : GC N → CochainMatrix N δ) : GC N → CochainMatrix N δ := hk (SymmetricComplexGL N) Φ μ lL (pL w) (fun g => g⁻¹) (fun _ => 1) se A
theorem leftHomotopy_apply (A : GC N → CochainMatrix N δ) (x) : hl w μ Φ se A x = FormHomotopyOperator (SymmetricComplexGL N) Φ μ lL se (fl w A x) := rfl
variable {A : GC N → CochainMatrix N δ}
theorem sm_LL_fl (a : IsLocallySmoothRestriction (LL N) A) (x) : IsLocallySmoothRestriction (LL N) (fl w A x) := by
  have : IsLocallySmoothRestriction (LL N) fun g : GC N => A (g⁻¹ * x * 1) := by
    have := (a.shR (x * 1)).inv
    simpa only [mul_assoc] using this
  exact (sm_LL_wW w).mul this
theorem isEquivariantForm_leftForm (a : Ker w A) (x) : IsEquivariantForm₂ (SymmetricComplexGL N) lL (fl w A x) := fun k hk g => by
  have o := (SymmetricComplexGL N).adjointP_orthogonal k hk
  have e1 : kA w k⁻¹ = rho (Lam ((SymmetricComplexGL N).adp k))ᵀ * wW w k⁻¹ := by
    rw [kA_eq_rho_exteriorAdjoint_mul, (SymmetricComplexGL N).adp_inv_eq_transpose hk, Lam_transpose]
  have e2 : (g * k)⁻¹ * x * 1 = k⁻¹ * (g⁻¹ * x * 1) := by group
  show wW w (g * k) * A ((g * k)⁻¹ * x * 1) = rho (Lam ((SymmetricComplexGL N).adp k))ᵀ * (wW w g * A (g⁻¹ * x * 1))
  rw [e2, a.eqL _ ((SymmetricComplexGL N).K.inv_mem hk), e1, wW_map_mul]
  have c : wW w k * rho (Lam ((SymmetricComplexGL N).adp k))ᵀ = rho (Lam ((SymmetricComplexGL N).adp k))ᵀ * wW w k := (rho_mul_oD_comm _ _).symm
  have c' : wW w g * rho (Lam ((SymmetricComplexGL N).adp k))ᵀ = rho (Lam ((SymmetricComplexGL N).adp k))ᵀ * wW w g := (rho_mul_oD_comm _ _).symm
  calc _ = wW w g * (wW w k * rho (Lam ((SymmetricComplexGL N).adp k))ᵀ) * wW w k⁻¹ * A (g⁻¹ * x * 1) := by simp only [mul_assoc]
    _ = wW w g * rho (Lam ((SymmetricComplexGL N).adp k))ᵀ * (wW w k * wW w k⁻¹) * A (g⁻¹ * x * 1) := by rw [c]; simp only [mul_assoc]
    _ = _ := by rw [wW_mul_wW_inv, mul_one, c', mul_assoc]
include hΦ hc
theorem sm_LL_hl (a : IsLocallySmoothRestriction (LL N) A) : IsLocallySmoothRestriction (LL N) (hl w μ Φ se A) :=
  smooth_hk_of_smooth μ lL (pL w) _ _ (aff N) (ev μ hΦ) hΦ.cs' hc (continuous_pL w) continuous_inv continuous_const a
theorem hasCompactSupport_leftHomotopy (c : HasCompactSupport A) : HasCompactSupport (hl w μ Φ se A) :=
  hasCompactSupport_hk μ lL (pL w) _ _ (aff N) (ev μ hΦ) hΦ.cs' hc (continuous_pL w) continuous_inv continuous_const c
theorem hl_mul_right_equivariant (a : Ker w A) (k) (hk' : k ∈ (SymmetricComplexGL N).K) (x) : hl w μ Φ se A (x * k) = hl w μ Φ se A x * kA w k := by
  have e : fl w A (x * k) = fun g => rM (kA w k) (fl w A x g) := funext fun g => by
    simp only [fl, rM_apply₂, pL_apply₂, mul_one, ← mul_assoc, a.eqR k hk']
  rw [leftHomotopy_apply, leftHomotopy_apply, e, Tf_comp_continuousLinearMap μ lL (aff N) (ev μ hΦ) hΦ.cs' hc (sm_LL_fl w a.s x).cont _ fun m v => by
    simp only [rM_apply₂, lL_apply₂, mul_assoc]]
  rfl
include hs in
theorem hl_mul_left_equivariant (a : Ker w A) (k) (hk' : k ∈ (SymmetricComplexGL N).K) (x) : hl w μ Φ se A (k * x) = kA w k * hl w μ Φ se A x := by
  have e : fl w A (k * x) = fun g => lM (wW w k) (fl w A x (k⁻¹ * g)) := funext fun g => by
    simp only [fl, leftMul_cochainMatrix_apply, pL_apply₂, mul_one, _root_.mul_inv_rev, inv_inv, wW_map_mul, ← mul_assoc]
    rw [wW_mul_wW_inv, one_mul]
  have f := isEquivariantForm_leftForm w a x
  rw [leftHomotopy_apply, leftHomotopy_apply, e, Tf_translate_K μ lL (aff N) (ev μ hΦ) hΦ.cs' hc hs hk' (hΦ.eqL k hk') f (sm_LL_fl w a.s x).cont (lM (wW w k))
    fun m v => by
      show wW w k * (rho m * v) = rho m * (wW w k * v)
      rw [← mul_assoc, ← mul_assoc, show wW w k * rho m = rho m * wW w k from (rho_mul_oD_comm m _).symm]]
  simp only [leftMul_cochainMatrix_apply, lL_apply₂, kA_eq_rho_exteriorAdjoint_mul, ← mul_assoc]
  congr 1
  exact (rho_mul_oD_comm _ _).symm
theorem exists_entry_ne_zero_of_Tf_entry_ne_zero {g : GC N → CochainMatrix N δ} (cg : Continuous g) (P Q) (h0 : FormHomotopyOperator (SymmetricComplexGL N) Φ μ lL se g P Q ≠ 0) :
    ∃ z : I × GC N, (lL (HomotopyMatrixDensity (SymmetricComplexGL N) Φ se z) (g (se (wz (SymmetricComplexGL N) z)))) P Q ≠ 0 := by
  by_contra c
  push Not at c
  refine h0 ?_
  exact ((enC P Q).integral_comp_comm (i_T μ lL (aff N) (ev μ hΦ) hΦ.cs' hc cg)).symm.trans
    (integral_eq_zero_of_ae (.of_forall c))
end TwistedTraceFormula.FockAlgebraHomotopy
end
end
section
open Matrix Filter Topology MeasureTheory Set
open scoped ContDiff Kronecker Matrix.Norms.Operator Pointwise unitInterval
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.FockAlgebraHomotopy
open UnitaryBaseChange LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas TwistedTraceFormula.RingValuedConvolution
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ]
abbrev dI (p : CochainIndex N δ) : ℤ := p.1.card
theorem Dz_rho_of_Dz {c : ℤ} {m : RealExteriorMatrix (Sy.ιP N)} (h : IsMatrixOfDegree dc dc c m) : IsMatrixOfDegree dI dI c (rho m : CochainMatrix N δ) := fun P Q e => by
  apply h P.1 Q.1
  intro c0
  apply e
  show ((m P.1 Q.1 : ℝ) : ℂ) * _ = 0
  simp [c0]
theorem Dz_zero_oD (D : Matrix δ δ ℂ) : IsMatrixOfDegree dI dI 0 (oneTensorMatrix D : CochainMatrix N δ) := fun P Q e => by
  have : P.1 = Q.1 := by
    by_contra c0
    apply e
    show (1 : Matrix (Finset (Sy.ιP N)) (Finset (Sy.ιP N)) ℂ) P.1 Q.1 * _ = 0
    simp [one_apply_ne c0]
  simp [dI, this]
variable (w : (SymmetricComplexGL N).CoefficientSystem δ) (μ : Measure (GC N)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
  {Φ : GC N → RealExteriorMatrix (Sy.ιP N)} (hΦ : EulerPoincareKernel (SymmetricComplexGL N) μ Φ) {se : (Sy.ιP N → ℝ) → GC N}
  (hc : ContinuousOn se (SymmetricComplexGL N).U) (hs : ∀ w ∈ (SymmetricComplexGL N).U, (SymmetricComplexGL N).pt (se w) = w) {A : GC N → CochainMatrix N δ}
theorem Dz_zero_of_deg0 (a : Deg0 A) (x) : IsMatrixOfDegree dI dI 0 (A x) := fun P Q e => by simp [dI, a x P Q e]
theorem sm_comp_inv_mul (sa : IsLocallySmoothRestriction (LL N) A) (x) : IsLocallySmoothRestriction (LL N) fun g : GC N => A (g⁻¹ * x * 1) := by
  have := (sa.shR (x * 1)).inv
  simpa only [mul_assoc] using this
theorem dL_fl_eq_sub (sa : IsLocallySmoothRestriction (LL N) A) (Z x g) : dL (LL N) Z (fl w A x) g =
    dWm w Z * fl w A x g - pL w g (dL (LL N) Z (fun x => A (g⁻¹ * x * 1)) x) := by
  have a := leftDeriv_fun_mul (sm_LL_wW w) (sm_comp_inv_mul sa x) Z g
  have b := dL_comp_inv (L := LL N) (φ := fun u => A (u * x * 1)) Z g
  have c : rightLieDerivative₂ (LL N) Z (fun u => A (u * x * 1)) g⁻¹ = dL (LL N) Z (fun x => A (g⁻¹ * x * 1)) x := by
    simp only [rightLieDerivative₂, dL, mul_assoc]
  rw [show fl w A x = fun g => wW w g * A (g⁻¹ * x * 1) from rfl, a, dL_wW_eq_dWm_mul, b, c, mul_neg, mul_assoc, sub_eq_add_neg]
  rfl
theorem dR_fl_eq_sub (sa : IsLocallySmoothRestriction (LL N) A) (Z x g) : rightLieDerivative₂ (LL N) Z (fl w A x) g =
    wW w g * (dWm w Z * A (g⁻¹ * x * 1)) - wW w g * dL (LL N) Z A (g⁻¹ * x * 1) := by
  have a := rightDeriv_fun_mul (sm_LL_wW w) (sm_comp_inv_mul sa x) Z g
  have b := dR_comp_inv (L := LL N) (φ := fun u => A (u * x * 1)) Z g
  have c : dL (LL N) Z (fun u => A (u * x * 1)) g⁻¹ = dL (LL N) Z A (g⁻¹ * x * 1) := by
    simp only [dL, mul_assoc]
  rw [show fl w A x = fun g => wW w g * A (g⁻¹ * x * 1) from rfl, a, dR_wW_eq_mul_dWm, b, c, mul_neg, mul_assoc, sub_eq_add_neg]
theorem e1_mul_wW_comm (i g) : (e1 i : CochainMatrix N δ) * wW w g = wW w g * e1 i := by rw [e1_eq]; exact rho_mul_oD_comm _ _
theorem sum_deriv_leftForm (sa : IsLocallySmoothRestriction (LL N) A) (x g) : ∑ a, lL (ep a) (rightLieDerivative₂ (LL N) ((SymmetricComplexGL N).Y a) (fl w A x) g) = fl w (DLk w A) x g := by
  rw [fl, pL_apply₂, DLk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [dR_fl_eq_sub w sa, lL_apply₂, ← e1_eq, mul_sub, ← mul_assoc (e1 a) (wW w g), ← mul_assoc (e1 a) (wW w g), e1_mul_wW_comm, eW_eq_e1_mul]
  simp only [mul_assoc, mul_add, neg_mul, mul_neg]
  abel
include hΦ hc
theorem hl_DRk_comm (sa : IsLocallySmoothRestriction (LL N) A) (x) : hl w μ Φ se (DRk w A) x = DRk w (hl w μ Φ se A) x := by
  have s1 : ∀ i, Continuous (fl w (rightLieDerivative₂ (LL N) ((SymmetricComplexGL N).Y i) A) x) := fun i => (sm_LL_fl w (sa.smooth_rightLieDerivative _) x).cont
  have s2 : Continuous (fl w A x) := (sm_LL_fl w sa x).cont
  have d : ∀ i, rightLieDerivative₂ (LL N) ((SymmetricComplexGL N).Y i) (hl w μ Φ se A) x = FormHomotopyOperator (SymmetricComplexGL N) Φ μ lL se (fl w (rightLieDerivative₂ (LL N) ((SymmetricComplexGL N).Y i) A) x) := fun i => by
    refine (dR_hk_eq_Tf μ lL (pL w) _ _ (aff N) (ev μ hΦ) hΦ.cs' hc (continuous_pL w) continuous_inv continuous_const sa _ x).trans ?_
    congr 1
    funext g
    simp only [fl, rightLieDerivative₂, mul_assoc, mul_one]
  have e : fl w (DRk w A) x = fun g => ∑ i, (rM (-e1 i) (fl w (rightLieDerivative₂ (LL N) ((SymmetricComplexGL N).Y i) A) x g) + rM (eW w i) (fl w A x g)) := funext fun g => by
    simp only [fl, pL_apply₂, DRk, rM_apply₂, Finset.mul_sum, mul_add, mul_assoc]
  have cm : ∀ c : CochainMatrix N δ, ∀ (m : RealExteriorMatrix (Sy.ιP N)) v, rM c (lL m v) = lL m (rM c v) := fun c m v => by
    simp only [rM_apply₂, lL_apply₂, mul_assoc]
  have R := fun (c : CochainMatrix N δ) {g : GC N → CochainMatrix N δ} (cg : Continuous g) => Tf_comp_continuousLinearMap μ lL (aff N) (ev μ hΦ) hΦ.cs' hc cg (rM c) (cm c)
  have r1 : ∀ c : CochainMatrix N δ, ∀ g : GC N → CochainMatrix N δ, Continuous g → Continuous fun y => rM c (g y) := fun c g cg => (rM c).continuous.comp cg
  rw [leftHomotopy_apply, e, Tf_finset_sum μ lL (aff N) (ev μ hΦ) hΦ.cs' hc (g := fun i y => rM (-e1 i) (fl w (rightLieDerivative₂ (LL N) ((SymmetricComplexGL N).Y i) A) x y) + rM (eW w i) (fl w A x y)) _
    fun i => (r1 _ _ (s1 i)).add (r1 _ _ s2), DRk]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Tf_add_of_continuous μ lL (aff N) (ev μ hΦ) hΦ.cs' hc (r1 _ _ (s1 i)) (r1 _ _ s2), R _ (s1 i), R _ s2, d i]
  rfl
theorem deg1_hl_of_deg0 (a : Ker w A) (d : Deg0 A) : LowersDegreeByOne (hl w μ Φ se A) := fun x P Q e => by
  obtain ⟨z, hz⟩ := exists_entry_ne_zero_of_Tf_entry_ne_zero μ hΦ hc (sm_LL_fl w a.s x).cont P Q e
  have t := (Dz_rho_of_Dz (δ := δ) (Dz_one_Bm (se := se) (ev μ hΦ) z)).mul ((Dz_zero_oD (w.W (se (wz (SymmetricComplexGL N) z)))).mul (Dz_zero_of_deg0 d (((se (wz (SymmetricComplexGL N) z))⁻¹ * x * 1))))
  have := t P Q hz
  simp only [dI] at this
  omega
include hs
theorem left_id (a : Chain w A) (x) : kernelConvolution₂ μ (tW w Φ) A x - A x = dK w 1 (hl w μ Φ se A) x := by
  have sa := a.1.s
  have sh := sm_LL_hl w μ hΦ hc sa
  have co := core μ lL (aff N) (ev μ hΦ) hΦ.cs' hΦ.one hs (isEquivariantForm_leftForm w a.1 x) (sm_LL_fl w sa x)
  have cf := (sm_LL_fl w sa x).cont
  have c1 : ∫ y, lL (Φ y) (fl w A x y) ∂μ = kernelConvolution₂ μ (tW w Φ) A x := by
    ext P Q
    have iF := i_ap μ lL hΦ.eulerPoincareKernel_smooth.cont hΦ.cs' cf
    refine ((enC P Q).integral_comp_comm iF).symm.trans ?_
    simp only [kernelConvolution₂, of_apply]
    refine integral_congr_ae (.of_forall fun y => ?_)
    show ((rho (Φ y) * (wW w y * A (y⁻¹ * x * 1)) : CochainMatrix N δ)) P Q = (tW w Φ y * A (y⁻¹ * x)) P Q
    rw [tW_eq_rho_mul, mul_one, mul_assoc]
  have c2 : fl w A x 1 = A x := by simp [fl, pL_apply₂, wW_map_one]
  have c3 : ∀ j, FormHomotopyOperator (SymmetricComplexGL N) Φ μ lL se (dL (LL N) ((SymmetricComplexGL N).Y j) (fl w A x)) =
      dWm w ((SymmetricComplexGL N).Y j) * hl w μ Φ se A x - dL (LL N) ((SymmetricComplexGL N).Y j) (hl w μ Φ se A) x := fun j => by
    have e := funext (dL_fl_eq_sub w sa ((SymmetricComplexGL N).Y j) x)
    have g1 : Continuous fun g => lM (dWm w ((SymmetricComplexGL N).Y j)) (fl w A x g) := (lM _).continuous.comp cf
    have g2 : Continuous fun g => pL w g (dL (LL N) ((SymmetricComplexGL N).Y j) (fun x => A (g⁻¹ * x * 1)) x) := by
      have : (fun g => pL w g (dL (LL N) ((SymmetricComplexGL N).Y j) (fun x => A (g⁻¹ * x * 1)) x)) =
          fun g => lM (dWm w ((SymmetricComplexGL N).Y j)) (fl w A x g) - dL (LL N) ((SymmetricComplexGL N).Y j) (fl w A x) g := funext fun g => by
        rw [dL_fl_eq_sub w sa]; simp only [leftMul_cochainMatrix_apply]; abel
      rw [this]; exact g1.sub ((sm_LL_fl w sa x).dL _).cont
    rw [e]
    refine (Tf_sub_of_continuous μ lL (aff N) (ev μ hΦ) hΦ.cs' hc g1 g2).trans ?_
    rw [Tf_comp_continuousLinearMap μ lL (aff N) (ev μ hΦ) hΦ.cs' hc cf _ fun m v => by
      show dWm w _ * (rho m * v) = rho m * (dWm w _ * v)
      rw [← mul_assoc, ← mul_assoc, show dWm w ((SymmetricComplexGL N).Y j) * rho m = rho m * dWm w ((SymmetricComplexGL N).Y j) from (rho_mul_oD_comm m _).symm]]
    have dh : dL (LL N) ((SymmetricComplexGL N).Y j) (hl w μ Φ se A) x =
        FormHomotopyOperator (SymmetricComplexGL N) Φ μ lL se (fun g => pL w g (dL (LL N) ((SymmetricComplexGL N).Y j) (fun x => A (g⁻¹ * x * 1)) x)) :=
      dL_hk_eq_Tf μ lL (pL w) _ _ (aff N) (ev μ hΦ) hΦ.cs' hc (continuous_pL w) continuous_inv continuous_const sa _ x
    rw [dh]; rfl
  have c4 : FormHomotopyOperator (SymmetricComplexGL N) Φ μ lL se (fun g => ∑ a, lL (ep a) (rightLieDerivative₂ (LL N) ((SymmetricComplexGL N).Y a) (fl w A x) g)) = DRk w (hl w μ Φ se A) x := by
    simp only [sum_deriv_leftForm w sa, chain_eq a]
    exact hl_DRk_comm w μ hΦ hc sa x
  rw [c1, c2] at co
  rw [co, dK1 sh, c4, DLk]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [c3, lL_apply₂, ← e1_eq, mul_sub, ← mul_assoc, ← eW_eq_e1_mul, neg_mul]
  abel
end TwistedTraceFormula.FockAlgebraHomotopy
end
end
section
open Matrix Filter Topology MeasureTheory Set
open scoped ContDiff Kronecker Matrix.Norms.Operator Pointwise unitInterval
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.FockAlgebraHomotopy
open UnitaryBaseChange LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas TwistedTraceFormula.RingValuedConvolution
section r
variable {ι : Type} [Fintype ι] [LinearOrder ι]
theorem Cm_sq : (SignedHodgeStar : RealExteriorMatrix ι) * SignedHodgeStar = cS (Finset.univ : Finset ι) • 1 := by
  ext P Q
  rw [Cm_mul, Matrix.smul_apply, one_apply]
  by_cases e : P = Q
  · subst e
    have := Finset.prod_mul_prod_compl P (fun j : ι => ((-1 : ℝ)) ^ rk j)
    simp only [SignedHodgeStar, of_apply, if_true, cS, if_true, smul_eq_mul, mul_one]
    rw [← this, mul_comm]
  · have : Pᶜ ≠ Qᶜ := fun c => e (compl_injective c)
    simp [SignedHodgeStar, e, this]
theorem rev_rev (m : RealExteriorMatrix ι) : rev (rev m) = m := by
  have t : (SignedHodgeStar : RealExteriorMatrix ι)ᵀ * SignedHodgeStarᵀ = cS (Finset.univ : Finset ι) • 1 := by rw [← transpose_mul, Cm_sq]; simp
  simp only [rev, transpose_mul, transpose_transpose]
  rw [show SignedHodgeStar * (SignedHodgeStar * (m * SignedHodgeStarᵀ)) * SignedHodgeStarᵀ = (SignedHodgeStar * SignedHodgeStar) * m * (SignedHodgeStarᵀ * SignedHodgeStarᵀ) by simp only [mul_assoc], Cm_sq, t]
  simp [smul_smul, cS_sq]
theorem rev_00 (m : RealExteriorMatrix ι) : rev m ∅ ∅ = m Finset.univ Finset.univ := by
  rw [rev_ap, show (∅ : Finset ι)ᶜ = Finset.univ from Finset.compl_empty, mul_comm, ← mul_assoc, cS_sq, one_mul]
theorem rev_sum {T : Type} (s : Finset T) (f : T → RealExteriorMatrix ι) : rev (∑ i ∈ s, f i) = ∑ i ∈ s, rev (f i) := by
  simp only [rev, transpose_sum, Finset.mul_sum, Finset.sum_mul]
def reversalLinearMap : RealExteriorMatrix ι →ₗ[ℝ] RealExteriorMatrix ι where
  toFun := rev
  map_add' := rev_add
  map_smul' := rev_smul
end r
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ]
def lR : RealExteriorMatrix (Sy.ιP N) →ₐ[ℝ] EndV (CochainMatrix N δ) := AlgHom.ofLinearMap
  { toFun := fun m => rM (rho (rev m))
    map_add' := fun a b => by ext1 v; change v * rho (rev (a + b)) = v * rho (rev a) + v * rho (rev b); rw [rev_add, map_add, mul_add]
    map_smul' := fun c a => by ext1 v; change v * rho (rev (c • a)) = c • (v * rho (rev a)); rw [rev_smul, map_smul, mul_smul_comm] }
  (by ext1 v; change v * rho (rev 1) = v; rw [rev_one, map_one, mul_one])
  (fun a b => by
    ext1 v; change v * rho (rev (a * b)) = v * rho (rev b) * rho (rev a); rw [rev_mul, map_mul, mul_assoc])
theorem lR_ap (m : RealExteriorMatrix (Sy.ιP N)) (v : CochainMatrix N δ) : lR m v = v * rho (rev m) := rfl
variable (w : (SymmetricComplexGL N).CoefficientSystem δ) (μ : Measure (GC N)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
def pR (g : GC N) : EndV (CochainMatrix N δ) := rM (wW w g⁻¹)
theorem pR_apply₂ (g : GC N) (v : CochainMatrix N δ) : pR w g v = v * wW w g⁻¹ := rfl
theorem continuous_pR₂ : Continuous (pR w) := continuous_rightMul_cochainMatrix ((sm_LL_wW w).inv.cont)
def Phm (Φ : GC N → RealExteriorMatrix (Sy.ιP N)) (y : GC N) : RealExteriorMatrix (Sy.ιP N) := rev (Φ y⁻¹)
variable {Φ : GC N → RealExteriorMatrix (Sy.ιP N)}
theorem transpose_Lam_adp_inv {k : GC N} (hk : k ∈ (SymmetricComplexGL N).K) : (Lam ((SymmetricComplexGL N).adp k⁻¹))ᵀ = Lam ((SymmetricComplexGL N).adp k) := by
  rw [(SymmetricComplexGL N).adp_inv_eq_transpose hk, Lam_transpose, transpose_transpose]
theorem rev_K {k : GC N} (hk : k ∈ (SymmetricComplexGL N).K) : rev (Lam ((SymmetricComplexGL N).adp k)) = Lam ((SymmetricComplexGL N).adp k⁻¹) := by
  rw [rev_lam ((SymmetricComplexGL N).adjointP_orthogonal k hk) ((SymmetricComplexGL N).det_adp_eq_one hk), (SymmetricComplexGL N).adp_inv_eq_transpose hk, Lam_transpose]
theorem reversal_transpose_exteriorAdjoint {k : GC N} (hk : k ∈ (SymmetricComplexGL N).K) : rev (Lam ((SymmetricComplexGL N).adp k))ᵀ = Lam ((SymmetricComplexGL N).adp k) := by
  rw [← rev_lam ((SymmetricComplexGL N).adjointP_orthogonal k hk) ((SymmetricComplexGL N).det_adp_eq_one hk), rev_rev]
theorem sm_Phm (h : IsLocallySmoothRestriction (LL N) Φ) : IsLocallySmoothRestriction (LL N) (Phm Φ) := smooth_linearMap_comp reversalLinearMap h.inv
theorem dL_Phm_eq_neg_rev_dR (h : IsLocallySmoothRestriction (LL N) Φ) (Z x) : dL (LL N) Z (Phm Φ) x = -rev (rightLieDerivative₂ (LL N) Z Φ x⁻¹) := by
  have := dL_linearMap_comp reversalLinearMap h.inv Z x
  rw [dL_comp_inv] at this
  rw [show Phm Φ = fun y => reversalLinearMap (Φ y⁻¹) from rfl, this, map_neg]; rfl
theorem dR_Phm_eq_neg_rev_dL (h : IsLocallySmoothRestriction (LL N) Φ) (Z x) : rightLieDerivative₂ (LL N) Z (Phm Φ) x = -rev (dL (LL N) Z Φ x⁻¹) := by
  have := dR_linearMap_comp reversalLinearMap h.inv Z x
  rw [dR_comp_inv] at this
  rw [show Phm Φ = fun y => reversalLinearMap (Φ y⁻¹) from rfl, this, map_neg]; rfl
theorem even_phm_of_eulerPoincareKernel (hΦ : EulerPoincareKernel (SymmetricComplexGL N) μ Φ) : HomotopyKernelHypotheses (SymmetricComplexGL N) (Phm Φ) := by
  have s : IsLocallySmoothRestriction (LL N) Φ := hΦ.eulerPoincareKernel_smooth
  refine ⟨sm_Phm s, fun x => ?_, fun y P Q e => rev_deg (hΦ.deg y⁻¹) P Q e⟩
  have c := hΦ.ch x⁻¹
  have e1 : (SymmetricComplexGL N).dl (Phm Φ) x = -rev ((SymmetricComplexGL N).dr Φ x⁻¹) := by
    simp only [Sym.dl, Sym.dr, show ∀ Z, dL (SymmetricComplexGL N).toLG Z (Phm Φ) x = _ from fun Z => dL_Phm_eq_neg_rev_dR s Z x, rev_sum, rev_mul]
    simp only [show ∀ i, rev (eps ℝ i) = eps ℝ i from rev_wedgeOperator, mul_neg, Finset.sum_neg_distrib]
  have e2 : (SymmetricComplexGL N).dr (Phm Φ) x = -rev ((SymmetricComplexGL N).dl Φ x⁻¹) := by
    simp only [Sym.dl, Sym.dr, show ∀ Z, rightLieDerivative₂ (SymmetricComplexGL N).toLG Z (Phm Φ) x = _ from fun Z => dR_Phm_eq_neg_rev_dL s Z x, rev_sum, rev_mul]
    simp only [show ∀ i, rev (eps ℝ i) = eps ℝ i from rev_wedgeOperator, neg_mul, Finset.sum_neg_distrib]
  rw [e1, e2, c]
theorem hasCompactSupport_phm (hΦ : EulerPoincareKernel (SymmetricComplexGL N) μ Φ) : HasCompactSupport (Phm Φ) :=
  (hΦ.cs'.comp_homeomorph (Homeomorph.inv (GC N))).comp_left (g := rev) (map_zero reversalLinearMap)
theorem phm_left_equivariant (hΦ : EulerPoincareKernel (SymmetricComplexGL N) μ Φ) {k : GC N} (hk : k ∈ (SymmetricComplexGL N).K) (y) : Phm Φ (k * y) = Lam ((SymmetricComplexGL N).adp k) * Phm Φ y := by
  rw [Phm, Phm, _root_.mul_inv_rev, hΦ.eqR _ ((SymmetricComplexGL N).K.inv_mem hk), rev_mul, rev_K ((SymmetricComplexGL N).K.inv_mem hk), inv_inv]
end TwistedTraceFormula.FockAlgebraHomotopy
end
end
section
open Matrix Filter Topology MeasureTheory Set
open scoped ContDiff Kronecker Matrix.Norms.Operator Pointwise unitInterval
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.FockAlgebraHomotopy
open UnitaryBaseChange LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas TwistedTraceFormula.RingValuedConvolution
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ]
  (w : (SymmetricComplexGL N).CoefficientSystem δ) (μ : Measure (GC N)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
  {Φ : GC N → RealExteriorMatrix (Sy.ιP N)} (hΦ : EulerPoincareKernel (SymmetricComplexGL N) μ Φ) {se : (Sy.ιP N → ℝ) → GC N}
  (hc : ContinuousOn se (SymmetricComplexGL N).U) (hs : ∀ w ∈ (SymmetricComplexGL N).U, (SymmetricComplexGL N).pt (se w) = w) {A : GC N → CochainMatrix N δ}
def Et (N : ℕ) : RealExteriorMatrix (Sy.ιP N) := diagonal fun P => if P = Finset.univ then 1 else 0
theorem Lam_Et (a : Matrix (Sy.ιP N) (Sy.ιP N) ℝ) (h : a.det = 1) : Lam a * Et N = Et N := by
  ext P Q
  simp only [Et, mul_diagonal, diagonal_apply]
  by_cases e : Q = Finset.univ
  · subst e
    by_cases d : P = Finset.univ
    · subst d; simp [Lam_univ, h]
    · have : P.card ≠ (Finset.univ : Finset (Sy.ιP N)).card := fun c => d (Finset.eq_univ_of_card _ (by simpa using c))
      simp [Lam_deg a P _ this, d]
  · simp only [if_neg e, mul_zero]
    split_ifs with c h <;> simp_all
include hs in
theorem univ_one (hΦ : EulerPoincareKernel (SymmetricComplexGL N) μ Φ) : ∫ y, Φ y Finset.univ Finset.univ ∂μ = 1 := by
  have ef : IsEquivariantForm₂ (SymmetricComplexGL N) (lL (N := N) (δ := Unit)) (fun _ => rho (Et N)) := fun k hk x => by
    have t : (Lam ((SymmetricComplexGL N).adp k))ᵀ * Et N = Et N := by
      rw [← Lam_transpose]; exact Lam_Et _ (by rw [det_transpose]; exact (SymmetricComplexGL N).det_adp_eq_one hk)
    show (rho (Et N) : CochainMatrix N Unit) = rho (Lam ((SymmetricComplexGL N).adp k))ᵀ * rho (Et N)
    rw [← map_mul, t]
  have co := core μ (lL (N := N) (δ := Unit)) (aff N) (ev μ hΦ) hΦ.cs' hΦ.one hs ef (smooth_const_lieGroup _)
  have z : ∀ Z x, dL (LL N) Z (fun _ : GC N => (rho (Et N) : CochainMatrix N Unit)) x = 0 := fun Z x => by simp [dL]
  have z' : ∀ Z x, rightLieDerivative₂ (LL N) Z (fun _ : GC N => (rho (Et N) : CochainMatrix N Unit)) x = 0 := fun Z x => by simp [rightLieDerivative₂]
  have e1 : ∀ j, FormHomotopyOperator (SymmetricComplexGL N) Φ μ (lL (N := N) (δ := Unit)) se (dL (LL N) ((SymmetricComplexGL N).Y j) fun _ => rho (Et N)) = 0 := fun j => by
    simp only [FormHomotopyOperator, z, map_zero, integral_zero]
  have e2 : FormHomotopyOperator (SymmetricComplexGL N) Φ μ (lL (N := N) (δ := Unit)) se (fun x => ∑ a, lL (ep a) (rightLieDerivative₂ (LL N) ((SymmetricComplexGL N).Y a) (fun _ => rho (Et N)) x)) = 0 := by
    simp only [FormHomotopyOperator, z', map_zero, Finset.sum_const_zero, integral_zero]
  simp only [e1, e2, map_zero, Finset.sum_const_zero, add_zero, sub_eq_zero] at co
  have iF := i_ap μ (lL (N := N) (δ := Unit)) hΦ.eulerPoincareKernel_smooth.cont hΦ.cs' (continuous_const (y := (rho (Et N) : CochainMatrix N Unit)))
  have := congrArg (fun m : CochainMatrix N Unit => m (Finset.univ, ()) (Finset.univ, ())) co
  have t := ((enC (Finset.univ, ()) (Finset.univ, ())).integral_comp_comm iF).trans this
  have v : ∀ y, enC (Finset.univ, ()) (Finset.univ, ()) (lL (Φ y) (rho (Et N) : CochainMatrix N Unit)) = ((Φ y Finset.univ Finset.univ : ℝ) : ℂ) := fun y => by
    show ((rho (Φ y) * rho (Et N) : CochainMatrix N Unit)) (Finset.univ, ()) (Finset.univ, ()) = _
    rw [← map_mul]
    show (((Φ y * Et N) Finset.univ Finset.univ : ℝ) : ℂ) * _ = _
    simp [Et, mul_diagonal]
  replace t := (integral_congr_ae (.of_forall fun y => (v y).symm)).trans t
  rw [integral_complex_ofReal] at t
  have u : (rho (Et N) : CochainMatrix N Unit) (Finset.univ, ()) (Finset.univ, ()) = 1 := by
    show ((Et N Finset.univ Finset.univ : ℝ) : ℂ) * _ = 1
    simp [Et]
  simp only [u] at t
  exact_mod_cast t
include hs hΦ
theorem integral_kernel_empty_entry_eq_one : ∫ y, Phm Φ y ∅ ∅ ∂μ = 1 := by
  have : μ.IsInvInvariant := SymplecticTransfer.haar_inv_of_right μ
  simp only [Phm, rev_00]
  rw [integral_inv_eq_self (fun y => Φ y Finset.univ Finset.univ) μ]
  exact univ_one μ hs hΦ
end TwistedTraceFormula.FockAlgebraHomotopy
end
end
section
open Matrix Filter Topology MeasureTheory Set
open scoped ContDiff Kronecker Matrix.Norms.Operator Pointwise unitInterval
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.FockAlgebraHomotopy
open UnitaryBaseChange LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas TwistedTraceFormula.RingValuedConvolution
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ]
  (w : (SymmetricComplexGL N).CoefficientSystem δ) (μ : Measure (GC N)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
  {Φ : GC N → RealExteriorMatrix (Sy.ιP N)} (hΦ : EulerPoincareKernel (SymmetricComplexGL N) μ Φ) {se : (Sy.ιP N → ℝ) → GC N}
  (hc : ContinuousOn se (SymmetricComplexGL N).U) (hs : ∀ w ∈ (SymmetricComplexGL N).U, (SymmetricComplexGL N).pt (se w) = w) {A : GC N → CochainMatrix N δ}
def fr (A : GC N → CochainMatrix N δ) (x g : GC N) : CochainMatrix N δ := pR w g (A (1 * x * g))
variable (Φ) (se) in
def hr (A : GC N → CochainMatrix N δ) : GC N → CochainMatrix N δ := hk (SymmetricComplexGL N) (Phm Φ) μ lR (pR w) (fun _ => 1) (fun g => g) se A
theorem hr_eq_Tf_Phm (A : GC N → CochainMatrix N δ) (x) : hr w μ Φ se A x = FormHomotopyOperator (SymmetricComplexGL N) (Phm Φ) μ lR se (fr w A x) := rfl
theorem smooth_comp_mul_left (sa : IsLocallySmoothRestriction (LL N) A) (x) : IsLocallySmoothRestriction (LL N) fun g : GC N => A (1 * x * g) := by
  have := sa.shL (1 * x)
  simpa only [mul_assoc] using this
theorem smooth_rightForm (a : IsLocallySmoothRestriction (LL N) A) (x) : IsLocallySmoothRestriction (LL N) (fr w A x) := (smooth_comp_mul_left a x).mul (sm_LL_wW w).inv
theorem wW_mul_rho_comm (g) (m : RealExteriorMatrix (Sy.ιP N)) : wW w g * rho m = rho m * wW w g := (rho_mul_oD_comm _ _).symm
theorem eq_fr (a : Ker w A) (x) : IsEquivariantForm₂ (SymmetricComplexGL N) lR (fr w A x) := fun k hk g => by
  show A (1 * x * (g * k)) * wW w (g * k)⁻¹ = A (1 * x * g) * wW w g⁻¹ * rho (rev (Lam ((SymmetricComplexGL N).adp k))ᵀ)
  have e2 : 1 * x * (g * k) = 1 * x * g * k := by group
  rw [e2, a.eqR k hk, reversal_transpose_exteriorAdjoint hk, kA_eq_rho_exteriorAdjoint_mul, _root_.mul_inv_rev, wW_map_mul]
  have c : wW w g⁻¹ * rho (Lam ((SymmetricComplexGL N).adp k)) = rho (Lam ((SymmetricComplexGL N).adp k)) * wW w g⁻¹ := wW_mul_rho_comm w _ _
  calc _ = A (1 * x * g) * rho (Lam ((SymmetricComplexGL N).adp k)) * (wW w k * wW w k⁻¹) * wW w g⁻¹ := by simp only [mul_assoc]
    _ = _ := by rw [wW_mul_wW_inv, mul_one, mul_assoc, ← c]; simp only [mul_assoc]
include hΦ hc
theorem smooth_hr (a : IsLocallySmoothRestriction (LL N) A) : IsLocallySmoothRestriction (LL N) (hr w μ Φ se A) :=
  smooth_hk_of_smooth μ lR (pR w) _ _ (aff N) (even_phm_of_eulerPoincareKernel μ hΦ) (hasCompactSupport_phm μ hΦ) hc (continuous_pR₂ w) continuous_const continuous_id a
theorem hasCompactSupport_rightHomotopy (c : HasCompactSupport A) : HasCompactSupport (hr w μ Φ se A) :=
  hasCompactSupport_hk μ lR (pR w) _ _ (aff N) (even_phm_of_eulerPoincareKernel μ hΦ) (hasCompactSupport_phm μ hΦ) hc (continuous_pR₂ w) continuous_const continuous_id c
theorem hr_mul_left_of_mem_K (a : Ker w A) (k) (hk' : k ∈ (SymmetricComplexGL N).K) (x) : hr w μ Φ se A (k * x) = kA w k * hr w μ Φ se A x := by
  have e : fr w A (k * x) = fun g => lM (kA w k) (fr w A x g) := funext fun g => by
    show A (1 * (k * x) * g) * wW w g⁻¹ = kA w k * (A (1 * x * g) * wW w g⁻¹)
    rw [show 1 * (k * x) * g = k * (1 * x * g) by group, a.eqL k hk', mul_assoc]
  rw [hr_eq_Tf_Phm, hr_eq_Tf_Phm, e, Tf_comp_continuousLinearMap μ lR (aff N) (even_phm_of_eulerPoincareKernel μ hΦ) (hasCompactSupport_phm μ hΦ) hc (smooth_rightForm w a.s x).cont _ fun m v => by
    simp only [leftMul_cochainMatrix_apply, lR_ap, mul_assoc]]
  rfl
include hs in
theorem hr_mul_right_of_mem_K (a : Ker w A) (k) (hk' : k ∈ (SymmetricComplexGL N).K) (x) : hr w μ Φ se A (x * k) = hr w μ Φ se A x * kA w k := by
  have hk2 := (SymmetricComplexGL N).K.inv_mem hk'
  have e : fr w A (x * k) = fun g => rM (wW w k) (fr w A x (k⁻¹⁻¹ * g)) := funext fun g => by
    show A (1 * (x * k) * g) * wW w g⁻¹ = A (1 * x * (k⁻¹⁻¹ * g)) * wW w (k⁻¹⁻¹ * g)⁻¹ * wW w k
    rw [inv_inv, show 1 * (x * k) * g = 1 * x * (k * g) by group, _root_.mul_inv_rev, wW_map_mul]
    simp only [mul_assoc, wW_inv_mul_wW, mul_one]
  rw [hr_eq_Tf_Phm, hr_eq_Tf_Phm, e, Tf_translate_K μ lR (aff N) (even_phm_of_eulerPoincareKernel μ hΦ) (hasCompactSupport_phm μ hΦ) hc hs hk2 (phm_left_equivariant μ hΦ hk2) (eq_fr w a x) (smooth_rightForm w a.s x).cont (rM (wW w k))
    fun m v => by
      show v * rho (rev m) * wW w k = v * wW w k * rho (rev m)
      rw [mul_assoc, mul_assoc, wW_mul_rho_comm]]
  show FormHomotopyOperator (SymmetricComplexGL N) (Phm Φ) μ lR se (fr w A x) * rho (rev (Lam ((SymmetricComplexGL N).adp k⁻¹))) * wW w k = _
  rw [rev_K hk2, inv_inv, mul_assoc, kA_eq_rho_exteriorAdjoint_mul]
theorem exists_lR_entry_ne_zero_of_Tf_ne_zero {g : GC N → CochainMatrix N δ} (cg : Continuous g) (P Q) (h0 : FormHomotopyOperator (SymmetricComplexGL N) (Phm Φ) μ lR se g P Q ≠ 0) :
    ∃ z : I × GC N, (lR (HomotopyMatrixDensity (SymmetricComplexGL N) (Phm Φ) se z) (g (se (wz (SymmetricComplexGL N) z)))) P Q ≠ 0 := by
  by_contra c
  push Not at c
  refine h0 ?_
  exact ((enC P Q).integral_comp_comm (i_T μ lR (aff N) (even_phm_of_eulerPoincareKernel μ hΦ) (hasCompactSupport_phm μ hΦ) hc cg)).symm.trans
    (integral_eq_zero_of_ae (.of_forall c))
theorem deg1_hr_of_deg0 (a : Ker w A) (d : Deg0 A) : LowersDegreeByOne (hr w μ Φ se A) := fun x P Q e => by
  obtain ⟨z, hz⟩ := exists_lR_entry_ne_zero_of_Tf_ne_zero μ hΦ hc (smooth_rightForm w a.s x).cont P Q e
  have t := ((Dz_zero_of_deg0 d (1 * x * se (wz (SymmetricComplexGL N) z))).mul (Dz_zero_oD (w.W (se (wz (SymmetricComplexGL N) z))⁻¹))).mul
    (Dz_rho_of_Dz (δ := δ) (Dz_one_Bm (se := se) (even_phm_of_eulerPoincareKernel μ hΦ) z).rev)
  have := t P Q hz
  simp only [dI] at this
  omega
end TwistedTraceFormula.FockAlgebraHomotopy
end
end
section
open Matrix Filter Topology MeasureTheory Set
open scoped ContDiff Kronecker Matrix.Norms.Operator Pointwise unitInterval
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.FockAlgebraHomotopy
open UnitaryBaseChange LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas TwistedTraceFormula.RingValuedConvolution
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ]
  (w : (SymmetricComplexGL N).CoefficientSystem δ) (μ : Measure (GC N)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
  {Φ : GC N → RealExteriorMatrix (Sy.ιP N)} (hΦ : EulerPoincareKernel (SymmetricComplexGL N) μ Φ) {se : (Sy.ιP N → ℝ) → GC N}
  (hc : ContinuousOn se (SymmetricComplexGL N).U) (hs : ∀ w ∈ (SymmetricComplexGL N).U, (SymmetricComplexGL N).pt (se w) = w) {A : GC N → CochainMatrix N δ}
theorem dL_fr_eq_pR_sub (sa : IsLocallySmoothRestriction (LL N) A) (Z x g) : dL (LL N) Z (fr w A x) g =
    pR w g (rightLieDerivative₂ (LL N) Z (fun x => A (1 * x * g)) x) - fr w A x g * dWm w Z := by
  have a := leftDeriv_fun_mul (smooth_comp_mul_left sa x) (sm_LL_wW w).inv Z g
  have b := dL_comp_inv (L := LL N) (φ := wW w) Z g
  have c : dL (LL N) Z (fun g => A (1 * x * g)) g = rightLieDerivative₂ (LL N) Z (fun x => A (1 * x * g)) x := by
    simp only [rightLieDerivative₂, dL, mul_assoc]
  rw [show fr w A x = fun g => A (1 * x * g) * wW w g⁻¹ from rfl, a, b, c, dR_wW_eq_mul_dWm, mul_neg, ← mul_assoc, sub_eq_add_neg]
  rfl
theorem dR_fr_eq_sub (sa : IsLocallySmoothRestriction (LL N) A) (Z x g) : rightLieDerivative₂ (LL N) Z (fr w A x) g =
    rightLieDerivative₂ (LL N) Z A (1 * x * g) * wW w g⁻¹ - A (1 * x * g) * (dWm w Z * wW w g⁻¹) := by
  have a := rightDeriv_fun_mul (smooth_comp_mul_left sa x) (sm_LL_wW w).inv Z g
  have b := dR_comp_inv (L := LL N) (φ := wW w) Z g
  have c : rightLieDerivative₂ (LL N) Z (fun g => A (1 * x * g)) g = rightLieDerivative₂ (LL N) Z A (1 * x * g) := by
    simp only [rightLieDerivative₂, mul_assoc]
  rw [show fr w A x = fun g => A (1 * x * g) * wW w g⁻¹ from rfl, a, b, c, dL_wW_eq_dWm_mul, mul_neg, sub_eq_add_neg]
theorem dWm_mul_e1_comm (Z i) : dWm w Z * (e1 i : CochainMatrix N δ) = e1 i * dWm w Z := by rw [e1_eq]; exact (rho_mul_oD_comm _ _).symm
theorem sum_deriv_rightForm (sa : IsLocallySmoothRestriction (LL N) A) (x g) : ∑ a, lR (ep a) (rightLieDerivative₂ (LL N) ((SymmetricComplexGL N).Y a) (fr w A x) g) = -fr w (DRk w A) x g := by
  rw [fr, pR_apply₂, DRk, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have c : wW w g⁻¹ * (e1 a : CochainMatrix N δ) = e1 a * wW w g⁻¹ := (e1_mul_wW_comm w a _).symm
  rw [dR_fr_eq_sub w sa, lR_ap, rev_wedgeOperator, ← e1_eq, sub_mul, eW_eq_e1_mul]
  simp only [mul_assoc, c, add_mul, mul_neg, neg_mul]
  rw [← mul_assoc (dWm w _), dWm_mul_e1_comm]
  simp only [mul_assoc]
  abel
include hΦ hc
theorem hr_DLk_comm (sa : IsLocallySmoothRestriction (LL N) A) (x) : hr w μ Φ se (DLk w A) x = DLk w (hr w μ Φ se A) x := by
  have s1 : ∀ i, Continuous (fr w (dL (LL N) ((SymmetricComplexGL N).Y i) A) x) := fun i => (smooth_rightForm w (sa.dL _) x).cont
  have s2 : Continuous (fr w A x) := (smooth_rightForm w sa x).cont
  have d : ∀ i, dL (LL N) ((SymmetricComplexGL N).Y i) (hr w μ Φ se A) x = FormHomotopyOperator (SymmetricComplexGL N) (Phm Φ) μ lR se (fr w (dL (LL N) ((SymmetricComplexGL N).Y i) A) x) := fun i => by
    refine (dL_hk_eq_Tf μ lR (pR w) _ _ (aff N) (even_phm_of_eulerPoincareKernel μ hΦ) (hasCompactSupport_phm μ hΦ) hc (continuous_pR₂ w) continuous_const continuous_id sa _ x).trans ?_
    congr 1
    funext g
    show pR w g (dL (LL N) ((SymmetricComplexGL N).Y i) (fun x => A (1 * x * g)) x) = pR w g (dL (LL N) ((SymmetricComplexGL N).Y i) A (1 * x * g))
    congr 1
    simp only [dL, mul_assoc, one_mul]
  have e : fr w (DLk w A) x = fun g => ∑ i, (lM (-e1 i) (fr w (dL (LL N) ((SymmetricComplexGL N).Y i) A) x g) + lM (eW w i) (fr w A x g)) := funext fun g => by
    simp only [fr, pR_apply₂, DLk, leftMul_cochainMatrix_apply, Finset.sum_mul, add_mul, mul_assoc]
  have cm : ∀ c : CochainMatrix N δ, ∀ (m : RealExteriorMatrix (Sy.ιP N)) v, lM c (lR m v) = lR m (lM c v) := fun c m v => by
    simp only [leftMul_cochainMatrix_apply, lR_ap, mul_assoc]
  have R := fun (c : CochainMatrix N δ) {g : GC N → CochainMatrix N δ} (cg : Continuous g) => Tf_comp_continuousLinearMap μ lR (aff N) (even_phm_of_eulerPoincareKernel μ hΦ) (hasCompactSupport_phm μ hΦ) hc cg (lM c) (cm c)
  have r1 : ∀ c : CochainMatrix N δ, ∀ g : GC N → CochainMatrix N δ, Continuous g → Continuous fun y => lM c (g y) := fun c g cg => (lM c).continuous.comp cg
  rw [hr_eq_Tf_Phm, e, Tf_finset_sum μ lR (aff N) (even_phm_of_eulerPoincareKernel μ hΦ) (hasCompactSupport_phm μ hΦ) hc (g := fun i y => lM (-e1 i) (fr w (dL (LL N) ((SymmetricComplexGL N).Y i) A) x y) + lM (eW w i) (fr w A x y)) _
    fun i => (r1 _ _ (s1 i)).add (r1 _ _ s2), DLk]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Tf_add_of_continuous μ lR (aff N) (even_phm_of_eulerPoincareKernel μ hΦ) (hasCompactSupport_phm μ hΦ) hc (r1 _ _ (s1 i)) (r1 _ _ s2), R _ (s1 i), R _ s2, d i]
  rfl
include hs
theorem right_id (a : Chain w A) (x) : kernelConvolution₂ μ A (tW w Φ) x - A x = -dK w 1 (hr w μ Φ se A) x := by
  have sa := a.1.s
  have sh := smooth_hr w μ hΦ hc sa
  have co := core μ lR (aff N) (even_phm_of_eulerPoincareKernel μ hΦ) (hasCompactSupport_phm μ hΦ) (integral_kernel_empty_entry_eq_one μ hΦ hs) hs (eq_fr w a.1 x) (smooth_rightForm w sa x)
  have cf := (smooth_rightForm w sa x).cont
  have c1 : ∫ y, lR (Phm Φ y) (fr w A x y) ∂μ = kernelConvolution₂ μ A (tW w Φ) x := by
    rw [convK_apply_eq_cw μ sa (ker_tW (w := w) hΦ).s a.1.cs x]
    refine integral_congr_ae (.of_forall fun y => ?_)
    show (A (1 * x * y) * wW w y⁻¹) * rho (rev (rev (Φ y⁻¹))) = A (x * y) * tW w Φ y⁻¹
    rw [rev_rev, tW_eq_rho_mul, one_mul, mul_assoc, wW_mul_rho_comm]
  have c2 : fr w A x 1 = A x := by simp [fr, pR_apply₂, wW_map_one]
  have c3 : ∀ j, FormHomotopyOperator (SymmetricComplexGL N) (Phm Φ) μ lR se (dL (LL N) ((SymmetricComplexGL N).Y j) (fr w A x)) =
      rightLieDerivative₂ (LL N) ((SymmetricComplexGL N).Y j) (hr w μ Φ se A) x - hr w μ Φ se A x * dWm w ((SymmetricComplexGL N).Y j) := fun j => by
    have e := funext (dL_fr_eq_pR_sub w sa ((SymmetricComplexGL N).Y j) x)
    have g1 : Continuous fun g => rM (dWm w ((SymmetricComplexGL N).Y j)) (fr w A x g) := (rM _).continuous.comp cf
    have g2 : Continuous fun g => pR w g (rightLieDerivative₂ (LL N) ((SymmetricComplexGL N).Y j) (fun x => A (1 * x * g)) x) := by
      have : (fun g => pR w g (rightLieDerivative₂ (LL N) ((SymmetricComplexGL N).Y j) (fun x => A (1 * x * g)) x)) =
          fun g => dL (LL N) ((SymmetricComplexGL N).Y j) (fr w A x) g + rM (dWm w ((SymmetricComplexGL N).Y j)) (fr w A x g) := funext fun g => by
        rw [dL_fr_eq_pR_sub w sa]; simp only [rM_apply₂]; abel
      rw [this]; exact ((smooth_rightForm w sa x).dL _).cont.add g1
    have dh : rightLieDerivative₂ (LL N) ((SymmetricComplexGL N).Y j) (hr w μ Φ se A) x =
        FormHomotopyOperator (SymmetricComplexGL N) (Phm Φ) μ lR se (fun g => pR w g (rightLieDerivative₂ (LL N) ((SymmetricComplexGL N).Y j) (fun x => A (1 * x * g)) x)) :=
      dR_hk_eq_Tf μ lR (pR w) _ _ (aff N) (even_phm_of_eulerPoincareKernel μ hΦ) (hasCompactSupport_phm μ hΦ) hc (continuous_pR₂ w) continuous_const continuous_id sa _ x
    rw [e]
    refine (Tf_sub_of_continuous μ lR (aff N) (even_phm_of_eulerPoincareKernel μ hΦ) (hasCompactSupport_phm μ hΦ) hc g2 g1).trans ?_
    rw [Tf_comp_continuousLinearMap μ lR (aff N) (even_phm_of_eulerPoincareKernel μ hΦ) (hasCompactSupport_phm μ hΦ) hc cf _ fun m v => by
      show v * rho (rev m) * dWm w _ = v * dWm w _ * rho (rev m)
      rw [mul_assoc, mul_assoc, show rho (rev m) * dWm w ((SymmetricComplexGL N).Y j) = dWm w ((SymmetricComplexGL N).Y j) * rho (rev m) from rho_mul_oD_comm _ _], dh]
    rfl
  have c4 : FormHomotopyOperator (SymmetricComplexGL N) (Phm Φ) μ lR se (fun g => ∑ a, lR (ep a) (rightLieDerivative₂ (LL N) ((SymmetricComplexGL N).Y a) (fr w A x) g)) = -DLk w (hr w μ Φ se A) x := by
    simp only [sum_deriv_rightForm w sa, ← chain_eq a]
    have : FormHomotopyOperator (SymmetricComplexGL N) (Phm Φ) μ lR se (fun g => -fr w (DLk w A) x g) = -FormHomotopyOperator (SymmetricComplexGL N) (Phm Φ) μ lR se (fr w (DLk w A) x) := by
      simp only [FormHomotopyOperator, map_neg]
      exact integral_neg _
    rw [this]
    exact congrArg Neg.neg (hr_DLk_comm w μ hΦ hc sa x)
  rw [c1, c2] at co
  rw [co, dK1 sh, c4, DRk]
  have t : ∀ j, lR (ep j) (rightLieDerivative₂ (LL N) ((SymmetricComplexGL N).Y j) (hr w μ Φ se A) x - hr w μ Φ se A x * dWm w ((SymmetricComplexGL N).Y j)) =
      -(rightLieDerivative₂ (LL N) ((SymmetricComplexGL N).Y j) (hr w μ Φ se A) x * (-e1 j) + hr w μ Φ se A x * eW w j) := fun j => by
    rw [lR_ap, rev_wedgeOperator, ← e1_eq, sub_mul, eW_eq_e1_mul, mul_assoc, dWm_mul_e1_comm, mul_neg, neg_add, neg_neg]
    rw [sub_eq_add_neg]
  simp only [c3, t, Finset.sum_neg_distrib]
  abel
end TwistedTraceFormula.FockAlgebraHomotopy
end
end
section
open MeasureTheory Matrix Filter Topology
open scoped Kronecker Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.EulerPoincareHomotopy₂
open UnitaryBaseChange
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] {w : (SymmetricComplexGL N).CoefficientSystem δ} (μ : Measure (GC N)) [μ.IsHaarMeasure]
theorem tw_mul (Φ₁ Φ₂ : GC N → Matrix (Finset (Sy.ιP N)) (Finset (Sy.ιP N)) ℝ) (x y : GC N) :
    tW w Φ₁ y * tW w Φ₂ (y⁻¹ * x) = (Φ₁ y * Φ₂ (y⁻¹ * x)).map Complex.ofReal ⊗ₖ w.W x := by
  simp only [tW, ← mul_kronecker_mul, ← RingValuedConvolution.mapM, ← map_mul, mul_inv_cancel_left]
theorem tw_conv (Φ₁ Φ₂ : GC N → Matrix (Finset (Sy.ιP N)) (Finset (Sy.ιP N)) ℝ) :
    kernelConvolution₂ μ (tW w Φ₁) (tW w Φ₂) = tW w (fun x => of fun P Q => ∫ y, (Φ₁ (x * y) * Φ₂ y⁻¹) P Q ∂μ) := by
  funext x
  ext p q
  have e : ∫ y, (Φ₁ y * Φ₂ (y⁻¹ * x)) p.1 q.1 ∂μ = ∫ y, (Φ₁ (x * y) * Φ₂ y⁻¹) p.1 q.1 ∂μ := by
    rw [← integral_mul_left_eq_self (fun y => (Φ₁ y * Φ₂ (y⁻¹ * x)) p.1 q.1) x]
    simp
  simp only [kernelConvolution₂, of_apply, tw_mul, RingValuedConvolution.tW_apply₂, kroneckerMap_apply, map_apply]
  rw [integral_mul_const, integral_complex_ofReal, e]
theorem ht_iter {S A : GC N → CochainMatrix N δ} (hS : IsHomotopicToOne w μ S) (hA : Chain w A) (j : ℕ) :
    Chain w ((fun A' => kernelConvolution₂ μ S A')^[j] A) ∧ ∃ h, Ker w h ∧ LowersDegreeByOne h ∧
      ∀ x, ((fun A' => kernelConvolution₂ μ S A')^[j] A) x - A x = dK w 1 h x := by
  have := BumpSmoothing.gc_right μ
  induction j with
  | zero => exact ⟨hA, _, SelfAdjointFunctionalCalculus.ker_zero, SelfAdjointFunctionalCalculus.deg1_zero, fun x => by rw [SelfAdjointFunctionalCalculus.dK_zero_kernel 1 (Or.inr rfl)]; simp⟩
  | succ j ih =>
    obtain ⟨c, h, k, d, e⟩ := ih
    obtain ⟨h₁, k₁, d₁, e₁⟩ := hS.2 _ c
    rw [Function.iterate_succ_apply']
    refine ⟨RingValuedConvolution.chain_conv μ hS.1 c, _, SelfAdjointFunctionalCalculus.ker_lc k₁ k 1, SelfAdjointFunctionalCalculus.deg1_lc d₁ d 1, fun x => ?_⟩
    rw [SelfAdjointFunctionalCalculus.dK_one_lc k₁ k, one_smul, ← e₁, ← e]
    abel
end TwistedTraceFormula.EulerPoincareHomotopy₂
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
theorem twConv : ∀ N, TensorConvolutionCompat (N := N) := fun N δ _ _ w μ hμ Φ₁ Φ₂ _ _ => by
  have := hμ
  exact EulerPoincareHomotopy₂.tw_conv μ Φ₁ Φ₂
theorem htIter : ∀ N, HtIterP (N := N) := fun N δ _ _ w μ hμ S A j hS hA => by
  have := hμ
  exact (EulerPoincareHomotopy₂.ht_iter μ hS hA j).2
end TwistedTraceFormula
end
end
section
open MeasureTheory Matrix Filter Topology
open scoped Kronecker Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.HomotopyToIdentity
open UnitaryBaseChange
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] {w : (SymmetricComplexGL N).CoefficientSystem δ} (μ : Measure (GC N)) [μ.IsHaarMeasure]
theorem ht1_conv {B C : GC N → CochainMatrix N δ} (hB : IsHomotopicToOne w μ B) (hC : IsHomotopicToOne w μ C) : IsHomotopicToOne w μ (kernelConvolution₂ μ B C) := by
  have := BumpSmoothing.gc_right μ
  refine ⟨RingValuedConvolution.chain_conv μ hB.1 hC.1, fun A hA => ?_⟩
  obtain ⟨h₂, k₂, d₂, e₂⟩ := hC.2 A hA
  obtain ⟨h₁, k₁, d₁, e₁⟩ := hB.2 _ (RingValuedConvolution.chain_conv μ hC.1 hA)
  refine ⟨_, SelfAdjointFunctionalCalculus.ker_lc k₁ k₂ 1, SelfAdjointFunctionalCalculus.deg1_lc d₁ d₂ 1, fun x => ?_⟩
  rw [RingValuedConvolution.conv_assoc μ hB.1.1 hC.1.1 hA.1, SelfAdjointFunctionalCalculus.dK_one_lc k₁ k₂, one_smul, ← e₁, ← e₂]
  abel
theorem ht1_iter {S : GC N → CochainMatrix N δ} (hS : IsHomotopicToOne w μ S) (j : ℕ) :
    IsHomotopicToOne w μ ((fun A' => kernelConvolution₂ μ S A')^[j] S) := by
  induction j with
  | zero => exact hS
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact ht1_conv μ hS ih
end TwistedTraceFormula.HomotopyToIdentity
end
end
section
open Matrix Filter Topology MeasureTheory Set
open scoped ContDiff Kronecker Matrix.Norms.Operator Pointwise unitInterval
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.FockAlgebraHomotopy
open UnitaryBaseChange LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas TwistedTraceFormula.RingValuedConvolution
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ]
  (w : (SymmetricComplexGL N).CoefficientSystem δ) (μ : Measure (GC N)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
  {Φ : GC N → RealExteriorMatrix (Sy.ιP N)} {se : (Sy.ιP N → ℝ) → GC N} {A k : GC N → CochainMatrix N δ}
theorem ker_neg (h : Ker w k) : Ker w fun x => -k x :=
  ⟨smK (h.s.comp (contDiff_neg (𝕜 := ℝ))), h.cs.neg, fun g hg x => by rw [h.eqL g hg, mul_neg], fun g hg x => by rw [h.eqR g hg, neg_mul]⟩
theorem deg_neg (h : LowersDegreeByOne k) : LowersDegreeByOne fun x => -k x := fun x P Q e => h x P Q fun c => e (by simp [c])
theorem dK_one_neg (s : IsLocallySmoothRestriction (LL N) k) (x) : dK w 1 (fun x => -k x) x = -dK w 1 k x := by
  have s' : IsLocallySmoothRestriction (LL N) fun x => -k x := s.comp (contDiff_neg (𝕜 := ℝ))
  have a : ∀ Z, dL (LL N) Z (fun x => -k x) x = -dL (LL N) Z k x := fun Z => ((s.hL Z x).fun_neg).deriv
  have b : ∀ Z, rightLieDerivative₂ (LL N) Z (fun x => -k x) x = -rightLieDerivative₂ (LL N) Z k x := fun Z => ((s.hR Z x).fun_neg).deriv
  rw [dK1 s', dK1 s, DLk, DRk, DLk, DRk]
  simp only [a, b, mul_neg, neg_mul, neg_neg, ← Finset.sum_neg_distrib, neg_add, ← Finset.sum_add_distrib]
theorem hom (hΦ : EulerPoincareKernel (SymmetricComplexGL N) μ Φ) (hc : ContinuousOn se (SymmetricComplexGL N).U) (hs : ∀ w ∈ (SymmetricComplexGL N).U, (SymmetricComplexGL N).pt (se w) = w) (a : Chain w A) :
    (Ker w (hl w μ Φ se A) ∧ LowersDegreeByOne (hl w μ Φ se A) ∧ ∀ x, kernelConvolution₂ μ (tW w Φ) A x - A x = dK w 1 (hl w μ Φ se A) x) ∧
    (Ker w (fun x => -hr w μ Φ se A x) ∧ LowersDegreeByOne (fun x => -hr w μ Φ se A x) ∧
      ∀ x, kernelConvolution₂ μ A (tW w Φ) x - A x = dK w 1 (fun x => -hr w μ Φ se A x) x) := by
  have k1 : Ker w (hl w μ Φ se A) := ⟨smK (sm_LL_hl w μ hΦ hc a.1.s), hasCompactSupport_leftHomotopy w μ hΦ hc a.1.cs,
    fun g hg x => hl_mul_left_equivariant w μ hΦ hc hs a.1 g hg x, fun g hg x => hl_mul_right_equivariant w μ hΦ hc a.1 g hg x⟩
  have k2 : Ker w (hr w μ Φ se A) := ⟨smK (smooth_hr w μ hΦ hc a.1.s), hasCompactSupport_rightHomotopy w μ hΦ hc a.1.cs,
    fun g hg x => hr_mul_left_of_mem_K w μ hΦ hc a.1 g hg x, fun g hg x => hr_mul_right_of_mem_K w μ hΦ hc hs a.1 g hg x⟩
  refine ⟨⟨k1, deg1_hl_of_deg0 w μ hΦ hc a.1 a.2.1, left_id w μ hΦ hc hs a⟩, ker_neg w k2, deg_neg (deg1_hr_of_deg0 w μ hΦ hc a.1 a.2.1), fun x => ?_⟩
  rw [dK_one_neg w k2.s]
  exact right_id w μ hΦ hc hs a x
end TwistedTraceFormula.FockAlgebraHomotopy
namespace TwistedTraceFormula
open UnitaryBaseChange
theorem eulerPoincare_homotopy : ∀ N, EulerPoincareHomotopy (N := N) := fun N δ _ _ w μ hμ => by
  have hr := TwistedTraceFormula.BumpSmoothing.gc_right μ
  obtain ⟨se, hc, hs⟩ := (FockAlgebraHomotopy.aff N).sec
  refine ⟨fun V hV hK => ?_, TwistedTraceFormula.twConv N δ w μ hμ, TwistedTraceFormula.htIter N δ w μ hμ⟩
  obtain ⟨Φ, h1, h2⟩ := (eulerPoincareExists_holds (GC N) (Matrix (Fin N) (Fin N) ℂ) (Sy.ιP N) (Sy.ιK N) (SymmetricComplexGL N) μ hμ hr).1 V hV hK
  refine ⟨Φ, h1, h2, ⟨RingValuedConvolution.chain_tW h1, fun A a => ?_⟩, fun A a => ?_⟩
  · obtain ⟨⟨a1, a2, a3⟩, -⟩ := FockAlgebraHomotopy.hom w μ h1 hc hs a
    exact ⟨_, a1, a2, a3⟩
  · obtain ⟨-, a1, a2, a3⟩ := FockAlgebraHomotopy.hom w μ h1 hc hs a
    exact ⟨_, a1, a2, a3⟩
end TwistedTraceFormula
end
end
