import Mathlib
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.EigenspaceIntertwiners.FreeAlgebraSurjective
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.MinimalPolynomialKernel.EigenspaceBaseChange
noncomputable section
open Polynomial IntermediateField Matrix

namespace PadicSections.G.EigenspaceIntertwinerData
open PadicSections.G.MinpolyKernelDimension

structure EigenspaceMatrixDatum (F L : Type) [Field F] [Field L] [Algebra F L] extends D1 F L where
  A : Matrix (Fin w) (Fin 2) L
  A0 : A ≠ 0
  EigenvectorEquation : P.map (algebraMap F L) * A = θ • A
  ρ : ι → Matrix (Fin 2) (Fin 2) L
  IntertwiningEquation : ∀ i, (M i).map (algebraMap F L) * A = A * ρ i

variable {F L : Type} [Field F] [Field L] [Algebra F L] (D : EigenspaceMatrixDatum F L)

abbrev EigenspaceMatrixDatum.OperatorMatrixOverL : Matrix (Fin D.w) (Fin D.w) L := D.P.map (algebraMap F L)
abbrev EigenspaceMatrixDatum.MatrixOverL (i : D.ι) : Matrix (Fin D.w) (Fin D.w) L := (D.M i).map (algebraMap F L)
abbrev EigenspaceMatrixDatum.E : Submodule L (Fin D.w → L) := Module.End.eigenspace (Matrix.toLin' D.OperatorMatrixOverL) D.θ

def em {K : IntermediateField F L} {n : ℕ} (u : Fin n → K) : Fin n → L := algebraMap K L ∘ u

theorem em_add {K : IntermediateField F L} {n : ℕ} (u v : Fin n → K) : em (u + v) = em u + em v := by
  funext j; simp [em]
theorem em_smul {K : IntermediateField F L} {n : ℕ} (c : K) (u : Fin n → K) :
    em (c • u) = (c : L) • em u := by
  funext j; simp [em]
theorem em_zero {K : IntermediateField F L} {n : ℕ} : em (0 : Fin n → K) = 0 := by
  funext j; simp [em]
theorem em_inj {K : IntermediateField F L} {n : ℕ} {u v : Fin n → K} (h : em u = em v) : u = v := by
  funext j
  have := congrFun h j
  simpa [em] using this

theorem em_mulVec {K : IntermediateField F L} {m n : ℕ} (Q : Matrix (Fin m) (Fin n) F) (u : Fin n → K) :
    em (Q.map (algebraMap F K) *ᵥ u) = Q.map (algebraMap F L) *ᵥ em u := by
  funext i
  simp only [em, Function.comp_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul]
  rfl

theorem EigenspaceMatrixDatum.em_mem (u : D.EigenspaceOverK) : em u.1 ∈ D.E := by
  rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
  have h := Module.End.mem_eigenspace_iff.mp u.2
  rw [Matrix.toLin'_apply] at h
  rw [← em_mulVec, h, em_smul]
  rfl

def EigenspaceMatrixDatum.bK : Module.Basis (Fin 2) D.K D.EigenspaceOverK := Module.finBasisOfFinrankEq D.K D.EigenspaceOverK D.finrank_eigenspaceOverK

theorem EigenspaceMatrixDatum.PK_map_eq_PL : D.OperatorMatrixOverK.map (algebraMap D.K L) = D.OperatorMatrixOverL := by
  rw [Matrix.map_map]
  congr 1

theorem EigenspaceMatrixDatum.finrank_E_le : Module.finrank L D.E ≤ 2 := by
  have h := PadicSections.G.EigenspaceScalarExtension.rk_eig (L := L) D.OperatorMatrixOverK D.t
  rw [D.PK_map_eq_PL, AdjoinSimple.algebraMap_gen, D.finrank_eigenspaceOverK] at h
  exact h

theorem EigenspaceMatrixDatum.linearIndependent_em_bK : LinearIndependent L (fun k => em (D.bK k).1) := by
  have hli : LinearIndependent D.K (fun k => ((D.bK k : D.EigenspaceOverK) : Fin D.w → D.K)) :=
    D.bK.linearIndependent.map' D.EigenspaceOverK.subtype (Submodule.ker_subtype D.EigenspaceOverK)
  exact linearIndependent_algebraMap_comp_iff.mpr hli

def EigenspaceMatrixDatum.ue (k : Fin 2) : D.E := ⟨em (D.bK k).1, D.em_mem (D.bK k)⟩

theorem EigenspaceMatrixDatum.linearIndependent_ue : LinearIndependent L D.ue :=
  LinearIndependent.of_comp D.E.subtype D.linearIndependent_em_bK

theorem EigenspaceMatrixDatum.finrank_E : Module.finrank L D.E = 2 := by
  apply le_antisymm D.finrank_E_le
  simpa using D.linearIndependent_ue.fintype_card_le_finrank

def EigenspaceMatrixDatum.bE : Module.Basis (Fin 2) L D.E :=
  basisOfLinearIndependentOfCardEqFinrank D.linearIndependent_ue (by simp [D.finrank_E])

theorem EigenspaceMatrixDatum.eigenspaceBasis_apply_eq_embed (k : Fin 2) : (D.bE k : Fin D.w → L) = em (D.bK k).1 := by
  simp [EigenspaceMatrixDatum.bE, EigenspaceMatrixDatum.ue]

theorem embed_smul_base {K : IntermediateField F L} {n : ℕ} (c : F) (u : Fin n → K) :
    em (c • u) = algebraMap F L c • em u := by
  funext j; simp [em, Algebra.smul_def]

def EigenspaceMatrixDatum.generatorMatrixOverL : Option D.ι → Matrix (Fin D.w) (Fin D.w) L
  | none => algebraMap L _ D.θ
  | some i => D.MatrixOverL i
def EigenspaceMatrixDatum.generatorRankTwoMatrix : Option D.ι → Matrix (Fin 2) (Fin 2) L
  | none => algebraMap L _ D.θ
  | some i => D.ρ i
def EigenspaceMatrixDatum.evL : D.Fr →ₐ[F] Matrix (Fin D.w) (Fin D.w) L := FreeAlgebra.lift F D.generatorMatrixOverL
def EigenspaceMatrixDatum.evR : D.Fr →ₐ[F] Matrix (Fin 2) (Fin 2) L := FreeAlgebra.lift F D.generatorRankTwoMatrix

theorem EigenspaceMatrixDatum.em_ev (p : D.Fr) (u : D.EigenspaceOverK) : em (D.evK p u).1 = D.evL p *ᵥ em u.1 := by
  induction p using FreeAlgebra.induction generalizing u with
  | grade0 c =>
    simp only [AlgHom.commutes, Module.algebraMap_end_apply]
    show em (c • u.1) = _
    rw [embed_smul_base, Algebra.algebraMap_eq_smul_one (A := Matrix (Fin D.w) (Fin D.w) L) c, Matrix.smul_mulVec,
      Matrix.one_mulVec, algebraMap_smul]
  | grade1 x =>
    cases x with
    | none =>
      simp only [D1.evK, EigenspaceMatrixDatum.evL, FreeAlgebra.lift_ι_apply, D1.eigenspaceGeneratorOverK, EigenspaceMatrixDatum.generatorMatrixOverL]
      rw [LinearMap.restrictScalars_apply, D.TK_apply_coe, em_smul, Algebra.algebraMap_eq_smul_one,
        Matrix.smul_mulVec, Matrix.one_mulVec]
      rfl
    | some i =>
      simp only [D1.evK, EigenspaceMatrixDatum.evL, FreeAlgebra.lift_ι_apply, D1.eigenspaceGeneratorOverK, EigenspaceMatrixDatum.generatorMatrixOverL]
      rw [LinearMap.restrictScalars_apply, D.MK_apply, em_mulVec]
  | mul a b ha hb =>
    rw [map_mul D.evK, map_mul D.evL, Module.End.mul_apply, ha, hb, Matrix.mulVec_mulVec]
  | add a b ha hb =>
    rw [map_add D.evK, map_add D.evL, LinearMap.add_apply, Submodule.coe_add, em_add, ha, hb,
      Matrix.add_mulVec]

theorem EigenspaceMatrixDatum.evalOverL_mul_eq_mul_evalRankTwo (p : D.Fr) : D.evL p * D.A = D.A * D.evR p := by
  induction p using FreeAlgebra.induction with
  | grade0 c => simp [Algebra.algebraMap_eq_smul_one]
  | grade1 x =>
    cases x with
    | none => simp [EigenspaceMatrixDatum.evL, EigenspaceMatrixDatum.evR, EigenspaceMatrixDatum.generatorMatrixOverL, EigenspaceMatrixDatum.generatorRankTwoMatrix, Algebra.algebraMap_eq_smul_one]
    | some i => simpa [EigenspaceMatrixDatum.evL, EigenspaceMatrixDatum.evR, EigenspaceMatrixDatum.generatorMatrixOverL, EigenspaceMatrixDatum.generatorRankTwoMatrix] using D.IntertwiningEquation i
  | mul a b ha hb =>
    rw [map_mul D.evL, map_mul D.evR, Matrix.mul_assoc, hb, ← Matrix.mul_assoc, ha, Matrix.mul_assoc]
  | add a b ha hb =>
    rw [map_add D.evL, map_add D.evR, Matrix.add_mul, Matrix.mul_add, ha, hb]

def EigenspaceMatrixDatum.EigenspaceMatrixUnit (i j : Fin 2) : D.EigenspaceOverK →ₗ[D.K] D.EigenspaceOverK := Matrix.toLin D.bK D.bK (Matrix.single i j 1)

theorem EigenspaceMatrixDatum.Tu_apply_bK (i j k : Fin 2) : D.EigenspaceMatrixUnit i j (D.bK k) = if j = k then D.bK i else 0 := by
  rw [EigenspaceMatrixDatum.EigenspaceMatrixUnit, Matrix.toLin_self]
  by_cases h : j = k
  · subst h
    rw [if_pos rfl, Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp only [Matrix.single_apply]; simp; intro h; exact absurd h.symm hb
    · simp
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [Matrix.single_apply, h]

theorem EigenspaceMatrixDatum.pu (i j : Fin 2) : ∃ p, D.evK p = (D.EigenspaceMatrixUnit i j).restrictScalars F := D.exists_eigenspaceEval_eq_restrictScalars _

theorem EigenspaceMatrixDatum.exists_evL_mulVec_em_bK (i j : Fin 2) : ∃ p, ∀ k, D.evL p *ᵥ em (D.bK k).1 = if j = k then em (D.bK i).1 else 0 := by
  obtain ⟨p, hp⟩ := D.pu i j
  refine ⟨p, fun k => ?_⟩
  rw [← D.em_ev, hp, LinearMap.restrictScalars_apply, D.Tu_apply_bK]
  split_ifs
  · rfl
  · exact em_zero

end PadicSections.G.EigenspaceIntertwinerData
