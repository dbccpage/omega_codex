import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.LocalFamilyVector
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.AnalyticPairing
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.L.Vec.ThinOrderLinearAlgebra
variable {p N : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {F : Model 𝔈 K}

theorem false_inv (x : GL (Fin N) K) : (idOrInverseTranspose false x⁻¹).val = x.val.transpose := by
  simp [idOrInverseTranspose, Matrix.transpose_nonsing_inv]

def frameTr (𝔉 : Vec.Frame N F) : Vec.Frame N F where
  o := 𝔉.o
  ω := 𝔉.ω
  B i := (𝔉.B i).transpose
  B_o := by simp [𝔉.B_o]
  small i n r c := 𝔉.small i n c r
  co := (Matrix.transposeLinearEquiv (Fin N) (Fin N) ℚ_[p] K).trans 𝔉.co
  sum_co k := by
    have h := congrArg Matrix.transpose (𝔉.sum_co k.transpose)
    simp only [Matrix.transpose_sum, Matrix.transpose_smul, Matrix.transpose_transpose] at h
    exact h
  tr := 𝔉.tr.comp (Matrix.transposeLinearEquiv (Fin N) (Fin N) ℚ_[p] K).toLinearMap
  e2_tr s k := (𝔉.e2_tr s k.transpose).trans (by rw [Matrix.trace_transpose])
  dual i := (𝔉.dual i).transpose
  tr_dual l k := by
    change 𝔉.tr (Matrix.transpose ((𝔉.dual l).transpose * k)) = 𝔉.co (Matrix.transpose k) l
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, tr_comm, 𝔉.tr_dual]
  isThin := ⟨𝔉.isThin.seven, 𝔉.isThin.pow,
    fun l j => by simpa using 𝔉.isThin.right l j,
    fun l i => by simpa using 𝔉.isThin.left l i,
    fun l i j a b => by simpa using 𝔉.isThin.small l j i b a⟩

theorem frameTr_co (𝔉 : Vec.Frame N F) (k) : (frameTr 𝔉).co k = 𝔉.co k.transpose := rfl

theorem frameTr_tr (𝔉 : Vec.Frame N F) (k) : (frameTr 𝔉).tr k = 𝔉.tr k.transpose := rfl

theorem frameTr_lattice (𝔉 : Vec.Frame N F) (j : ℕ) (κ) :
    κ ∈ Vec.lattice ((frameTr 𝔉).b j) ↔ κ.transpose ∈ Vec.lattice (𝔉.b j) := by
  rw [mem_lattice, mem_lattice]
  refine forall_congr' fun l => ?_
  rw [frameTr_tr, Matrix.transpose_mul, show ((frameTr 𝔉).B l).transpose = 𝔉.B l from Matrix.transpose_transpose _, tr_comm]

theorem mem_frameTr_U (𝔉 : Vec.Frame N F) (j : ℕ) (x y : GL (Fin N) K) :
    (x, y) ∈ (frameTr 𝔉).U j ↔ (idOrInverseTranspose false y⁻¹, idOrInverseTranspose false x⁻¹) ∈ 𝔉.U j := by
  change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
  rw [frameTr_lattice, false_inv, false_inv, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul]
  simp only [frameTr_co]
  tauto

end ArtinAllFieldsProofs.AnalyticPairing
