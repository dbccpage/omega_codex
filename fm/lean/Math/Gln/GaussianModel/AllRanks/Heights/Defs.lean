import Gln.GaussianModel.AllRanks.Heights.Discrepancy
import Gln.GaussianModel.AllRanks.Heights.SystemSize

noncomputable section

namespace Maass.Height
open GaussianFoundations GaussianFoundations.Galois Grand Filter Topology

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} (h : Height k F) {X Y : InvertibleMatrixClass Ω} {a : Auto Ω} {s δ : ℝ} {I : Type*} {l : Filter I}

theorem size_map_matrixClass_iff (m : F a.1.graph) : ((matrixClass a).map h.emb).Size s δ ↔ HasSize (h.emb a.1.graph) s δ := by
  rw [InvertibleMatrixClass.map_matrixClass _ m, InvertibleMatrixClass.size_matrixClass, Auto.graph_map _ m]

def matrixSizes : Sizes (InvertibleMatrixClass Ω) where
  Has X s δ := X.Over F ∧ (X.map h.emb).Size s δ
  size_nonneg x := x.2.size_nonneg
  error_nonneg x := x.2.error_nonneg
  mono x l l' := ⟨x.1, x.2.mono l l'⟩
  one := by simpa using InvertibleMatrixClass.Size.one
  mul x y := ⟨x.1.mul y.1, InvertibleMatrixClass.map_mul h.emb x.1 y.1 ▸ (InvertibleMatrixClass.sizes _).mul x.2 y.2⟩

theorem matrixSizes_apply : h.matrixSizes X s δ ↔ X.Over F ∧ (X.map h.emb).Size s δ := .rfl

theorem matrixSizes_matrixClass_iff : h.matrixSizes (matrixClass a) s δ ↔ F a.1.graph ∧ HasSize (h.emb a.1.graph) s δ := by
  rw [matrixSizes_apply, InvertibleMatrixClass.over_matrixClass_iff]; exact and_congr_right h.size_map_matrixClass_iff

instance : h.matrixSizes.Cancels where
  add x y := ⟨x.1.mul y.1, InvertibleMatrixClass.map_mul h.emb x.1 y.1 ▸ x.2.mul y.2⟩
  inv x := ⟨x.1.inv, InvertibleMatrixClass.map_inv h.emb x.1 ▸ x.2.inv⟩
  trans {X Y Z s δ t ε} x y := by
    obtain ⟨a, b, c, i, j, k, rfl, rfl, rfl⟩ := InvertibleMatrixClass.exists_triple X Y Z
    have e {a b : Auto Ω} (i : Indep a.1.graph b.1.graph) : matrixClass a / matrixClass b = matrixClass (a * b⁻¹) := by
      rw [matrixClass_mul_of_indep (Auto.indep_inv i.symm).symm, matrixClass_inv, div_eq_mul_inv]
    simp only [e i, e j, e k, matrixSizes_matrixClass_iff] at x y ⊢
    rw [show a * c⁻¹ = a * b⁻¹ * (b * c⁻¹) by group]
    exact ⟨Auto.mul_mem x.1 y.1, by rw [Auto.graph_mul, h.emb.map_relComp x.1 y.1]; exact x.2.relComp y.2⟩

variable {h} {X Y : I → InvertibleMatrixClass Ω}

theorem within_matrixSizes (x : ∀ i, (X i).Over F) : h.matrixSizes.Within l X s ↔ (InvertibleMatrixClass.sizes h.L).Within l (fun i => (X i).map h.emb) s := by
  simp [Sizes.Within, matrixSizes_apply, x]

theorem agree_matrixSizes (x : ∀ i, (X i).Over F) (y : ∀ i, (Y i).Over F) :
    h.matrixSizes.Agree l X Y ↔ Tendsto (fun i => disc ((X i).map h.emb) ((Y i).map h.emb)) l (𝓝 0) := by
  simp [← agree_iff, Sizes.Agree, Sizes.Negligible, matrixSizes_apply, (x _).div (y _), InvertibleMatrixClass.map_div, x, y]

end Maass.Height
