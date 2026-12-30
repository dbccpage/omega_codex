import Mathlib
import Gln.AnabelianGeometry.Foundations.Lattices.StableLattice.IntegerEmbedding

set_option linter.unusedSectionVars false

noncomputable section

namespace PadicSections
namespace G
namespace StableLatticeBasisMatrix

open FunctionFieldLFunctionRoots PadicIntegerEmbedding

attribute [local instance] CoefficientRingDVR.padicIntAlgebra₃

variable {l : ℕ} [Fact l.Prime] {E : Type} [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]
  {m : Type} [Fintype m] [DecidableEq m]

theorem basis_ex (Λ : Submodule (integralClosure ℤ_[l] E) (m → integralClosure ℤ_[l] E))
    (a : integralClosure ℤ_[l] E) (ha : a ≠ 0) (h : ∀ i, (Pi.single i a : m → _) ∈ Λ) :
    Nonempty (Module.Basis m (integralClosure ℤ_[l] E) Λ) := by
  have : IsDiscreteValuationRing (integralClosure ℤ_[l] E) := CoefficientRingDVR.isDiscreteValuationRing_integerRing
  obtain ⟨n, bn⟩ := Submodule.basisOfPid (Pi.basisFun (integralClosure ℤ_[l] E) m) Λ
  have h1 : Module.finrank (integralClosure ℤ_[l] E) Λ = n := by
    rw [Module.finrank_eq_card_basis bn, Fintype.card_fin]
  have h2 : Module.finrank (integralClosure ℤ_[l] E) Λ ≤ Fintype.card m := by
    have := Submodule.finrank_le Λ
    rwa [Module.finrank_pi] at this
  have hli : LinearIndependent (integralClosure ℤ_[l] E) (fun i => (⟨Pi.single i a, h i⟩ : Λ)) := by
    apply LinearIndependent.of_comp Λ.subtype
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have := congrFun hc i
    simp only [Function.comp_apply, Submodule.subtype_apply, Finset.sum_apply, Pi.smul_apply,
      Pi.single_apply, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      if_true, Pi.zero_apply] at this
    exact (mul_eq_zero.mp this).resolve_right ha
  have h3 : Fintype.card m ≤ Module.finrank (integralClosure ℤ_[l] E) Λ := hli.fintype_card_le_finrank
  have hn : Fintype.card m = n := by omega
  exact ⟨bn.reindex (Fintype.equivFinOfCardEq hn).symm⟩

def latticeBasisMatrix (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l) {Λ : Submodule (integralClosure ℤ_[l] E) (m → integralClosure ℤ_[l] E)}
    (b : Module.Basis m (integralClosure ℤ_[l] E) Λ) : Matrix m m (EllAdicAlgClosure l) :=
  fun r k => integersEmbedding₂ j ((b k : m → integralClosure ℤ_[l] E) r)

theorem jO_apply_eq_sum_bmat_mul_repr (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l) {Λ : Submodule (integralClosure ℤ_[l] E) (m → integralClosure ℤ_[l] E)}
    (b : Module.Basis m (integralClosure ℤ_[l] E) Λ) (x : Λ) (r : m) :
    integersEmbedding₂ j ((x : m → integralClosure ℤ_[l] E) r) = ∑ k, latticeBasisMatrix j b r k * integersEmbedding₂ j (b.repr x k) := by
  conv_lhs => rw [← b.sum_repr x]
  rw [Submodule.coe_sum, Finset.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, map_mul, mul_comm]
  rfl

theorem isUnit_det_bmat (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l) {Λ : Submodule (integralClosure ℤ_[l] E) (m → integralClosure ℤ_[l] E)}
    (b : Module.Basis m (integralClosure ℤ_[l] E) Λ)
    (a : integralClosure ℤ_[l] E) (ha : a ≠ 0) (h : ∀ i, (Pi.single i a : m → _) ∈ Λ) :
    IsUnit (latticeBasisMatrix j b).det := by
  let Cj : Matrix m m (EllAdicAlgClosure l) := fun k i => integersEmbedding₂ j (b.repr ⟨Pi.single i a, h i⟩ k)
  have hBC : latticeBasisMatrix j b * Cj = Matrix.diagonal fun _ => integersEmbedding₂ j a := by
    ext r i
    rw [Matrix.mul_apply]
    have := jO_apply_eq_sum_bmat_mul_repr j b ⟨Pi.single i a, h i⟩ r
    simp only at this
    rw [← this]
    by_cases hri : r = i
    · subst hri; simp
    · simp [hri]
  have hd : (latticeBasisMatrix j b).det * Cj.det = (integersEmbedding₂ j a) ^ Fintype.card m := by
    rw [← Matrix.det_mul, hBC, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ]
  have hne : (integersEmbedding₂ j a) ^ Fintype.card m ≠ 0 :=
    pow_ne_zero _ (fun h0 => ha (jO_injective j (by rw [h0, map_zero])))
  refine isUnit_iff_ne_zero.mpr fun h0 => hne ?_
  rw [← hd, h0, zero_mul]

theorem conj_ex (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l) {Λ : Submodule (integralClosure ℤ_[l] E) (m → integralClosure ℤ_[l] E)}
    (b : Module.Basis m (integralClosure ℤ_[l] E) Λ) (M : Matrix m m (EllAdicAlgClosure l))
    (hs : ∀ x ∈ Λ, ∃ y ∈ Λ, ∀ k, integersEmbedding₂ j (y k) = ∑ k', M k k' * integersEmbedding₂ j (x k')) :
    ∃ D : Matrix m m (integralClosure ℤ_[l] E), M * latticeBasisMatrix j b = latticeBasisMatrix j b * D.map (integersEmbedding₂ j) := by
  choose y hy e using fun k => hs _ (b k).2
  refine ⟨fun k' k => b.repr ⟨y k, hy k⟩ k', ?_⟩
  ext r k
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have h1 := jO_apply_eq_sum_bmat_mul_repr j b ⟨y k, hy k⟩ r
  simp only at h1
  have e2 : ∑ j1, M r j1 * latticeBasisMatrix j b j1 k = integersEmbedding₂ j (y k r) := (e k r).symm
  rw [e2, h1]
  rfl

end StableLatticeBasisMatrix
end G
end PadicSections
