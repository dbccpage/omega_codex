import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.GenericPoint
noncomputable section
open Classical
namespace PadicSections.G.JacobianLinearForms

variable {R : Type} [CommRing R]

theorem dot_of_lin {w : ℕ} (φ : (Fin w → R) →ₗ[R] R) (v : Fin w → R) :
    (fun k => φ (fun j => if k = j then (1 : R) else 0)) ⬝ᵥ v = φ v := by
  rw [LinearMap.pi_apply_eq_sum_univ φ v]
  simp [dotProduct, mul_comm]

theorem exists_pow_smul_eq_mulVec_add_pow_smul (p w : ℕ) [Fact p.Prime] (A : Matrix (Fin w) (Fin w) ℤ_[p]) : ∃ c : ℕ, ∀ (n : ℕ) (x : Fin w → ℤ_[p]),
  (∀ r : Fin w → ℤ_[p], Matrix.vecMul r A = 0 → (p : ℤ_[p]) ^ n ∣ r ⬝ᵥ x) → ∃ y z : Fin w → ℤ_[p], (p : ℤ_[p]) ^ c • x = A.mulVec y + (p : ℤ_[p]) ^ n • z := by
  set N : Submodule ℤ_[p] (Fin w → ℤ_[p]) := LinearMap.range (Matrix.mulVecLin A) with hN
  obtain ⟨m, S⟩ := N.smithNormalForm (Pi.basisFun ℤ_[p] (Fin w))
  have ha : ∀ i, S.a i ≠ 0 := by
    intro i h0
    have h1 := S.snf i
    rw [h0, zero_smul] at h1
    exact S.bN.ne_zero i (Subtype.ext h1)
  have hk : ∀ i, ∃ k : ℕ, S.a i ∣ (p : ℤ_[p]) ^ k := by
    intro i
    refine ⟨(S.a i).valuation, ?_⟩
    set u := PadicInt.unitCoeff (ha i)
    refine ⟨((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]), ?_⟩
    conv_rhs => rw [PadicInt.unitCoeff_spec (ha i)]
    rw [mul_comm (u : ℤ_[p]), mul_assoc, Units.mul_inv, mul_one]
  choose k hk using hk
  refine ⟨Finset.univ.sup k, ?_⟩
  intro n x hx
  set c := Finset.univ.sup k
  have hd : ∀ i, ∃ d, (p : ℤ_[p]) ^ c = S.a i * d := fun i =>
    dvd_trans (hk i) (pow_dvd_pow _ (Finset.le_sup (Finset.mem_univ i)))
  choose d hd using hd
  have hkill : ∀ j, j ∉ Set.range S.f → ∀ v ∈ N, S.bM.coord j v = 0 := by
    intro j hj v hv
    have := S.bN.sum_repr ⟨v, hv⟩
    have h2 : v = ∑ i, S.bN.repr ⟨v, hv⟩ i • (S.bN i : Fin w → ℤ_[p]) := by
      have h3 := congrArg Subtype.val this
      simp only [Submodule.coe_sum, Submodule.coe_smul] at h3
      exact h3.symm
    rw [h2, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [S.snf i, map_smul, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply, if_neg (fun h => hj ⟨i, h⟩)]
    simp
  have hdiv : ∀ j, j ∉ Set.range S.f → (p : ℤ_[p]) ^ n ∣ S.bM.coord j x := by
    intro j hj
    have := hx (fun k => S.bM.coord j (fun j => if k = j then (1 : ℤ_[p]) else 0)) ?_
    · rwa [dot_of_lin] at this
    funext k
    rw [Pi.zero_apply]
    have e1 : Matrix.vecMul (fun k => S.bM.coord j (fun j => if k = j then (1 : ℤ_[p]) else 0)) A k =
        (fun k => S.bM.coord j (fun j => if k = j then (1 : ℤ_[p]) else 0)) ⬝ᵥ A.mulVec (fun j => if k = j then (1 : ℤ_[p]) else 0) := by
      rw [Matrix.dotProduct_mulVec]
      simp [dotProduct]
    rw [e1, dot_of_lin]
    exact hkill j hj _ ⟨fun j => if k = j then (1 : ℤ_[p]) else 0, rfl⟩
  choose! t ht using hdiv
  let z : Fin w → ℤ_[p] := ∑ j, (if j ∈ Set.range S.f then 0 else t j) • S.bM j
  let u : Fin w → ℤ_[p] := x - (p : ℤ_[p]) ^ n • z
  have hzc : ∀ j, S.bM.coord j z = if j ∈ Set.range S.f then 0 else t j := by
    intro j
    simp only [z, map_sum, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq']; simp
  have huc : ∀ j, j ∉ Set.range S.f → S.bM.coord j u = 0 := by
    intro j hj
    simp only [u, map_sub, map_smul, hzc, if_neg hj, smul_eq_mul]
    rw [← ht j hj]; ring
  let v : Fin w → ℤ_[p] := ∑ i, (d i * S.bM.coord (S.f i) u) • (S.bN i : Fin w → ℤ_[p])
  have hvN : v ∈ N := Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (S.bN i).2
  have hvu : v = (p : ℤ_[p]) ^ c • u := by
    rw [S.bM.ext_elem_iff]
    intro j
    have ej : ∀ y, S.bM.repr y j = S.bM.coord j y := fun y => rfl
    rw [ej, ej]
    simp only [v, map_sum, map_smul, S.snf, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    by_cases hj : j ∈ Set.range S.f
    · obtain ⟨i0, rfl⟩ := hj
      rw [Finset.sum_eq_single i0]
      · rw [if_pos rfl, hd i0]; ring
      · intro b _ hb; rw [if_neg (fun h => hb (S.f.injective h))]
      · simp
    · rw [Finset.sum_eq_zero]
      · rw [← Module.Basis.coord_apply, huc j hj, mul_zero]
      · intro b _; rw [if_neg (fun h => hj ⟨b, h⟩)]
  obtain ⟨y, hy⟩ := hvN
  refine ⟨y, (p : ℤ_[p]) ^ c • z, ?_⟩
  have : Matrix.mulVecLin A y = A.mulVec y := rfl
  rw [← this, hy, hvu]
  simp only [u, smul_sub, smul_smul]
  rw [mul_comm]; abel

end PadicSections.G.JacobianLinearForms
namespace PadicSections.G.LocalCurveModels
theorem assembled_statement_holds : PadicSections.G.LocalCurveModels.H.PadicMatrixUniformBound := fun p w _ A => PadicSections.G.JacobianLinearForms.exists_pow_smul_eq_mulVec_add_pow_smul p w A
end PadicSections.G.LocalCurveModels
