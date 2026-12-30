import Gln.AutomorphicForms.GeneralLinear.Proofs.HarishChandraFunction.Existence
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.IwasawaDecomposition

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal NNReal Topology Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.HarishChandraFunction_xiR
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.Proofs₂.HarishChandraFunction_xi GeneralLinearForms.ArchimedeanWhittaker

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

open scoped ComplexOrder in
theorem car (g : GL (Fin n) 𝕜) : ∃ x x' : GL (Fin n) 𝕜, IsUnitaryGL x ∧ IsUnitaryGL x' ∧ ∃ t, g = x * dg t * x' := by
  have hP := Matrix.posSemidef_self_mul_conjTranspose g.val
  have hA := hP.1
  have hd := hA.det_eq_prod_eigenvalues
  have h0 : ∀ i, 0 < hA.eigenvalues i := fun i => (hP.eigenvalues_nonneg i).lt_of_ne' fun h => by
    have h1 : g.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
    rw [det_mul, det_conjTranspose, Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h])] at hd
    exact mul_ne_zero h1 (star_ne_zero.2 h1) hd
  set U := hA.eigenvectorUnitary with hU
  have u1 : U.1 * star U.1 = 1 := (Unitary.mem_iff.1 U.2).2
  have u2 : star U.1 * U.1 = 1 := (Unitary.mem_iff.1 U.2).1
  have hs : star U.1 * (g.val * g.valᴴ) * U.1 = diagonal (RCLike.ofReal ∘ hA.eigenvalues) := by
    have := hA.conjStarAlgAut_star_eigenvectorUnitary
    simpa [Unitary.conjStarAlgAut_apply] using this
  let t : Fin n → 𝕜ˣ := fun i => Units.mk0 ((√(hA.eigenvalues i) : ℝ) : 𝕜) (by simpa using (Real.sqrt_pos.2 (h0 i)).ne')
  let x : GL (Fin n) 𝕜 := ⟨U.1, star U.1, u1, u2⟩
  refine ⟨x, (dg t)⁻¹ * x⁻¹ * g, u1, ?_, t, by group⟩
  show ((dg t)⁻¹.val * star U.1 * g.val) * ((dg t)⁻¹.val * star U.1 * g.val)ᴴ = 1
  rw [conjTranspose_mul, conjTranspose_mul, show (star U.1)ᴴ = U.1 from star_star _]
  calc _ = (dg t)⁻¹.val * (star U.1 * (g.val * g.valᴴ) * U.1) * (dg t)⁻¹.valᴴ := by simp only [Matrix.mul_assoc]
    _ = 1 := by
      rw [hs, ModulusCharacterTriangular.diagonalUnit_inv_val₃, diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext i
      have h1 := (Real.sqrt_pos.2 (h0 i)).ne'
      have h2 := Real.mul_self_sqrt (h0 i).le
      simp only [t, Units.val_inv_eq_inv_val, Units.val_mk0, Function.comp, Pi.star_apply, star_inv₀, RCLike.star_def, RCLike.conj_ofReal]
      rw [← RCLike.ofReal_inv, ← RCLike.ofReal_mul, ← RCLike.ofReal_mul, ← RCLike.ofReal_one]
      congr 1
      field_simp
      linarith

theorem unitary_blockEmbedding_succ (κ : GL (Fin n) 𝕜) (h : IsUnitaryGL κ) : IsUnitaryGL (up n.le_succ κ) := by
  have e : (up n.le_succ κ).valᴴ = (up n.le_succ κ⁻¹).val := by
    have e1 : κ⁻¹.val = κ.valᴴ := by
      have := congrArg (κ⁻¹.val * ·) h
      simpa [← Matrix.mul_assoc] using this.symm
    show (1 + inc 𝕜 (n + 1) n * (κ.val - 1) * (inc 𝕜 (n + 1) n)ᵀ)ᴴ = 1 + inc 𝕜 (n + 1) n * (κ⁻¹.val - 1) * (inc 𝕜 (n + 1) n)ᵀ
    have e2 : (inc 𝕜 (n + 1) n)ᴴ = (inc 𝕜 (n + 1) n)ᵀ := by ext a b; simp [inc, apply_ite]
    have e3 : ((inc 𝕜 (n + 1) n)ᵀ)ᴴ = inc 𝕜 (n + 1) n := by rw [← e2, conjTranspose_conjTranspose]
    rw [e1, conjTranspose_add, conjTranspose_mul, conjTranspose_mul, e2, e3, conjTranspose_sub, conjTranspose_one, conjTranspose_one, Matrix.mul_assoc]
  rw [IsUnitaryGL, e, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]

theorem main : ReductionTheory.St_mat → GodementJacquet.St_nu → ArchimedeanRankinSelberg.IwasawaDecompositionBounds₂ → ArchimedeanRankinSelberg.St_lin → ArchimedeanWhittakerIntegrals.St_sc → HarishChandraFunction.ExistsArchimedeanHarishChandraXi := by
  intro hmat hnu h1 h2 h3 𝕜 _ m
  borelize 𝕜
  let Kp : ∀ n, Subgroup (GL (Fin n) 𝕜) := fun n =>
    { carrier := {o | IsUnitaryGL o}
      one_mem' := (h1 𝕜 n).2.1
      mul_mem' := fun a b => ((h1 𝕜 n).2.2.1 _ a).2.2.2 _ b
      inv_mem' := fun a => ((h1 𝕜 n).2.2.1 _ a).2.2.1 }
  refine xi (μ := Measure.addHaar) (Kp := Kp) hmat hnu ⟨inferInstance, Module.finrank_pos, measure_singleton 0, h3 𝕜 _ inferInstance, ⟨2, by simp⟩, fun n => ?_,
    fun n => ⟨(h1 𝕜 n).1, fun κ hκ => ⟨((h1 𝕜 n).2.2.1 κ hκ).1, ((h1 𝕜 n).2.2.1 κ hκ).2.1⟩⟩, fun n => (h1 𝕜 n).2.2.2.1, fun n g => ?_, fun n σ g hg => ?_,
    fun n κ hκ => unitary_blockEmbedding_succ κ hκ⟩ m
  · obtain ⟨a, -, b, c⟩ := h2 𝕜 Measure.addHaar inferInstance n n
    exact ⟨a, b, c⟩
  · obtain ⟨x, x', a, b, c⟩ := car g
    exact ⟨x, a, x', b, c⟩
  · show g.val * g.valᴴ = 1
    rw [hg, conjTranspose_permMatrix, ← permMatrix_mul]
    simp

end GeneralLinearForms.Proofs₂.HarishChandraFunction_xiR
