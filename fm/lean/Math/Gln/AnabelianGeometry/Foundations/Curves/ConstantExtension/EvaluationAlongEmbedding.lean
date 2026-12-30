import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.PicardTorsion
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.FunctionField03
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusUniqueness.LinearDisjointness

namespace PadicSections.G.LtL_X1_C2a

open TensorProduct

variable {κ F K L : Type} [Field κ] [Field F] [Field K] [Field L] [Algebra κ F] [Algebra κ K]
  [Algebra K L] [Algebra F L]

noncomputable def ev : MonoidAlgebra K F →ₐ[K] L :=
  MonoidAlgebra.lift K L F (algebraMap F L : F →+* L).toMonoidHom

noncomputable def cst (ι : F →ₐ[κ] K) : MonoidAlgebra K F →ₐ[K] K :=
  MonoidAlgebra.lift K K F (ι : F →+* K).toMonoidHom

theorem ev_single (z : F) (b : K) :
    ev (L := L) (MonoidAlgebra.single z b) = algebraMap K L b * algebraMap F L z := by
  simp [ev, MonoidAlgebra.lift_single, Algebra.smul_def]

theorem cst_single (ι : F →ₐ[κ] K) (z : F) (b : K) : cst ι (MonoidAlgebra.single z b) = b * ι z := by
  simp [cst, MonoidAlgebra.lift_single]

theorem ev_span (y : L) (hy : y ∈ Submodule.span K (Set.range (algebraMap F L))) :
    ∃ p : MonoidAlgebra K F, ev p = y := by
  induction hy using Submodule.span_induction with
  | mem x h =>
    obtain ⟨z, rfl⟩ := h
    exact ⟨MonoidAlgebra.single z 1, by rw [ev_single, map_one, one_mul]⟩
  | zero => exact ⟨0, map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, rfl⟩ := hy
    exact ⟨p + q, map_add _ _ _⟩
  | smul c x _ hx =>
    obtain ⟨p, rfl⟩ := hx
    exact ⟨c • p, map_smul _ _ _⟩

theorem cst_of_ev (hE : PadicSections.V.IsConstantFieldExtension κ F K L)
    (hc : ∀ c, algebraMap F L (algebraMap κ F c) = algebraMap K L (algebraMap κ K c))
    (ι : F →ₐ[κ] K) (p : MonoidAlgebra K F) (hp : ev (L := L) p = 0) : cst ι p = 0 := by
  classical
  let _ : Algebra κ L := ((algebraMap K L).comp (algebraMap κ K)).toAlgebra
  have : IsScalarTower κ K L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower κ F L := IsScalarTower.of_algebraMap_eq (fun c => (hc c).symm)
  let φ : F →ₐ[κ] L := IsScalarTower.toAlgHom κ F L
  let μ : K ⊗[κ] F →ₐ[K] L := Algebra.TensorProduct.lift (Algebra.ofId K L) φ (fun _ _ => Commute.all _ _)
  have hμ : Function.Injective μ := PadicSections.G.LinearDisjointnessClosedField.phi_inj φ (fun m v hv => PadicSections.G.ConstantExtensionFunctionField₂.linearIndependent_constantFieldExtension hE v hv)
  let ε : K ⊗[κ] F →ₐ[K] K := Algebra.TensorProduct.lift (AlgHom.id K K) ι (fun _ _ => Commute.all _ _)
  let π : MonoidAlgebra K F →ₗ[K] K ⊗[κ] F :=
    (Finsupp.linearCombination K (fun z : F => (1 : K) ⊗ₜ[κ] z)) ∘ₗ (MonoidAlgebra.coeffLinearEquiv K).toLinearMap
  have h1 : ∀ q : MonoidAlgebra K F, ev q = μ (π q) ∧ cst ι q = ε (π q) := by
    intro q
    induction q using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha.1, ha.2, hb.1, hb.2, and_self]
    | single z b =>
      have hs : π (MonoidAlgebra.single z b) = b ⊗ₜ[κ] z := by
        simp [π, Finsupp.linearCombination_single, TensorProduct.smul_tmul']
      refine ⟨?_, ?_⟩
      · rw [ev_single, hs]
        simp [μ, φ, Algebra.TensorProduct.lift_tmul]
      · rw [cst_single, hs]
        simp [ε, Algebra.TensorProduct.lift_tmul]
  have h2 : π p = 0 := hμ (by rw [← (h1 p).1, hp, map_zero])
  rw [(h1 p).2, h2, map_zero]

end PadicSections.G.LtL_X1_C2a
