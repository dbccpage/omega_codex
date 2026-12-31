import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.LatticeTransfer.LiftExistence
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.LatticeTransfer.MatrixMap
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DoubleDifferences.Defs
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis Fx)
theorem torsion_basis_matrix_sub_one_apply {l : ℕ} [Fact l.Prime] {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (T : PicardTorsionBasis l Ω F) (φ : Pic Ω F →+ Pic Ω F)
    (w : Fin T.w → ℚ_[l]) : T.b ((mq T φ - 1) w) = φ (T.b w) - T.b w := by
  rw [LinearMap.sub_apply, Module.End.one_apply, map_sub, torsionBasisMatrixStatement_holds l Ω F T φ]
theorem mem_sameDiscClasses_of_doubleDifferenceSpan {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)
    (T : PicardTorsionBasis l Ω F) (τ : Au l → ConstantPreservingAut₃ Ω F) (k : FinitePadicSubfield l)
    (h : ∀ σ σ' x, IsIsometryFixingField k σ' → Pic.push (τ σ') x - x ∈ M.SameComponentClasses ∧ (IsInertiaElement₄ k σ → x ∈ M.SameComponentClasses → Pic.push (τ σ) x - x ∈ M.SameDiscClasses)) :
    ∀ u ∈ DoubleDifferenceSpan T τ k, T.b u ∈ M.SameDiscClasses := by
  intro u hu
  suffices H : ∀ c : ℚ_[l], T.b (c • u) ∈ M.SameDiscClasses by simpa using H 1
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨σ, σ', v, hσ, hσ', rfl⟩ := hx
    intro c
    rw [← LinearMap.map_smul, ← LinearMap.map_smul, torsion_basis_matrix_sub_one_apply, torsion_basis_matrix_sub_one_apply]
    exact (h σ σ' _ hσ').2 hσ (h σ σ' (T.b (c • v)) hσ').1
  | zero => intro c; simp [M.SameDiscClasses.zero_mem]
  | add x y _ _ h1 h2 => intro c; rw [smul_add, map_add]; exact M.SameDiscClasses.add_mem (h1 c) (h2 c)
  | smul d x _ h1 => intro c; rw [smul_smul]; exact h1 (c * d)
set_option synthInstance.maxHeartbeats 400000 in
theorem latticeTransferPointsMem_of_Sp (hSp : DoubleDifferenceSpanStatement) : LatticeTransferPointsMem := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X k₀ T φ θ ζ ζ' g hG hS hR ι hι F' _ _ M' τ' r' S' X' T' φ' N n g' ψ hG' hN hR' hne hdis hcomm hsup hψ hLa
  obtain ⟨k', -, -, hM9, hle⟩ := hSp l f r k ρ R Ω κ F B P b a ε E Y M τ S X k₀ T φ θ ζ ζ' g hG hS hR ι hι F' M' τ' r' S' X' T' φ' N n g' ψ hG' hN hR' hne hdis hcomm hsup hψ hLa
  exact fun v hv => mem_sameDiscClasses_of_doubleDifferenceSpan M' T' τ' k' hM9 v (hle hv)
end PadicSections.G.LocalCurveModels
