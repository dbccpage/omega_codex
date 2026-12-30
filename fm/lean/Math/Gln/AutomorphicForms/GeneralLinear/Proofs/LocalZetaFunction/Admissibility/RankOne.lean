import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.EisensteinFactorization
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.ModuliAndShifts

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankOneAdmissibility
open GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions

open GeneralLinearForms.WhittakerRays GeneralLinearForms.GodementJacquet

section cos
variable {H : Type} [Group H] (K : Subgroup H) (f : H → ℂ) (hf : ∀ x, ∀ κ ∈ K, f (x * κ) = f x)
include hf
theorem f_out (x : H) : f ((x : H ⧸ K).out) = f x := by
  obtain ⟨κ, hκ⟩ := QuotientGroup.mk_out_eq_mul K x
  rw [hκ, hf x κ κ.2]
theorem sum_one (z : H) (hz : ∀ x, z * x = x * z) : ∑ᶠ h ∈ MulAction.orbit K (z : H ⧸ K), f h.out = f z := by
  have : MulAction.orbit K (z : H ⧸ K) = {(z : H ⧸ K)} := by
    ext h
    constructor
    · rintro ⟨κ, rfl⟩
      show ((((κ : H) * z : H)) : H ⧸ K) = (z : H ⧸ K)
      rw [← hz, QuotientGroup.eq]; simp
    · rintro rfl; exact MulAction.mem_orbit_self _
  rw [this, finsum_mem_singleton, f_out K f hf]
end cos

section mats
open GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries Matrix
variable {R : Type} [CommRing R] {n : ℕ}
theorem scalar_mul_comm_GL (t : Rˣ) (g : GL (Fin n) R) : blockScalarDiagonal n t * g = g * blockScalarDiagonal n t := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  show ((diagonal fun c : Fin n => if c.val < n then (t : R) else 1) * g.val) a b = (g.val * diagonal fun c : Fin n => if c.val < n then (t : R) else 1) a b
  rw [mul_diagonal, diagonal_mul, if_pos a.isLt, if_pos b.isLt, mul_comm]
end mats

section more
open Matrix
variable {R : Type} [CommRing R] {n : ℕ}
theorem partialScalar_zero₅ (t : Rˣ) : (blockScalarDiagonal 0 t : GL (Fin n) R) = 1 := by
  refine Units.ext ?_
  show (diagonal fun c : Fin n => if c.val < 0 then (t : R) else 1) = 1
  rw [← diagonal_one]; congr 1
end more

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → NumberFieldPlaces.St_q1 → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → GodementJacquet.ZetaIntegrandIntegrable → St_mod → ModulusWithGivenComponent → LevelIffLocalLevel → ConstOneHasParameterOne := by
  intro _ _ _ _ _ _ _ _ _ _ k _ _ _ c S
  refine ⟨⟨0, continuous_const, 1, fun g => by simp [constOneGLOne]⟩, fun _ _ _ => rfl, fun z => ⟨1, fun g => by simp [constOneGLOne]⟩, ⟨1, ⟨by simp, fun v => by simp, fun v _ => by simp⟩, fun _ _ _ => rfl⟩, fun u _ => ⟨⟨rfl, fun _ _ _ => rfl, fun ϖ _ i hi g => ?_⟩, by simp⟩, ?_⟩
  · unfold hecke
    have h1 : ∀ z : GL (Fin 1) (u.adicCompletion k), (∀ x, z * x = x * z) → ∑ᶠ h ∈ MulAction.orbit (KO u 1) (z : _ ⧸ KO u 1), constOneGLOne (g * finitePlaceEmbedding u h.out) = 1 := fun z hz =>
      sum_one (KO u 1) (fun _ => (1 : ℂ)) (fun _ _ _ => rfl) z hz
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hi with rfl | rfl
    · rw [partialScalar_zero₅, h1 1 (fun x => by simp)]; simp [constOneGLOne, Multiset.esymm]
    · have e1 : ({1} : Multiset ℂ).esymm 1 = 1 := by simp [Multiset.esymm, Multiset.powersetCard_one]
      rw [h1 _ (scalar_mul_comm_GL ϖ), e1]; simp [constOneGLOne]
  · show (1 : ℂ) ≠ 0
    exact one_ne_zero

end GeneralLinearForms.Proofs₂.RankOneAdmissibility
