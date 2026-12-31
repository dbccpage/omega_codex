import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.WhittakerFunctional
import Gln.AutomorphicForms.GeneralLinear.Proofs.SymmetricFunctions.IwasawaDecomposition
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Matrices.LongWeylElement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.BigCellVector
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.LocalZetaFunction GeneralLinearForms.ReductionTheory
open GeneralLinearForms.Proofs₂.LocalIwasawaDecomposition (uni_iff uni_mul uni_inv diagonalGL_map_mul diagonal_inv_mul_mul_diagonal_apply)
open GeneralLinearForms.Proofs₂.LongWeylElement (conj_apply longWeylElement_mul_self uni_one uni_conj invTranspose_invTranspose₉)

section pure
variable {R : Type} [CommRing R] {n : ℕ}

theorem diagonal_inv_eq_longestWeyl (t : Fin n → Rˣ) : (dg t)⁻¹ = dg t⁻¹ := Units.ext rfl

theorem diagonal_one_eq_one₃ : dg (1 : Fin n → Rˣ) = 1 := Units.ext (by simp [dg])

theorem unipotent_conj_diagonal₂ (t : Fin n → Rˣ) {y : GL (Fin n) R} (h : Uni y) : Uni (dg t * y * (dg t)⁻¹) := by
  have e : dg t * y * (dg t)⁻¹ = (dg t⁻¹)⁻¹ * y * dg t⁻¹ := by rw [← diagonal_inv_eq_longestWeyl, inv_inv]
  intro a b hab
  rw [e, diagonal_inv_mul_mul_diagonal_apply, h a b hab]
  split_ifs with e'
  · subst e'; simp
  · simp

theorem uniq {y y₁ y' y₁' : GL (Fin n) R} {t t₁ : Fin n → Rˣ} (hy : Uni y) (hy₁ : Uni y₁) (hy' : Uni y') (hy₁' : Uni y₁')
    (e : y * dg t * wl n * y' = y₁ * dg t₁ * wl n * y₁') : t = t₁ := by
  have hw : (wl n : GL (Fin n) R)⁻¹ = wl n := inv_eq_of_mul_eq_one_right longWeylElement_mul_self
  have e1 : (dg t₁)⁻¹ * (y₁⁻¹ * y) * dg t = wl n * (y₁' * y'⁻¹) * wl n := by
    have : y * dg t = y₁ * dg t₁ * wl n * y₁' * y'⁻¹ * (wl n)⁻¹ := by rw [← e]; group
    rw [mul_assoc, mul_assoc, this, hw]; group
  funext a
  have h1 := congrArg (fun X : GL (Fin n) R => X.val a a) e1
  rw [diagonal_inv_mul_mul_diagonal_apply, conj_apply, (uni_mul (uni_inv hy₁) hy) a a le_rfl, (uni_mul hy₁' (uni_inv hy')) _ _ le_rfl, if_pos rfl, if_pos rfl, mul_one] at h1
  have h2 : (t₁ a)⁻¹ * t a = 1 := Units.ext h1
  exact (inv_mul_eq_one.1 h2).symm

theorem longestWeyl_mul_diagonal_mul_longestWeyl (t : Fin n → Rˣ) : wl n * dg t * wl n = dg fun i => t (Fin.rev i) := by
  ext a b
  rw [conj_apply]
  simp only [dg, diagonal_apply]
  by_cases h : a = b
  · subst h; simp
  · rw [if_neg h, if_neg fun e => h (Fin.rev_injective e)]
end pure

end GeneralLinearForms.Proofs₂.BigCellVector
