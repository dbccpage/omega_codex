import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.WhittakerFunctional
import Gln.AutomorphicForms.GeneralLinear.Proofs.SymmetricFunctions.IwasawaDecomposition
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Matrices.LongWeylElement
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.SupportCutting.SquareZeroUnipotents

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TranslatesOfBigCell
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.LocalZetaFunction GeneralLinearForms.WhittakerRays
open GeneralLinearForms.Proofs₂.LocalIwasawaDecomposition (uni_mul uni_inv diagonalGL_map_mul diagonal_inv_mul_mul_diagonal_apply)
open GeneralLinearForms.Proofs₂.LongWeylElement (conj_apply longWeylElement_mul_self uni_one)

section pure
variable {R : Type} [CommRing R] {n : ℕ}

theorem diagonal_inv_eq_diagonal_inv (t : Fin n → Rˣ) : (dg t)⁻¹ = dg t⁻¹ := Units.ext rfl

def cj (s : Fin n → Rˣ) (y : GL (Fin n) R) : GL (Fin n) R := (dg s)⁻¹ * y * dg s

theorem torusConj_apply (s : Fin n → Rˣ) (y : GL (Fin n) R) (a b) : (cj s y).val a b = ((s a)⁻¹ * s b : Rˣ) * y.val a b := diagonal_inv_mul_mul_diagonal_apply s s y a b

theorem torusConj_unipotent (s : Fin n → Rˣ) {y : GL (Fin n) R} (h : Uni y) : Uni (cj s y) := by
  intro a b hab
  rw [torusConj_apply, h a b hab]
  split_ifs with e
  · subst e; simp
  · simp

theorem torusConj_inv_torusConj (s : Fin n → Rˣ) (y : GL (Fin n) R) : cj s⁻¹ (cj s y) = y := by
  unfold cj; rw [← diagonal_inv_eq_diagonal_inv]; group

theorem longestElement_mul_diagonal (t : Fin n → Rˣ) : wl n * dg t = dg (fun i => t (Fin.rev i)) * wl n := by
  have : wl n * dg t * wl n = dg fun i => t (Fin.rev i) := by
    ext a b
    rw [conj_apply]
    simp only [dg, diagonal_apply]
    by_cases h : a = b
    · subst h; simp
    · rw [if_neg h, if_neg fun e => h (Fin.rev_injective e)]
  rw [← this, mul_assoc, longWeylElement_mul_self, mul_one]

theorem cell_u {u y y' : GL (Fin n) R} {t : Fin n → Rˣ} (hu : Uni u) (hy : Uni y) (hy' : Uni y') (e : wl n * u = y * dg t * wl n * y') : u = y' := by
  have e1 : wl n * (u * y'⁻¹) * wl n = y * dg t := by
    have : wl n * (u * y'⁻¹) * wl n = (wl n * u) * y'⁻¹ * wl n := by group
    rw [this, e, mul_inv_cancel_right, mul_assoc, longWeylElement_mul_self, mul_one]
  have hz := uni_mul hu (uni_inv hy')
  have : u * y'⁻¹ = 1 := by
    ext c d
    rcases le_or_gt d c with h | h
    · rw [hz c d h]; simp [one_apply]
    · have h1 := congrArg (fun X : GL (Fin n) R => X.val (Fin.rev c) (Fin.rev d)) e1
      simp only [conj_apply, Fin.rev_rev] at h1
      rw [h1, Units.val_mul]
      show (y.val * diagonal (fun i => (t i : R)) : Matrix (Fin n) (Fin n) R) _ _ = _
      rw [mul_diagonal, hy _ _ (Fin.rev_le_rev.2 h.le), if_neg (fun e => h.ne (Fin.rev_injective e)), zero_mul]
      simp [one_apply, h.ne]
  exact mul_inv_eq_one.1 this

theorem longestWeyl_mul_mul_diagonal (s : Fin n → Rˣ) (u : GL (Fin n) R) : wl n * u * dg s = 1 * dg (fun i => s (Fin.rev i)) * (wl n * cj s u) := by
  rw [one_mul, ← mul_assoc, ← longestElement_mul_diagonal]; unfold cj; group
end pure

section cosets
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

theorem cosets (U₁ U₂ : Subgroup H) (hc : IsCompact (U₁ : Set H)) {O : Set H} (hO : IsOpen O) (h1 : (1 : H) ∈ O) (hs : ∀ y ∈ U₁, y ∈ O → y ∈ U₂) :
    ∃ (ι : Type) (_ : Fintype ι) (r : ι → H), (∀ q, r q ∈ U₁) ∧ ∀ y ∈ U₁, ∃ q₀, ∀ q, y * r q ∈ U₂ ↔ q = q₀ := by
  have : CompactSpace U₁ := isCompact_iff_compactSpace.1 hc
  have ho : IsOpen ((U₂.subgroupOf U₁ : Subgroup U₁) : Set U₁) := by
    refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
    refine Filter.mem_of_superset ((hO.preimage continuous_subtype_val).mem_nhds h1) fun y hy => ?_
    exact Subgroup.mem_subgroupOf.2 (hs y.1 y.2 hy)
  have hf : Finite (U₁ ⧸ U₂.subgroupOf U₁) := Subgroup.quotient_finite_of_isOpen _ ho
  refine ⟨U₁ ⧸ U₂.subgroupOf U₁, Fintype.ofFinite _, fun q => (q.out : U₁).1, fun q => (q.out : U₁).2, fun y hy => ⟨((⟨y, hy⟩ : U₁)⁻¹ : U₁), fun q => ?_⟩⟩
  have := @QuotientGroup.eq U₁ _ (U₂.subgroupOf U₁) (⟨y, hy⟩ : U₁)⁻¹ q.out
  rw [QuotientGroup.out_eq', inv_inv, Subgroup.mem_subgroupOf] at this
  exact this.symm.trans eq_comm
end cosets
end GeneralLinearForms.Proofs₂.TranslatesOfBigCell
