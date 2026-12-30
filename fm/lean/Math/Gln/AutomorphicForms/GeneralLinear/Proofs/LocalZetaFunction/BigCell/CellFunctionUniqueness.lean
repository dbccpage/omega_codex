import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.BigCell.LongestWeylElement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.BigCellVector
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.LocalZetaFunction GeneralLinearForms.ReductionTheory
open GeneralLinearForms.Proofs₂.LocalIwasawaDecomposition (uni_iff uni_mul uni_inv diagonalGL_map_mul diagonal_inv_mul_mul_diagonal_apply)
open GeneralLinearForms.Proofs₂.LongWeylElement (conj_apply longWeylElement_mul_self uni_one uni_conj invTranspose_invTranspose₉)

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

def mm (χ : ℕ → (v.adicCompletion k)ˣ → ℂ) (t : Fin n → (v.adicCompletion k)ˣ) : ℂ :=
  ∏ i : Fin n, χ i (t i) * ((‖(t i : v.adicCompletion k)‖ ^ (((n : ℝ) - 1) / 2 - i.val) : ℝ) : ℂ)

theorem torusCharacter_mul₃ {χ : ℕ → (v.adicCompletion k)ˣ → ℂ} (h : ChM v χ) (t t' : Fin n → (v.adicCompletion k)ˣ) : mm χ (t * t') = mm χ t * mm χ t' := by
  unfold mm
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.mul_apply, h.1, Units.val_mul, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  push_cast; ring

theorem chi_one {χ : ℕ → (v.adicCompletion k)ˣ → ℂ} (h : ChM v χ) (i : ℕ) : χ i 1 = 1 := by
  have := h.1 i 1 1
  rw [mul_one] at this
  exact (mul_eq_left₀ (h.2 i 1)).1 this.symm

theorem torusCharacter_eq_one_of_units {χ : ℕ → (v.adicCompletion k)ˣ → ℂ} {t : Fin n → (v.adicCompletion k)ˣ} (h1 : ∀ i : Fin n, χ i (t i) = 1)
    (h2 : ∀ i, ‖(t i : v.adicCompletion k)‖ = 1) : mm χ t = 1 := by
  unfold mm
  exact Finset.prod_eq_one fun i _ => by rw [h1, h2]; simp

theorem inc_left {U : Set (GL (Fin n) (v.adicCompletion k))} {g y : GL (Fin n) (v.adicCompletion k)} (t : Fin n → (v.adicCompletion k)ˣ)
    (hy : Uni y) (h : InC v U g) : InC v U (y * dg t * g) := by
  obtain ⟨y₂, t₂, y', hy', hy₂, rfl⟩ := h
  exact ⟨y * (dg t * y₂ * (dg t)⁻¹), t * t₂, y', hy', uni_mul hy (unipotent_conj_diagonal₂ t hy₂), by rw [diagonalGL_map_mul]; group⟩

theorem inc_iff {U : Set (GL (Fin n) (v.adicCompletion k))} {g y : GL (Fin n) (v.adicCompletion k)} (t : Fin n → (v.adicCompletion k)ˣ)
    (hy : Uni y) : InC v U (y * dg t * g) ↔ InC v U g := by
  refine ⟨fun h => ?_, inc_left t hy⟩
  have := inc_left t⁻¹ (unipotent_conj_diagonal₂ t⁻¹ (uni_inv hy)) h
  have e : dg t⁻¹ * y⁻¹ * (dg t⁻¹)⁻¹ * dg t⁻¹ * (y * dg t * g) = g := by rw [← diagonal_inv_eq_longestWeyl]; group
  rwa [e] at this

def BigCellFunction₂ (χ : ℕ → (v.adicCompletion k)ˣ → ℂ) (U : Set (GL (Fin n) (v.adicCompletion k))) (g : GL (Fin n) (v.adicCompletion k)) : ℂ :=
  if h : InC v U g then mm χ h.choose_spec.choose else 0

theorem FF_bigCell_eq_mm (χ : ℕ → (v.adicCompletion k)ˣ → ℂ) {U : Set (GL (Fin n) (v.adicCompletion k))} (hU : ∀ y ∈ U, Uni y)
    {y y' : GL (Fin n) (v.adicCompletion k)} (t : Fin n → (v.adicCompletion k)ˣ) (hy : Uni y) (hy' : y' ∈ U) :
    BigCellFunction₂ χ U (y * dg t * wl n * y') = mm χ t := by
  have h : InC v U (y * dg t * wl n * y') := ⟨y, t, y', hy', hy, rfl⟩
  unfold BigCellFunction₂
  rw [dif_pos h]
  obtain ⟨z, hz, hu, e⟩ := h.choose_spec.choose_spec
  exact congrArg (mm χ) (uniq hy hu (hU _ hy') (hU _ hz) e).symm

theorem Ind_FF {χ : ℕ → (v.adicCompletion k)ˣ → ℂ} (h : ChM v χ) {U : Set (GL (Fin n) (v.adicCompletion k))} (hU : ∀ y ∈ U, Uni y) : Ind χ (BigCellFunction₂ χ U) := by
  intro y t g hy
  show _ = mm χ t * _
  by_cases hg : InC v U g
  · obtain ⟨y₂, t₂, y', hy', hy₂, rfl⟩ := hg
    have e : y * dg t * (y₂ * dg t₂ * wl n * y') = y * (dg t * y₂ * (dg t)⁻¹) * dg (t * t₂) * wl n * y' := by rw [diagonalGL_map_mul]; group
    rw [e, FF_bigCell_eq_mm χ hU _ (uni_mul hy (unipotent_conj_diagonal₂ t hy₂)) hy', FF_bigCell_eq_mm χ hU _ hy₂ hy', torusCharacter_mul₃ h]
  · have h1 : BigCellFunction₂ χ U g = 0 := dif_neg hg
    have h2 : BigCellFunction₂ χ U (y * dg t * g) = 0 := dif_neg fun h' => hg ((inc_iff t hy).1 h')
    rw [h1, h2, mul_zero]

theorem cellFunction_apply_bigCell {χ : ℕ → (v.adicCompletion k)ˣ → ℂ} {U : Subgroup (GL (Fin n) (v.adicCompletion k))} {F : GL (Fin n) (v.adicCompletion k) → ℂ} (h : OpenCellSection v χ U F)
    {y y' : GL (Fin n) (v.adicCompletion k)} (t : Fin n → (v.adicCompletion k)ˣ) (hy : Uni y) (hy' : y' ∈ U) : F (y * dg t * wl n * y') = mm χ t := by
  rw [mul_assoc, h.ind y t _ hy, h.one y' hy', mul_one]; rfl

theorem cellFunction_unique {χ : ℕ → (v.adicCompletion k)ˣ → ℂ} {U : Subgroup (GL (Fin n) (v.adicCompletion k))} {F F' : GL (Fin n) (v.adicCompletion k) → ℂ}
    (h : OpenCellSection v χ U F) (h' : OpenCellSection v χ U F') : F = F' := by
  funext g
  by_cases hg : InC v (U : Set (GL (Fin n) (v.adicCompletion k))) g
  · obtain ⟨y, t, y', hy', hy, rfl⟩ := hg
    rw [cellFunction_apply_bigCell h t hy hy', cellFunction_apply_bigCell h' t hy hy']
  · rw [by_contra fun e => hg (h.sup g e), by_contra fun e => hg (h'.sup g e)]

end GeneralLinearForms.Proofs₂.BigCellVector
