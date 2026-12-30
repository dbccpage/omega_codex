import Gln.AutomorphicForms.GeneralLinear.Proofs.IwahoriForms.Eigenfunctionals.InnerProductFunctional
import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.TriangularCharacterEigenvectors

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical Topology ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.RamifiedEigenfunctionalExtension
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ClassAdmissibility GeneralLinearForms.LocalZetaFunction GeneralLinearForms.IwahoriForms GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.Proofs₂.EigenfunctionalExtension

section
variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

def IwU (v : Pl k) (n : ℕ) : Set (GL (Fin n) (v.adicCompletion k)) := {κ | κ ∈ KO v n ∧ Uni κ}

def IsDeepLowerUnipotentInvariant (t : v.adicCompletion k) {ψ₀ : G k n → ℂ} (x : spn {v} ψ₀) : Prop :=
  ∀ l ∈ KO v n, Uni (transposeInverse₃ l) → (∀ a b : Fin n, b < a → ‖l.val a b‖ ≤ ‖t‖) → ∀ g, x.1 (g * finitePlaceEmbedding v l) = x.1 g

theorem isDeepLowerUnipotentInvariant_dominant_diagonal (C : AdelicGLComponentProperties k n) (hm : MatApi (v.adicCompletion k) n) {t0 : v.adicCompletion k} {ψ₀ : G k n → ℂ} (t : Fin n → (v.adicCompletion k)ˣ) (ht : ∀ a b : Fin n, b < a → rtH a b t ≤ 1)
    {x : spn {v} ψ₀} (hx : IsDeepLowerUnipotentInvariant t0 x) : IsDeepLowerUnipotentInvariant t0 (rho C ψ₀ (dgH t) x) := by
  intro l l1 l2 l3 g
  obtain ⟨c1, c2, c3, _⟩ := conj_lower_unipotent_contracts C hm t le_rfl ht l1 l2
  have := hx _ c1 c2 (fun a b hab => ((c3 a b hab).trans (by rw [one_mul])).trans (l3 a b hab)) (g * finitePlaceEmbedding v (dg t))
  rw [rho_apply, rho_apply, diagonalHom_apply₂, ← this, mul_assoc, mul_assoc, ← map_mul, ← map_mul]
  group

theorem exists_isDeepLowerUnipotentInvariant_diagonal_pow (C : AdelicGLComponentProperties k n) (hm : MatApi (v.adicCompletion k) n) {t1 : v.adicCompletion k} {ψ₀ : G k n → ℂ} (t : Fin n → (v.adicCompletion k)ˣ) {r : ℝ} (r0 : 0 ≤ r) (hr : r < 1)
    (ht : ∀ a b : Fin n, b < a → rtH a b t ≤ r) (x : spn {v} ψ₀) {t0 : v.adicCompletion k} (h0 : t0 ≠ 0) (hl : HasLevelAlong v (finitePlaceEmbedding v) t0 x.1) : ∃ J : ℕ, IsDeepLowerUnipotentInvariant t1 (rho C ψ₀ (dgH t ^ J) x) := by
  obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 h0) hr
  refine ⟨J, fun l l1 l2 _ g => ?_⟩
  have ht' : ∀ a b : Fin n, b < a → rtH a b (t ^ J) ≤ r ^ J := fun a b hab => by
    rw [map_pow]; exact pow_le_pow_left₀ (by rw [rootNormHom_apply]; exact norm_nonneg _) (ht a b hab) J
  have := hl _ (diagonal_conj_lowerUnipotent_mem_congruenceSubgroup C hm (t ^ J) (pow_le_one₀ r0 hr.le) ht' l1 l2 hJ.le (pow_nonneg r0 J)) (g * finitePlaceEmbedding v (dg (t ^ J)))
  rw [← map_pow, rho_apply, rho_apply, diagonalHom_apply₂, ← this, mul_assoc, mul_assoc, ← map_mul, ← map_mul]
  group

theorem isDeepLowerUnipotentInvariant_of_iwahoriEquivariant (hm : MatApi (v.adicCompletion k) n) {t : v.adicCompletion k} {ξ : ℕ → (v.adicCompletion k)ˣ →* ℂˣ} {ψ₀ : G k n → ℂ} {x : spn {v} ψ₀} (h : IwX v t ξ x.1) : IsDeepLowerUnipotentInvariant t x := fun l l1 l2 l3 g => by
  have := h l l1 (fun _ => 1) (fun a => by rw [low_val hm l2 a a le_rfl]; simp) l3 g
  simpa using this

theorem apply_mul_iwahoriUnipotent_of_iwahoriEquivariant {t : v.adicCompletion k} {ξ : ℕ → (v.adicCompletion k)ˣ →* ℂˣ} {φ : G k n → ℂ} (h : IwX v t ξ φ) {κ : GL (Fin n) (v.adicCompletion k)} (hκ : κ ∈ IwU v n) (g : G k n) :
    φ (g * finitePlaceEmbedding v κ) = φ g := by
  have := h κ hκ.1 (fun _ => 1) (fun a => by rw [hκ.2 a a le_rfl]; simp) (fun a b hab => by rw [hκ.2 a b hab.le, if_neg hab.ne']; simp) g
  simpa using this

theorem eventually_conj_diagonal_pow_mem_iwahoriUnipotent (C : AdelicGLComponentProperties k n) (hm : MatApi (v.adicCompletion k) n) (t : Fin n → (v.adicCompletion k)ˣ) {r : ℝ} (r0 : 0 ≤ r) (hr : r < 1) (ht : ∀ a b : Fin n, b < a → rtH a b t ≤ r)
    {y : GL (Fin n) (v.adicCompletion k)} (hy : Uni y) : ∀ᶠ j : ℕ in atTop, dgH t ^ j * y * (dgH t ^ j)⁻¹ ∈ IwU v n := by
  filter_upwards [up_ev C hm t r0 hr ht hy] with j h1
  refine ⟨h1.1, fun a b hab => ?_⟩
  rw [← map_pow, diagonalHom_apply₂, diagonal_conj_entry_eq, hy a b hab]
  by_cases e : a = b
  · subst e; simp
  · simp [e]

theorem apply_mul_diagonal_unit_eq_prod_char_mul (C : AdelicGLComponentProperties k n) {t : v.adicCompletion k} {ξ : ℕ → (v.adicCompletion k)ˣ →* ℂˣ} {φ : G k n → ℂ} (h : IwX v t ξ φ) (d : Fin n → (v.adicCompletion k)ˣ)
    (hd : ∀ i, ‖(d i : v.adicCompletion k)‖ = 1) (g : G k n) : φ (g * finitePlaceEmbedding v (dg d)) = ((∏ a : Fin n, ξ a (d a) : ℂˣ) : ℂ) * φ g :=
  h (dg d) (diagonal_mem_iwahoriSet_of_norm_eq_one C d hd).1 d (fun a => by show (diagonal fun i => (d i : v.adicCompletion k)) a a = _; rw [diagonal_apply_eq])
    (fun a b hab => by
      show ‖(diagonal fun i => (d i : v.adicCompletion k)) a b‖ ≤ _
      rw [diagonal_apply_ne _ hab.ne']; simp) g

theorem chi_norm {t : v.adicCompletion k} {ξ : ℕ → (v.adicCompletion k)ˣ →* ℂˣ} (hD : IsUnitaryCharactersOfLevel v t ξ) (d : Fin n → (v.adicCompletion k)ˣ)
    (hd : ∀ i, ‖(d i : v.adicCompletion k)‖ = 1) : ‖((∏ a : Fin n, ξ a (d a) : ℂˣ) : ℂ)‖ = 1 := by
  rw [Units.coe_prod, norm_prod]
  exact Finset.prod_eq_one fun a _ => hD.2.2.2 a (d a) (hd a)
end

variable {k : Type} [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] {v : Pl k}

theorem innerFunctional_iwahoriUnipotent_invariant (hclsp : LocalZetaFunction.ClassClosedUnderSpan) (hipT : ClassAdmissibility.ClassInnerProductProperties) {f : Form k} {ψ₀ ζ : G k f.n → ℂ} (h0 : InCuspidalClass f ψ₀) (hζ : InCuspidalClass f ζ) {t : v.adicCompletion k} {ξ : ℕ → (v.adicCompletion k)ˣ →* ℂˣ} (hiw : IwX v t ξ ζ)
    (C : AdelicGLComponentProperties k f.n) : ∀ κ ∈ IwU v f.n, ∀ x : spn {v} ψ₀, lam hclsp hipT h0 hζ (rho C ψ₀ κ x) = lam hclsp hipT h0 hζ x := by
  intro κ hκ x
  by_cases e : x = 0
  · rw [e, map_zero]
  · have e' : x.1 ≠ 0 := fun h => e (Subtype.ext h)
    have := (hipT k f x.1 ζ (hclsp k f ψ₀ x.1 {v} h0 x.2 e') hζ).2.1 (finitePlaceEmbedding v κ)
    show ip (fun g => x.1 (g * finitePlaceEmbedding v κ)) ζ = ip x.1 ζ
    rw [this]; congr 1; funext g
    have := apply_mul_iwahoriUnipotent_of_iwahoriEquivariant hiw hκ (g * (finitePlaceEmbedding v κ)⁻¹)
    rw [← this]; simp

theorem innerFunctional_diagonal_unit_eq_prod_char_mul (hclsp : LocalZetaFunction.ClassClosedUnderSpan) (hipT : ClassAdmissibility.ClassInnerProductProperties) {f : Form k} {ψ₀ ζ : G k f.n → ℂ} (h0 : InCuspidalClass f ψ₀) (hζ : InCuspidalClass f ζ) {t : v.adicCompletion k} {ξ : ℕ → (v.adicCompletion k)ˣ →* ℂˣ} (hD : IsUnitaryCharactersOfLevel v t ξ) (hiw : IwX v t ξ ζ)
    (C : AdelicGLComponentProperties k f.n) (d : Fin f.n → (v.adicCompletion k)ˣ) (hd : ∀ i, ‖(d i : v.adicCompletion k)‖ = 1) (x : spn {v} ψ₀) :
    lam hclsp hipT h0 hζ (rho C ψ₀ (dgH d) x) = ((∏ a : Fin f.n, ξ a (d a) : ℂˣ) : ℂ) * lam hclsp hipT h0 hζ x := by
  by_cases e : x = 0
  · rw [e, map_zero, map_zero, mul_zero]
  · have e' : x.1 ≠ 0 := fun h => e (Subtype.ext h)
    have := (hipT k f x.1 ζ (hclsp k f ψ₀ x.1 {v} h0 x.2 e') hζ).2.1 (finitePlaceEmbedding v (dg d))
    show ip (fun g => x.1 (g * finitePlaceEmbedding v (dg d))) ζ = _ * ip x.1 ζ
    rw [this]
    set χ : ℂ := ((∏ a : Fin f.n, ξ a (d a) : ℂˣ) : ℂ) with hχ
    have n1 : ‖χ‖ = 1 := chi_norm hD d hd
    have cc : χ * conj χ = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, n1]; simp
    have ez : ∀ g, ζ (g * (finitePlaceEmbedding v (dg d))⁻¹) = conj χ * ζ g := fun g => by
      have := apply_mul_diagonal_unit_eq_prod_char_mul C hiw d hd (g * (finitePlaceEmbedding v (dg d))⁻¹)
      rw [inv_mul_cancel_right] at this
      rw [this, ← mul_assoc, mul_comm (conj χ), cc, one_mul]
    show ∫ g, x.1 g * conj (ζ (g * (finitePlaceEmbedding v (dg d))⁻¹)) ∂mu0 k f.n = χ * ∫ g, x.1 g * conj (ζ g) ∂mu0 k f.n
    rw [← integral_const_mul]
    congr 1; funext g
    rw [ez, map_mul, Complex.conj_conj]; ring

end GeneralLinearForms.Proofs₂.RamifiedEigenfunctionalExtension
