import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.EisensteinSeries
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.LocalEmbeddings.RealHeight
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.CapelliEigenvalues.PlaceEmbedding

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.ApproximationLogarithmicHeight
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.GodementJacquet.GlobalEmbeddingRealPlace (emb_apply emb_inv_apply norm_le_ent one_ent_le)

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {n : ℕ}

lemma s_bd (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (τ : k →+* ℂ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ t : ℝ, ‖A.s τ t‖ ≤ c * ‖t‖ := by
  have hc : Continuous (A.s τ : ℝ → EE k) :=
    A.conti.comp (by convert continuous_single (A := fun _ : (k →+* ℂ) => ℝ) τ)
  let f : ℝ →+ EE k := { toFun := A.s τ, map_zero' := map_zero _, map_add' := map_add _ }
  let L := f.toRealLinearMap hc
  exact ⟨‖L‖, norm_nonneg _, fun t => L.le_opNorm t⟩

lemma exists_norm_realEmbed_le_mul (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (τ : k →+* ℂ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ (x : GL (Fin n) ℝ) (C : ℝ), 1 ≤ C → HasEntriesBoundedBy C x →
    nm (A.infinitePlaceEmbedding₃ τ x : GL (Fin n) (EE k)) ≤ c * C := by
  obtain ⟨c, hc0, hc⟩ := s_bd A τ
  have ent : ∀ (t C : ℝ), 1 ≤ C → ‖t‖ ≤ C → ∀ a b : Fin n,
      ‖(1 : Matrix (Fin n) (Fin n) (EE k)) a b + A.s τ (t - (1 : Matrix (Fin n) (Fin n) ℝ) a b)‖ ≤ (1 + 2 * c) * C := by
    intro t C hC ht a b
    have h1 := one_ent_le (n := n) (EE k) a b
    have h2 := one_ent_le (n := n) ℝ a b
    have h3 := hc (t - (1 : Matrix (Fin n) (Fin n) ℝ) a b)
    have h4 := norm_sub_le t ((1 : Matrix (Fin n) (Fin n) ℝ) a b)
    have h5 := norm_add_le ((1 : Matrix (Fin n) (Fin n) (EE k)) a b) (A.s τ (t - (1 : Matrix (Fin n) (Fin n) ℝ) a b))
    have h6 : c * ‖t - (1 : Matrix (Fin n) (Fin n) ℝ) a b‖ ≤ c * (2 * C) := mul_le_mul_of_nonneg_left (by linarith) hc0
    nlinarith
  refine ⟨2 * (n * (1 + 2 * c)), by positivity, fun x C hC hx => ?_⟩
  have p0 : 0 ≤ (1 + 2 * c) * C := by positivity
  have h1 : ‖(A.infinitePlaceEmbedding₃ τ x : GL (Fin n) (EE k)).val‖ ≤ n * ((1 + 2 * c) * C) :=
    norm_le_ent _ p0 fun a b => by
      show ‖(emb (A.s τ) x).val a b‖ ≤ _
      rw [emb_apply]; exact ent _ C hC (hx a b).1 a b
  have h2 : ‖(A.infinitePlaceEmbedding₃ τ x : GL (Fin n) (EE k)).inv‖ ≤ n * ((1 + 2 * c) * C) :=
    norm_le_ent _ p0 fun a b => by
      show ‖(emb (A.s τ) x).inv a b‖ ≤ _
      rw [emb_inv_apply]; exact ent _ C hC (hx a b).2 a b
  unfold nm; linarith

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → GodementJacquet.St_ht → ModerateGrowthAlongRealPlace := by
  intro _ hc ht k _ _ _ A n τ r Φ hΦ
  obtain ⟨hcont, C₀, hC₀⟩ := hΦ
  obtain ⟨c, hc0, hcb⟩ := exists_norm_realEmbed_le_mul (n := n) A τ
  have H := ht k n
  have hj : Continuous (jA A τ : GL (Fin n) ℝ → G k n) := (hc k n).cont.2.1.comp (GeneralLinearForms.Proofs₂.RealCapelliEigenvalues.continuous_placeInclusion_generalLinear A τ)
  refine ⟨r, fun g => ⟨hcont.comp (continuous_const.mul hj), |C₀| * (hh g * (1 + c)) ^ r, fun x C hC hx => ?_⟩⟩
  have h1 : hh (g * jA A τ x) ≤ hh g * (1 + c) * C := by
    have e : hh (jA A τ x : G k n) = 1 + nm (A.infinitePlaceEmbedding₃ τ x : GL (Fin n) (EE k)) := H.jE _
    have h2 := (H.one g).2.2.2 (jA A τ x)
    have h3 := hcb x C hC hx
    have h4 : 0 ≤ hh g := le_trans zero_le_one (H.one g).1
    calc _ ≤ hh g * hh (jA A τ x) := h2
      _ ≤ hh g * ((1 + c) * C) := mul_le_mul_of_nonneg_left (by rw [e]; nlinarith) h4
      _ = _ := by ring
  have h0 : 0 ≤ hh (g * jA A τ x) := le_trans zero_le_one (H.one _).1
  calc ‖Φ (g * jA A τ x)‖ ≤ C₀ * hh (g * jA A τ x) ^ r := hC₀ _
    _ ≤ |C₀| * hh (g * jA A τ x) ^ r := mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg h0 _)
    _ ≤ |C₀| * (hh g * (1 + c) * C) ^ r := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h1 r) (abs_nonneg _)
    _ = _ := by rw [mul_pow (hh g * (1 + c)) C]; ring

end GeneralLinearForms.Proofs₂.ApproximationLogarithmicHeight
