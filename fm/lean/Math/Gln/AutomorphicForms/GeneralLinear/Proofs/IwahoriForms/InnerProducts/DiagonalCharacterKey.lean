import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.CharacterAveraging
import Gln.AutomorphicForms.GeneralLinear.Proofs.IwahoriForms.InnerProducts.TranslateInvarianceKey
import Gln.AutomorphicForms.GeneralLinear.Proofs.IwahoriForms.Eigenfunctionals.RightAction
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.Recurrence.LevelSpan
import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement
import Gln.AutomorphicForms.GeneralLinear.JacquetShalikaBound.Estimates

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwahoriRamifiedHeckeIdentityKey
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.IwahoriForms GeneralLinearForms.LabelledPrincipalSeries GeneralLinearForms.GammaMultiplicativity

open GeneralLinearForms.Proofs₂.IwahoriHeckeIdentityKey (IsIntegralUpperTriangular partialDiagonal_mul_mul_inv_apply partialDiagonal_conj_integralUpperTriangular dia_conj_mem_IwS UT_mul_dg_and_inv blockUnipotent_mem_iwahoriCarrier formInner_sum_left_of_integrable card_b IwahoriCarrier)

variable {k : Type} [Field k] [NumberField k] {v : Pl k}

theorem formInner_comm_conj [AdeleTopologyProperties k] {n : ℕ} (a b : G k n → ℂ) : ip b a = conj (ip a b) := by
  rw [ip, ip, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [mul_comm]

theorem formInner_mul_left [AdeleTopologyProperties k] {n : ℕ} (r : ℂ) (a b : G k n → ℂ) : ip (fun g => r * a g) b = r * ip a b := by
  simp only [ip, mul_assoc]; exact integral_const_mul _ _

theorem formInner_mul_right [AdeleTopologyProperties k] {n : ℕ} (r : ℂ) (a b : G k n → ℂ) : ip a (fun g => r * b g) = conj r * ip a b := by
  rw [formInner_comm_conj, formInner_mul_left, map_mul, ← formInner_comm_conj]

def chi {n : ℕ} (ξ : ℕ → (v.adicCompletion k)ˣ →* ℂˣ) (d : Fin n → (v.adicCompletion k)ˣ) : ℂ := ((∏ a : Fin n, ξ a (d a) : ℂˣ) : ℂ)

theorem chi_norm {n : ℕ} {t : v.adicCompletion k} {ξ} (hCh : IsUnitaryCharactersOfLevel v t ξ) (d : Fin n → (v.adicCompletion k)ˣ) (hd : ∀ a, ‖(d a).val‖ = 1) : conj (chi ξ d) * chi ξ d = 1 := by
  have h1 : ‖chi ξ d‖ = 1 := by
    simp only [chi, Units.coe_prod, norm_prod]
    exact Finset.prod_eq_one fun a _ => hCh.2.2.2 a _ (hd a)
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]; simp

theorem formInner_rightTranslate_eq_char_mul [TrivialFieldCondition k] [AdeleTopologyProperties k] (hipT : ClassAdmissibility.ClassInnerProductProperties) {t : v.adicCompletion k} {ξ} (hCh : IsUnitaryCharactersOfLevel v t ξ) (f : Form k) {X ζ : G k f.n → ℂ} (hX : InCuspidalClass f X) (hζ : InCuspidalClass f ζ) (hI : IwX v t ξ ζ)
    (κ : GL (Fin f.n) (v.adicCompletion k)) (hκ : κ ∈ KO v f.n) (d : Fin f.n → (v.adicCompletion k)ˣ) (hd : ∀ a, κ.val a a = d a) (hd1 : ∀ a, ‖(d a).val‖ = 1) (hl : ∀ a b, b < a → ‖κ.val a b‖ ≤ ‖t‖) :
    ip (fun g => X (g * finitePlaceEmbedding v κ)) ζ = chi ξ d * ip X ζ := by
  rw [(hipT k f X ζ hX hζ).2.1 (finitePlaceEmbedding v κ)]
  have e5 : (fun g => ζ (g * (finitePlaceEmbedding v κ)⁻¹)) = fun g => conj (chi ξ d) * ζ g := by
    funext g
    have e6 := hI κ hκ d hd hl (g * (finitePlaceEmbedding v κ)⁻¹)
    rw [inv_mul_cancel_right] at e6
    have e7 : ζ g = chi ξ d * ζ (g * (finitePlaceEmbedding v κ)⁻¹) := e6
    rw [e7, ← mul_assoc, chi_norm hCh d hd1, one_mul]
  rw [e5, formInner_mul_right, Complex.conj_conj]

theorem chi_one {n : ℕ} (ξ : ℕ → (v.adicCompletion k)ˣ →* ℂˣ) : chi ξ (fun _ : Fin n => (1 : (v.adicCompletion k)ˣ)) = 1 := by simp [chi]

end GeneralLinearForms.Proofs₂.IwahoriRamifiedHeckeIdentityKey
