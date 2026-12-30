import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergPairing.TransferShift
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WeakInduction.CharacterBounds
import Gln.ArtinConjecture.GaloisFields.LFunctions.InductionAdjunction.Main
set_option autoImplicit false
open NumberField Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.brN
open ArtinGalois.Pair ArtinGalois.PW DworkFamily.St ArtinGalois.FieldTowers

section gen
variable {F : Type} [Field F] [NumberField F]

theorem bd_mono {ϑ : ℝ} {a b : Dat F} (ha : Bd ϑ a) (h : ∀ v m, ‖b v m‖ ≤ ‖a v m‖) : Bd ϑ b := by
  obtain ⟨C, hC⟩ := ha
  exact ⟨C, fun v m hm => (h v m).trans (hC v m hm)⟩

theorem term_norm (a : Dat F) (x : ℝ) (p : RamanujanSelberg.Pl F × ℕ) :
    ‖term a a x p‖ = ‖a p.1 (p.2 + 1)‖ * ‖a p.1 (p.2 + 1)‖ /
      ‖((p.2 + 1 : ℂ) * ((RamanujanSelberg.q p.1 : ℝ) : ℂ) ^ ((p.2 + 1 : ℂ) * (1 + (x : ℂ))))‖ := by
  unfold term
  rw [norm_div, norm_mul, norm_star]

theorem conv_mono {a b : Dat F} (ha : Conv a) (h : ∀ v m, ‖b v m‖ ≤ ‖a v m‖) : Conv b := by
  intro x hx
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) (ha x hx)
  rw [term_norm, term_norm]
  gcongr
  · exact h _ _
  · exact h _ _
end gen

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
  {hS : Setting k k' L K}

theorem norm_phiCoeff_le (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (w : RamanujanSelberg.Pl k) (m : ℕ) : ‖inducedTwistDatum T w m‖ ≤ ‖T.φd w m‖ := by
  unfold inducedTwistDatum
  split_ifs
  · simp
  · exact le_rfl

theorem phi_bd (hL : LuoRudnickSarnakExponentBound) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ Bd ϑ (inducedTwistDatum T) ∧ Bd ϑ T.φd := by
  obtain ⟨ϑ, hϑ, hB⟩ := hL K T.B T.sph
  have h1 : Bd ϑ T.φd := by
    letI := ArtinGalois.alg (hS.le1.trans hS.le2)
    exact ArtinGaloisProofs.e_core.ind_Bd hB
  exact ⟨ϑ, hϑ, bd_mono h1 (norm_phiCoeff_le T), h1⟩

theorem phi_conv (hO : Orth) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) : Conv (inducedTwistDatum T) := by
  have hB : Conv (cuspFormDatum T.B) := (hO K T.B T.B T.sph T.sph).2.1
  have h1 : Conv T.φd := by
    letI := ArtinGalois.alg (hS.le1.trans hS.le2)
    exact ((ArtinGalois.Pair.adj_holds k K).2.1 (cuspFormDatum T.B) 1 hB one_pos).1
  exact conv_mono h1 (norm_phiCoeff_le T)

theorem form_bd (hL : LuoRudnickSarnakExponentBound) (hO : Orth) (f : RamanujanSelberg.Form k) (hf : ArtinGalois.Aut.Sph f.φ) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ Bd ϑ (cuspFormDatum f) ∧ Conv (cuspFormDatum f) := by
  obtain ⟨ϑ, hϑ, h⟩ := hL k f hf
  exact ⟨ϑ, hϑ, h, (hO k f f hf hf).2.1⟩
end ArtinGaloisProofs.brN
