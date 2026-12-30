import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.CapelliTwists.ArchimedeanLogNorm
import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.TwistsTranslateSpan

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.GodementJacquet.InfinitesimalCharacterShift
open GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis
open GeneralLinearForms.Proofs₂.SmoothWordDerivatives (vl)
open GeneralLinearForms.GodementJacquet.DeterminantTwistCapelli (cC absDetPowMatrix cC_eq cC_one cCv_smooth capelli_mul_cC)

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem lnd_mul_jInf_real (hl : IdeleLogNormProperties k) (w : InfinitePlace k) (hw : w.IsReal) (e : w.Completion ≃+* ℝ) (g : G k n)
    (h : GL (Fin n) ℝ) : lnd (g * infinitePlaceEmbedding w e h) = lnd g + Real.log h.val.det := by
  unfold lnd
  rw [map_mul, hl.mul, ln_det_jInf_real w hw e h]

theorem lnd_mul_jInf_complex (hl : IdeleLogNormProperties k) (τ : k →+* ℂ) (hw : (InfinitePlace.mk τ).IsComplex)
    (e : (InfinitePlace.mk τ).Completion ≃+* ℂ) (he : Continuous e) (hτ : ∀ x : k, e (algebraMap k _ x) = τ x)
    (g : G k n) (h : GL (Fin n) ℂ) : lnd (g * infinitePlaceEmbedding _ e h) = lnd g + 2 * Real.log ‖h.val.det‖ := by
  unfold lnd
  rw [map_mul, hl.mul, ln_det_jInf_complex τ hw e he hτ h]

theorem infAt_mul_exp_lnd_real (hl : IdeleLogNormProperties k) (c : ℂ) (τ : k →+* ℂ) (hw : (InfinitePlace.mk τ).IsReal)
    (e : (InfinitePlace.mk τ).Completion ≃+* ℝ) {φ : G k n → ℂ}
    {l : Multiset ℂ} (hI : InfAt (infinitePlaceEmbedding _ e) φ l) :
    InfAt (infinitePlaceEmbedding _ e) (fun g => φ g * exp (c * lnd g)) (l.map (· + c)) := by
  have hex : ∀ (g : G k n) (h : GL (Fin n) ℝ), exp (c * lnd (g * infinitePlaceEmbedding _ e h)) = exp (c * lnd g) * cC c h :=
    fun g h => by
      rw [lnd_mul_jInf_real hl _ hw e g h, cC, ← Complex.exp_add]
      congr 1; push_cast; ring
  obtain ⟨hcard, hS, hE⟩ := hI
  refine ⟨by rw [Multiset.card_map]; exact hcard, fun g => ?_, fun u g => ?_⟩
  · obtain ⟨Φ, h1, h2⟩ := hS g
    refine ⟨fun v => exp (c * lnd g) * absDetPowMatrix c v * Φ v, (contDiffOn_const.mul (cCv_smooth _)).mul h1, fun h => ?_⟩
    show φ (g * infinitePlaceEmbedding _ e h) * exp (c * lnd (g * infinitePlaceEmbedding _ e h)) = exp (c * lnd g) * absDetPowMatrix c (vl h) * Φ h.val
    rw [h2, hex, cC_eq]
    ring
  · have hsm := GeneralLinearForms.GodementJacquet.RealDeterminantSmooth.smo_apply_mul_of_smoothAt (infinitePlaceEmbedding _ e) hS g
    have e1 : (fun h => φ (g * infinitePlaceEmbedding _ e h) * exp (c * lnd (g * infinitePlaceEmbedding _ e h))) =
        fun h => exp (c * lnd g) * cC c h * φ (g * infinitePlaceEmbedding _ e h) := by
      funext h; rw [hex]; ring
    rw [GeneralLinearForms.GodementJacquet.RealDeterminantSmooth.cap_R, e1, capelli_mul_cC hsm, cC_one, mul_one, ← GeneralLinearForms.GodementJacquet.RealDeterminantSmooth.cap_R (infinitePlaceEmbedding _ e) (u + c) φ g, hE,
      Multiset.map_map]
    have e3 : ((u + ·) ∘ (· + c)) = (u + c + ·) := by
      funext x; simp only [Function.comp]; ring
    rw [e3]
    ring

theorem main : ConverseTheoremPreliminaries.St_base → ConverseTheoremPreliminaries.St_r1 → DetTwistInfinitesimalCharacter := by
  intro hB _ k _ _ n φ c τ l hl
  have hL : IdeleLogNormProperties k := hB.ln k
  by_cases hw : (InfinitePlace.mk τ).IsReal
  · exact ⟨fun e => infAt_mul_exp_lnd_real hL c τ hw e (hl.1 e), fun e _ _ => (GeneralLinearForms.Proofs₂.RealPlaceCoordinate.no_equiv _ hw e).elim⟩
  · have hwc := InfinitePlace.not_isReal_iff_isComplex.1 hw
    refine ⟨fun e => (GeneralLinearForms.Proofs₂.ComplexPlaceCoordinate.no_real _ hwc e).elim, fun e he hτ =>
      infAt_C (w := fun g => exp (c * lnd g)) (fun g h => ?_) (hl.2 e he hτ)⟩
    show exp (c * lnd (g * infinitePlaceEmbedding _ e h)) = exp (c * lnd g) * sC c h.val.det
    rw [lnd_mul_jInf_complex hL τ hwc e he hτ g h, sC, ← Complex.exp_add]
    congr 1; push_cast; ring

end GeneralLinearForms.GodementJacquet.InfinitesimalCharacterShift
