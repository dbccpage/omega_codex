import Gln.AutomorphicForms.GeneralLinear.Proofs.CayleyRelation.EmbeddingProducts
import Gln.AutomorphicForms.GeneralLinear.Proofs.TwistsAndConjugates.EmbeddingDeterminant

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open NumberField.InfinitePlace.Completion
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.CayleyCharacterShift
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.DeterminantOperators GeneralLinearForms.CayleyRelation

variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem not_ringHom_complex_real (f : ℂ →+* ℝ) : False := by
  have h : f I * f I = -1 := by rw [← map_mul, I_mul_I, map_neg, map_one]
  nlinarith [mul_self_nonneg (f I)]

theorem isR (w : InfinitePlace k) (e : w.Completion ≃+* ℝ) : w.IsReal := by
  by_contra hv
  exact not_ringHom_complex_real (e.toRingHom.comp (ringEquivComplexOfIsComplex (InfinitePlace.not_isReal_iff_isComplex.1 hv)).symm.toRingHom)

theorem not_isReal_of_completion_equiv_complex (w : InfinitePlace k) (e : w.Completion ≃+* ℂ) : ¬ w.IsReal := fun hv =>
  not_ringHom_complex_real ((ringEquivRealOfIsReal hv).toRingHom.comp e.symm.toRingHom)

def pt (w : InfinitePlace k) (x : w.Completion) : Ad k := (Pi.single (M := fun w : InfinitePlace k => w.Completion) w x, 0)

theorem det_j (w : InfinitePlace k) (e : w.Completion ≃+* 𝕜) (h : GL (Fin n) 𝕜) :
    (GeneralLinearGroup.det (infinitePlaceEmbedding w e h : G k n)).val =
      1 + pt w (e.symm (h.val.det - 1)) := by
  rw [GeneralLinearGroup.val_det_apply]
  exact GeneralLinearForms.Proofs₂.UniformiserCompatibilityProof.det_emb _ h

theorem det_ginf_eq_pinf_det (g : G k n) : (glInfiniteComponent g).val.det = pinf (GeneralLinearGroup.det g).val := by
  rw [GeneralLinearGroup.val_det_apply]
  exact (RingHom.map_det pinf g.val).symm

theorem logNorm_eq_log_norm_of_infinite (a : (Ad k)ˣ) (hd : ∃ P, a.val = 1 + (P, 0)) : ln a = Real.log (mixedEmbedding.norm (pinf a.val)) := by
  obtain ⟨P, hP⟩ := hd
  have hf : ∀ v, ‖pv v a.val‖ = 1 := fun v => by
    rw [hP]
    show ‖(1 : Ad k).2 v + 0‖ = 1
    rw [add_zero]
    exact norm_one
  unfold ln
  rw [finprod_congr hf, finprod_one, mul_one]

theorem split (hl : AdelicAnalysis.IdeleLogNormProperties k) (w : InfinitePlace k) (e : w.Completion ≃+* 𝕜) (y : G k n) (h : GL (Fin n) 𝕜) (D : EE k)
    (hD : pinf (pt w (e.symm (h.val.det - 1))) = D) :
    (glInfiniteComponent (y * infinitePlaceEmbedding w e h)).val.det = (glInfiniteComponent y).val.det * (1 + D) ∧
      lnd (y * infinitePlaceEmbedding w e h) = lnd y + Real.log (mixedEmbedding.norm (1 + D)) := by
  have hp : pinf (GeneralLinearGroup.det (infinitePlaceEmbedding w e h : G k n)).val = 1 + D := by
    rw [det_j, map_add, map_one, hD]
  constructor
  · rw [det_ginf_eq_pinf_det, det_ginf_eq_pinf_det, map_mul, Units.val_mul, map_mul, hp]
  · unfold lnd
    rw [map_mul, hl.mul, logNorm_eq_log_norm_of_infinite _ ⟨_, det_j w e h⟩, hp]

theorem core (c : ℂ) (m : ℝ) (hm : 0 < m) (hc : ‖c‖ = m) (a b : ℕ) :
    (c / m) ^ ((b : ℤ) - a) * exp (-(((a : ℂ) + b) * Real.log m)) = 1 / (c ^ a * conj c ^ b) := by
  have hm' : (m : ℂ) ≠ 0 := ofReal_ne_zero.2 hm.ne'
  have hc0 : c ≠ 0 := by
    intro e0; rw [e0, norm_zero] at hc; exact hm.ne hc
  have h1 : exp (-(((a : ℂ) + b) * Real.log m)) = 1 / ((m : ℂ) ^ a * (m : ℂ) ^ b) := by
    have : exp (Real.log m : ℂ) = m := by rw [← ofReal_exp, Real.exp_log hm]
    rw [exp_neg, add_mul, exp_add, exp_nat_mul, exp_nat_mul, this, one_div]
  have h2 : conj c = (m : ℂ) ^ 2 / c := by
    rw [eq_div_iff hc0, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]; push_cast; rfl
  rw [h1, h2, zpow_sub₀ (div_ne_zero hc0 hm'), zpow_natCast, zpow_natCast]
  simp only [div_pow]
  field_simp
  ring

theorem character_mul_modulus_rpow_eq (t : 𝕜ˣ) (i : ℤ) (w z : ℂ) (n : ℕ) :
    ch (i, w - z - ((n : ℂ) - 1) / 2) t * ((md t.val ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ) =
      (cc t.val / ‖t.val‖) ^ i * (exp (w * Real.log (md t.val)) * exp (-(z * Real.log (md t.val)))) := by
  have hp : 0 < md t.val := pow_pos (norm_pos_iff.2 t.ne_zero) _
  unfold ArchimedeanWhittaker.ch
  rw [Real.rpow_def_of_pos hp, ofReal_exp, mul_assoc, ← exp_add, ← exp_add]
  congr 2
  push_cast
  ring

theorem chE (hd : dd 𝕜 ≠ 0) (t : 𝕜ˣ) (hn : ‖cc t.val‖ = ‖t.val‖) (x : CharacterEntry) :
    ch (x + e1 𝕜) t = ch x t * cc t.val := by
  have hp : 0 < ‖t.val‖ := norm_pos_iff.2 t.ne_zero
  have hp' : (‖t.val‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 hp.ne'
  have hc0 : cc t.val ≠ 0 := by
    intro e0; rw [e0, norm_zero] at hn; exact hp.ne hn
  have hd' : (dd 𝕜 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hd
  unfold ArchimedeanWhittaker.ch e1 md
  simp only [Prod.fst_add, Prod.snd_add]
  rw [zpow_add₀ (div_ne_zero hc0 hp'), zpow_one, add_mul, exp_add, Real.log_pow]
  have : exp (1 / (dd 𝕜 : ℂ) * ((dd 𝕜 * Real.log ‖t.val‖ : ℝ) : ℂ)) = ‖t.val‖ := by
    rw [ofReal_mul, ofReal_natCast, ← mul_assoc, one_div, inv_mul_cancel₀ hd', one_mul, ← ofReal_exp, Real.exp_log hp]
  rw [this]
  field_simp

end GeneralLinearForms.Proofs₂.CayleyCharacterShift
