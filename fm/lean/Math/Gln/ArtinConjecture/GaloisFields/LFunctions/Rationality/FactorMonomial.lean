import Gln.ArtinConjecture.GaloisFields.LFunctions.Rationality.FactorInverse
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Polynomial
namespace ArtinGaloisProofs.a5_x3
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

theorem localFactor_eq_monomial {G : Glob F k} (Q : QL G) (c : Fin 3 → kˣ) (j : ℤ) (lam : ℂ) (ωP : Q.x.Kˣ →* ℂˣ) (hlam : lam ≠ 0) :
    ∃ (K : ℂ) (e : ℤ), K ≠ 0 ∧ ∀ s : ℂ, Q.inertProportionalityFactor c j lam ωP s = K * ((Q.x.q : ℂ) ^ (-s)) ^ e := by
  obtain ⟨k1, hk1⟩ := norm_zpow Q.x (algebraMap k Q.x.K (c 1)) ((_root_.map_ne_zero _).2 (c 1).ne_zero)
  have hb : (((‖algebraMap k Q.x.K (c 0)‖ : ℝ)) : ℂ) ≠ 0 := by
    exact_mod_cast (norm_pos_iff.2 ((_root_.map_ne_zero _).2 (c 0).ne_zero)).ne'
  refine ⟨(((‖algebraMap k Q.x.K (c 0)‖ : ℝ)) : ℂ) ^ (1 / 2 : ℂ) *
      (ωP (Units.map (algebraMap k Q.x.K).toMonoidHom (c 2)) : ℂ) * lam ^ j, -k1, ?_, fun s => ?_⟩
  · refine mul_ne_zero (mul_ne_zero ?_ (Units.ne_zero _)) (zpow_ne_zero _ hlam)
    rw [Complex.cpow_def_of_ne_zero hb]; exact Complex.exp_ne_zero _
  · rw [QL.inertProportionalityFactor, hk1, zpow_cpow (q_gt Q.x)]; ring

end ArtinGaloisProofs.a5_x3
