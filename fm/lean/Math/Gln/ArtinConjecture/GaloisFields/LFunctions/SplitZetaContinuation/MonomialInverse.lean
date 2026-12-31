import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalIntegrals.Folding
import Gln.ArtinConjecture.GaloisFields.LFunctions.Rationality.FactorInverse
import Gln.ArtinConjecture.GaloisFields.LFunctions.FlickerIntegrals.WhittakerTransport
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Polynomial
namespace ArtinGaloisProofs.SplitFoldComputation
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.a5_x3

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

theorem y_eval {G : Glob F k} (Q : QS G) (p : ℂ[X]) (s : ℂ) :
    p.eval ((Q.y.q : ℂ) ^ (-(2 * s))) = (Polynomial.expand ℂ 2 p).eval ((Q.x.q : ℂ) ^ (-s)) := by
  rw [Polynomial.expand_eval, inert_cpow _ (ArtinGaloisProofs.a5_x3.q_gt Q.y), show Q.y.q = Q.x.q from ArtinGaloisProofs.a5_l5s.q_eq Q.e Q.deg1]
  congr 1
  rw [cpow_q (by nlinarith [ArtinGaloisProofs.a5_x3.q_gt Q.x]), cpow_q (ArtinGaloisProofs.a5_x3.q_gt Q.x), ← Complex.exp_nat_mul]
  congr 1
  push_cast
  rw [Real.log_pow]
  push_cast
  ring

theorem exists_norm_det_mul_cpow_eq_zpow {G : Glob F k} (Q : QS G) {r : ℕ} (g : Q.x.G r × Q.x.G r) :
    ∃ e : ℤ, ∀ s : ℂ, ((‖g.1.val.det‖ * ‖g.2.val.det‖ : ℝ) : ℂ) ^ s = ((Q.x.q : ℂ) ^ (-s)) ^ e := by
  obtain ⟨k₁, hk₁⟩ := norm_zpow Q.x _ (Matrix.GeneralLinearGroup.det_ne_zero g.1)
  obtain ⟨k₂, hk₂⟩ := norm_zpow Q.x _ (Matrix.GeneralLinearGroup.det_ne_zero g.2)
  have hq : (Q.x.q : ℝ) ≠ 0 := by exact_mod_cast (show Q.x.q ≠ 0 by have := ArtinGaloisProofs.a5_x3.q_gt Q.x; omega)
  exact ⟨-(k₁ + k₂), fun s => by rw [hk₁, hk₂, ← zpow_add₀ hq, zpow_cpow (ArtinGaloisProofs.a5_x3.q_gt Q.x)]⟩

theorem exists_dotF_eq_monomial {G : Glob F k} (Q : QS G) (c : Fin 3 → kˣ) (ω₁ ω₂ : Q.x.Kˣ →* ℂˣ) :
    ∃ (K : ℂ) (e : ℤ), K ≠ 0 ∧ ∀ s : ℂ, Q.splitProportionalityFactor c ω₁ ω₂ s = K * ((Q.x.q : ℂ) ^ (-s)) ^ e := by
  have hne : ∀ i, algebraMap k Q.x.K (c i) ≠ 0 ∧ algebraMap k Q.x.K (G.c.σ (c i)) ≠ 0 := fun i =>
    ⟨(_root_.map_ne_zero _).2 (c i).ne_zero,
      (_root_.map_ne_zero _).2 ((_root_.map_ne_zero _).2 (c i).ne_zero)⟩
  obtain ⟨k₁, hk₁⟩ := norm_zpow Q.x _ (hne 1).1
  obtain ⟨k₂, hk₂⟩ := norm_zpow Q.x _ (hne 1).2
  have hq : (Q.x.q : ℝ) ≠ 0 := by exact_mod_cast (show Q.x.q ≠ 0 by have := ArtinGaloisProofs.a5_x3.q_gt Q.x; omega)
  have hb : (((‖algebraMap k Q.x.K (c 0)‖ * ‖algebraMap k Q.x.K (G.c.σ (c 0))‖ : ℝ)) : ℂ) ≠ 0 := by
    exact_mod_cast mul_ne_zero (norm_ne_zero_iff.2 (hne 0).1) (norm_ne_zero_iff.2 (hne 0).2)
  refine ⟨(((‖algebraMap k Q.x.K (c 0)‖ * ‖algebraMap k Q.x.K (G.c.σ (c 0))‖ : ℝ)) : ℂ) ^ (1 / 2 : ℂ) *
      (ω₁ (Units.map (algebraMap k Q.x.K).toMonoidHom (c 2)) : ℂ) *
      (ω₂ (Units.map ((algebraMap k Q.x.K).comp G.c.σ.toRingHom).toMonoidHom (c 2)) : ℂ),
      -(k₁ + k₂), ?_, fun s => ?_⟩
  · refine mul_ne_zero (mul_ne_zero ?_ (Units.ne_zero _)) (Units.ne_zero _)
    rw [Complex.cpow_def_of_ne_zero hb]; exact Complex.exp_ne_zero _
  · simp only [QS.splitProportionalityFactor]
    rw [hk₁, hk₂, ← zpow_add₀ hq, zpow_cpow (ArtinGaloisProofs.a5_x3.q_gt Q.x)]
    ring

theorem dotF_inv₂ {G : Glob F k} (Q : QS G) (c : Fin 3 → kˣ) (ω₁ ω₂ : Q.x.Kˣ →* ℂˣ) (s : ℂ) :
    Q.splitProportionalityFactor (fun i => (c i)⁻¹) ω₁ ω₂ s = (Q.splitProportionalityFactor c ω₁ ω₂ s)⁻¹ := by
  simp only [QS.splitProportionalityFactor, Units.val_inv_eq_inv_val, map_inv₀, norm_inv, ← mul_inv]
  rw [ofReal_inv_cpow _ (by positivity), ofReal_inv_cpow _ (by positivity), map_inv, map_inv, map_inv, map_inv,
    Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val]
  simp only [mul_inv]

end ArtinGaloisProofs.SplitFoldComputation
