import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.TorsionTranslateClasses.NearEigenvalues
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.EtaBound.StabiliserIndex

namespace AbsoluteGrothendieck.W72.U
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology
noncomputable section

variable {p : ℕ} [Fact p.Prime] {d d0 e : ℕ}

theorem sum_embedding_eq_sum_ite_range {M : Type*} [AddCommMonoid M] (ι : Fin (d0 + 1) ↪ Fin (d + 1)) (f : Fin (d + 1) → M) :
    ∑ j, f (ι j) = ∑ l, if l ∈ Set.range ι then f l else 0 := by
  classical
  rw [← Finset.sum_filter, ← Finset.sum_map Finset.univ ι f]
  congr 1
  ext l; simp [eq_comm]

def rangeScalingFactor (ι : Fin (d0 + 1) ↪ Fin (d + 1)) (N : ℕ) (l : Fin (d + 1)) : ℂ_[p] :=
  if l ∈ Set.range ι then 1 else (p : ℂ_[p]) ^ N

theorem map_beta_eq_sum_range (G : GaussField₂ p (d0 + 1)) (G' : GaussField₂ p (d + 1)) (ι : Fin (d0 + 1) ↪ Fin (d + 1)) (φ : G.CC →+* G'.CC)
    (hio : ∀ a, φ (G.io a) = G'.io a) (hθ : ∀ j, φ (G.θ j) = G'.θ (ι j))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (a : Fin (d + 1 + e) → ℤ_[p]) :
    φ (beta p G.io G.θ (fun j => c (ι j)) a) =
      ∑ l, G'.θ l * G'.io (if l ∈ Set.range ι then c l (toV p a) else 0) := by
  classical
  simp only [beta, map_sum, map_mul, hio, hθ]
  rw [sum_embedding_eq_sum_ite_range ι (fun l => G'.θ l * G'.io (c l (toV p a)))]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs <;> simp

theorem beta_scaled_forms_eq (G' : GaussField₂ p (d + 1)) (ι : Fin (d0 + 1) ↪ Fin (d + 1)) (N : ℕ)
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (a : Fin (d + 1 + e) → ℤ_[p]) :
    beta p G'.io G'.θ (fun l => rangeScalingFactor (p := p) ι N l • c l) a =
      ∑ l, G'.θ l * G'.io (rangeScalingFactor (p := p) ι N l * c l (toV p a)) := by
  simp [beta, AddMonoidHom.smul_apply, smul_eq_mul]

theorem norm_prime_padicComplex₇ (G' : GaussField₂ p (d + 1)) : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  rw [← G'.io_norm, map_natCast, G'.norm_p]

theorem norm_beta_scaled_sub_le (G : GaussField₂ p (d0 + 1)) (G' : GaussField₂ p (d + 1)) (ι : Fin (d0 + 1) ↪ Fin (d + 1)) (φ : G.CC →+* G'.CC)
    (hio : ∀ a, φ (G.io a) = G'.io a) (hθ : ∀ j, φ (G.θ j) = G'.θ (ι j)) (N : ℕ)
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (a : Fin (d + 1 + e) → ℤ_[p]) :
    ‖beta p G'.io G'.θ (fun l => rangeScalingFactor (p := p) ι N l • c l) a - φ (beta p G.io G.θ (fun j => c (ι j)) a)‖ ≤
      ((p : ℝ)⁻¹) ^ N * ∑ l, ‖c l (toV p a)‖ := by
  classical
  rw [beta_scaled_forms_eq, map_beta_eq_sum_range G G' ι φ hio hθ, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [← mul_sub, ← map_sub, norm_mul, AbsoluteGrothendieck.W72.Eta.et_θ_norm G' l, one_mul, G'.io_norm]
  have hn : 0 ≤ ((p : ℝ)⁻¹) ^ N * ‖c l (toV p a)‖ := by positivity
  unfold rangeScalingFactor
  split_ifs with hl
  · simpa using hn
  · rw [sub_zero, norm_mul, norm_pow, norm_prime_padicComplex₇ G']

end
end AbsoluteGrothendieck.W72.U
