import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TorsionPointFibre.CoordinatesModuloSubspace
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.TorsionPointFibre.StableSubspaceFixedVectors

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.TorsionPointFibre
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup Matrix
open AbsoluteGrothendieck.L0 (chi dZ shift eps)
open AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.TransportRankOne.TorsionPointFibre₂ AbsoluteGrothendieck.TransportRankOne.Fl

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem coordinates_mod_subspace_of_weight_zero_one_atEveryPrime (hp : 2 ≤ p) {h R N : ℕ} (act : OpenInertiaAction p h) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h))
    (ζ : Fin h → ℂ_[p]) (Tz : Matrix (Fin R) (Fin R) ℂ_[p]) (dd y : Fin R → ℂ_[p])
    (C : Submodule ℂ_[p] (Fin R → ℂ_[p])) (H : Subgroup (padicInertiaSubgroup p)) (hH : IsOpen (H : Set (padicInertiaSubgroup p)))
    (hG : H ≤ act.G) (hfx : ∀ σ ∈ H, ∀ f, ConvergesOnOpenPolydisc₂ p f → evZ p ζ (semilinearSeriesAction₂ p act σ f) = σ • evZ p ζ f)
    (v : Fin N → Fin R → ℂ_[p]) (w : Fin N → ℕ) (L : ℕ) (hw : ∀ l, w l ≤ 1)
    (hsp : ∀ x, ∃ b : Fin N → ℂ_[p], x - ∑ l, b l • v l ∈ C) (hC : ∀ x ∈ C, x ⬝ᵥ dd = 0)
    (hT : ∀ l, Tz *ᵥ v l - (v l ⬝ᵥ dd) • y - (w l : ℂ_[p]) • v l ∈ C)
    (hN : ∀ l, (fun x : Fin R → ℂ_[p] => (x ⬝ᵥ dd) • y)^[L] (v l) ∈ C)
    (hσ : ∀ σ ∈ H, ∀ l, fib p U ζ σ (v l) - ∑ i ∈ Finset.range L, (chi p (σ : padicAbsGaloisGroup p) ^ w l *
      AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅.padicLogLimit p (chi p (σ : padicAbsGaloisGroup p)) ^ i / (i.factorial : ℂ_[p])) •
        (fun x : Fin R → ℂ_[p] => (x ⬝ᵥ dd) • y)^[i] (v l) ∈ C)
    (hd : ∀ σ ∈ H, ∀ x, fib p U ζ σ x ⬝ᵥ dd = σ • (x ⬝ᵥ dd)) (hF : ∀ σ ∈ H, ∀ x ∈ C, fib p U ζ σ x ∈ C) :
    ∃ (n : ℕ) (π : (Fin R → ℂ_[p]) →ₗ[ℂ_[p]] (Fin n → ℂ_[p])) (w' : Fin n → ℕ) (dl : Fin n → ℂ_[p]),
      IsFibreCoordinates p act U ζ Tz dd C H π w' dl y := by
  classical
  have hy : y ⬝ᵥ dd = 0 := by
    by_contra hy
    obtain ⟨b, hb⟩ := hsp y
    have h1 := hC _ hb
    rw [sub_dotProduct, sum_dotProduct, Finset.sum_eq_zero fun l _ => by
      have := hC _ (hN l)
      rw [iterate_dotProduct_smul_dotProduct] at this
      rw [smul_dotProduct, (mul_eq_zero.1 this).resolve_right (pow_ne_zero _ hy), smul_zero], sub_zero] at h1
    exact hy h1
  have hσ' : ∀ σ ∈ H, ∀ l, fib p U ζ σ (v l) - chi p (σ : padicAbsGaloisGroup p) ^ w l •
      (v l + (AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅.padicLogLimit p (chi p (σ : padicAbsGaloisGroup p)) * (v l ⬝ᵥ dd)) • y) ∈ C := fun σ hs l => by
    rw [← sub_add_sub_cancel]
    exact add_mem (hσ σ hs l) (exp_sum_sub_linear_term_mem dd y (v l) hy C hC L _ _ (hN l))
  have h1 : ∀ σ ∈ H, ∀ l, σ • (v l ⬝ᵥ dd) = chi p (σ : padicAbsGaloisGroup p) ^ w l * (v l ⬝ᵥ dd) := fun σ hs l => by
    have := hC _ (hσ' σ hs l)
    rwa [sub_dotProduct, hd σ hs, smul_dotProduct, add_dotProduct, smul_dotProduct, hy, smul_zero, add_zero,
      sub_eq_zero] at this
  have h2 : ∀ l, w l ≠ 0 → v l ⬝ᵥ dd = 0 := fun l hl =>
    tate_eq_zero_of_weight_ne_zero_atEveryPrime p hp hH (k := -(w l : ℤ)) (by omega) fun σ hs => by
      rw [h1 σ hs, chi_pow_eq_cyclotomicCharPow, ← mul_assoc, chiPow_add, neg_add_cancel, cyclotomicCharPow_zero, one_mul]
  have h3 : ∀ (σ : padicInertiaSubgroup p) l, chi p (σ : padicAbsGaloisGroup p) ^ w l * (v l ⬝ᵥ dd) = v l ⬝ᵥ dd := fun σ l => by
    by_cases hl : w l = 0
    · rw [hl, pow_zero, one_mul]
    · rw [h2 l hl, mul_zero]
  obtain ⟨n, a, π, hπ, ha⟩ := exists_coordinates_mod_subspace C v hsp
  have e0 : ∀ c : Fin n → ℂ_[p], π (∑ l, c l • v (a l)) = c := fun c => by
    simp only [map_sum, map_smul, ha]
    funext k
    simp [Finset.sum_apply, Pi.single_apply]
  have e1 : ∀ x, ∃ c ∈ C, x = ∑ l, π x l • v (a l) + c := fun x =>
    ⟨x - ∑ l, π x l • v (a l), (hπ _).1 (by rw [map_sub, e0, sub_self]), by abel⟩
  have e2 : ∀ x, x ⬝ᵥ dd = π x ⬝ᵥ fun l => v (a l) ⬝ᵥ dd := fun x => by
    obtain ⟨c, hc, e⟩ := e1 x
    conv_lhs => rw [e, add_dotProduct, hC c hc, add_zero, sum_dotProduct]
    simp only [smul_dotProduct, smul_eq_mul]
    rfl
  have e3 : ∀ {x x'}, x - x' ∈ C → π x = π x' := fun h => by
    have := (hπ _).2 h
    rwa [map_sub, sub_eq_zero] at this
  refine ⟨n, π, fun l => w (a l), fun l => v (a l) ⬝ᵥ dd, hH, hG, hfx, fun c => ⟨_, e0 c⟩, hπ, fun l => hw _, e2,
    fun l => h2 _, fun σ hs l => (h1 σ hs _).trans (h3 σ _), hy, hd, fun σ hs x => ?_, fun hTC x => ?_⟩
  · obtain ⟨c, hc, e⟩ := e1 x
    have e4 : σ • (x ⬝ᵥ dd) = ∑ l, σ • π x l * (chi p (σ : padicAbsGaloisGroup p) ^ w (a l) * (v (a l) ⬝ᵥ dd)) := by
      rw [e2 x]
      exact (map_sum (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) _ _).trans
        (Finset.sum_congr rfl fun l _ => (inertia_smul_mul₅ σ _ _).trans (by rw [h1 σ hs]))
    conv_lhs => rw [e, fibreAction_add, map_add, (hπ _).2 (hF σ hs c hc), add_zero, fibreAction_sum_smul, map_sum]
    simp only [map_smul, e3 (hσ' σ hs _), map_add, ha, e4]
    funext k
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum,
      Finset.sum_mul]
    rw [mul_comm]
    congr 1
    exact Finset.sum_congr rfl fun l _ => by ring
  · obtain ⟨c, hc, e⟩ := e1 x
    have e5 : ∀ l, π (Tz *ᵥ v l) = π ((v l ⬝ᵥ dd) • y + (w l : ℂ_[p]) • v l) := fun l =>
      e3 (by rw [← sub_sub]; exact hT l)
    conv_lhs => rw [e, Matrix.mulVec_add, map_add, (hπ _).2 (hTC c hc), add_zero, Matrix.mulVec_sum, map_sum]
    simp only [Matrix.mulVec_smul, map_smul, e5, map_add, ha, e2 x]
    funext k
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [add_comm, mul_comm, dotProduct, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun l _ => by ring

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.TorsionPointFibre
