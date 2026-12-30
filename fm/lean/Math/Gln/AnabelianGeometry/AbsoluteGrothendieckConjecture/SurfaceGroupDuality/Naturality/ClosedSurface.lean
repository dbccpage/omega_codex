import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.Naturality.RelatorCupFormula

namespace AbsoluteGrothendieck.ProPSurfaceGroupDuality.CupNaturality
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProPSurfaceGroupDuality AbsoluteGrothendieck.ProPSurfaceGroupDuality.DualityTheorem
noncomputable section

theorem surfaceRelator_one {R : Type} [CommRing R] {g n : ℕ} : surfaceRelator₄ (1 : Gen g n → Rˣ) = 1 := by
  simp [surfaceRelator₄_comm]

theorem Jc_eq_self_of_closed_surface {R : Type} [CommRing R] {g : ℕ} (u : Gen g 0 → Rˣ) (w : Gen g 0 → R) : UnderlyingCochain u w = w := by
  funext j
  rcases j with i | i | c
  · simp [UnderlyingCochain, jd]
  · simp [UnderlyingCochain, jd]
  · exact c.elim0

theorem ev_one_z_closed_surface (hA : Alg_Cut) {R : Type} [CommRing R] {g : ℕ} (a b : Gen g 0 → R) :
    (ev (1 : Gen g 0 → Rˣ) a b).z = ∑ i : Fin g, (a (gb i) * b (ga i) - a (ga i) * b (gb i)) := by
  have h := (hA R g 0 1 surfaceRelator_one).2.2.2.2.2.2.2.2 rfl a b
  rw [cup, Jc_eq_self_of_closed_surface, Fin.sum_univ_zero, zero_sub, zero_add] at h
  rw [← neg_neg (ev 1 a b).z, h, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem fox_one_eq_zero_of_closed_surface (hA : Alg_Cut) {R : Type} [CommRing R] {g : ℕ} (a : Gen g 0 → R) :
    foxRelatorValue (1 : Gen g 0 → Rˣ) a = 0 := by
  rw [← (hA R g 0 1 surfaceRelator_one).2.2.2.2.1 a, (hA R g 0 1 surfaceRelator_one).2.2.2.2.2.2.2.2 rfl]
  simp [cb, bd]

theorem cup_relativeCochain_eq_neg_ev_z {V R : Type} [Group V] [CommRing R] {g : ℕ} (ψ : V →* Rˣ) (φ φ' : V → R) (S : Gen g 0 → V)
    (m : Fin 0 → R) (hJ : UnderlyingCochain (ψ ∘ S) (relativeCochain S φ' m) = φ' ∘ S) :
    cup (ψ ∘ S) (φ ∘ S) (relativeCochain S φ' m) = -(ev (ψ ∘ S) (φ ∘ S) (φ' ∘ S)).z := by
  rw [cup, hJ, Fin.sum_univ_zero, zero_sub]
end
end AbsoluteGrothendieck.ProPSurfaceGroupDuality.CupNaturality
