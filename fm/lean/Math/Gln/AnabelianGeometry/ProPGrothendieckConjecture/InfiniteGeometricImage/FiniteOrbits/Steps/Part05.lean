import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FiniteOrbits.Statements.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FiniteOrbits.Steps.Part10

namespace ProPGrothendieck.SO.FiniteOrbits₃
open Multiplicative AbsoluteGrothendieck.MarkedGraphOfGroups MulAut
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
theorem exists_padic_parametrization_cyc {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {U : MulAut Y.Q} (c : Continuous U) {x} {v : ℤ_[p]} (h : AbsoluteGrothendieck.MarkedGraphOfGroups.IsPadicPower₄ p x v (U x)) : ∃ ε : ℤ_[p] → Y.Q, (∀ a, a ∈ Cyc x ↔ ∃ s, ε s = a) ∧ (∀ s t, ε (s + t) = ε s * ε t) ∧ ∀ s, U (ε s) = ε (v * s) := by
  obtain ⟨e, ce, e1, -⟩ := id h
  have w : ∀ s, AbsoluteGrothendieck.MarkedGraphOfGroups.IsPadicPower₄ p x s (e (ofAdd s)) := fun s => ⟨e, ce, e1, rfl⟩
  exact ⟨fun s => e (ofAdd s), fun a => ⟨fun m => (exists_padicPower_of_mem_cyc (C.proP_surfaceGroup Y) m).imp fun s => padicPower_unique (w s), fun ⟨s, o⟩ => o ▸ power_mem_aux (w s)⟩, fun s t => map_mul e _ _, fun s => padicPower_unique (padicPower_trans h (padicPower_map U.toMonoidHom c (w s))) (w _)⟩
theorem fewFixedPointsSmallMass_of_hypothesis (f0 : F0) : FewFixedPointsSmallMass := by
  classical
  rintro p _ Y I u v x y μ - - nv ⟨hm, hx, hy⟩ - n n0
  obtain ⟨ε, a1, a2, a3⟩ := exists_padic_parametrization_cyc (C.continuous_coe_pow hm.1 n) (N.padicPower_mulAut_pow hm.1 hx n)
  obtain ⟨δ, b1, b2, b3⟩ := exists_padic_parametrization_cyc (C.continuous_coe_pow hm.1 n) (N.padicPower_mulAut_pow hm.1 hy n)
  have d : ∀ S z, z ∈ DoubleCosetsMeeting x y S ↔ ∃ i k, ∃ g ∈ S, z = ε i * g * δ k := fun S z => ⟨by
    rintro ⟨_, ⟨a, m, g, o, rfl⟩, b, l, rfl⟩
    obtain ⟨i, rfl⟩ := (a1 a).1 m
    obtain ⟨k, rfl⟩ := (b1 b).1 l
    exact ⟨i, k, g, o, rfl⟩, fun ⟨i, k, g, o, e⟩ => ⟨_, ⟨_, (a1 _).2 ⟨i, rfl⟩, g, o, rfl⟩, _, (b1 _).2 ⟨k, rfl⟩, e.symm⟩⟩
  have mv : ∀ {g i k}, (u ^ n) g = ε i * g * δ k → ∀ s t, (u ^ n) (ε s * g * δ t) = ε (i + ((v ^ n).1 - 1) * s) * (ε s * g * δ t) * δ (k + ((v ^ n).1 - 1) * t) := fun {g i k} e s t => by
    rw [map_mul, map_mul, e, a3, b3]
    simp only [← mul_assoc, ← a2]
    simp only [mul_assoc, ← b2]
    exact congrArg₂ (fun a b => ε a * (g * δ b)) (by ring) (by ring)
  have w : (v ^ n).1 - 1 ≠ 0 := fun z => nv (isOfFinOrder_iff_pow_eq_one.2 ⟨n, n0.bot_lt, Units.ext (sub_eq_zero.1 z)⟩)
  have dv : ∀ {i j : ℤ_[p]}, PadicInt.toZModPow ((v ^ n).1 - 1).valuation j = PadicInt.toZModPow _ i → ∃ s, j = i + ((v ^ n).1 - 1) * s := fun e =>
    (dvd_trans (by conv_lhs => rw [PadicInt.unitCoeff_spec w]
                   simp) (Ideal.mem_span_singleton.1 ((PadicInt.ker_toZModPow _).le ((map_sub _ _ _).trans (sub_eq_zero.2 e))))).imp fun s => eq_add_of_sub_eq'
  suffices ∃ T : Finset Y.Q, ∀ g, (∃ i k, (u ^ n) g = ε i * g * δ k) ↔ ∃ i k, ∃ f ∈ T, g = ε i * f * δ k from this.imp fun T h g => ((d _ _).trans (by simp)).trans ((h g).trans (d _ _).symm)
  choose! i k e using fun g (h : ∃ i k, (u ^ n) g = ε i * g * δ k) => h
  obtain ⟨T, t1, t2, t3⟩ := Set.Finite.exists_subset_finite_image_eq (f := fun g => (PadicInt.toZModPow ((v ^ n).1 - 1).valuation (i g), PadicInt.toZModPow ((v ^ n).1 - 1).valuation (k g))) (Set.toFinite _)
    (s := {g | ∃ i k, (u ^ n) g = ε i * g * δ k}) subset_rfl
  refine ⟨t2.toFinset, fun g => ⟨fun h => ?_, by rintro ⟨s, t, g, m, rfl⟩; exact ⟨_, _, mv (e g (t1 (t2.mem_toFinset.1 m))) s t⟩⟩⟩
  obtain ⟨f, m, z⟩ := t3.ge ⟨g, h, rfl⟩
  obtain ⟨s, hs⟩ := dv (congrArg Prod.fst z).symm
  obtain ⟨t, ht⟩ := dv (congrArg Prod.snd z).symm
  refine ⟨s, t, f, t2.mem_toFinset.2 m, mul_inv_eq_one.1 (f0 p Y _ _ _ (C.multiplier_Hm_mul (C.hasMultiplier_conj_one (ε (i g))⁻¹) (C.hasMultiplier_pow hm n)) (fun o => nv (((one_mul (_ : ℤ_[p]ˣ) ▸ o).of_pow n0).of_pow two_ne_zero)) ?_)⟩
  rw [mul_apply, map_mul (u ^ n), map_inv (u ^ n), mv (e f (t1 m)), ← hs, ← ht, e g h, conj_apply]; group
end ProPGrothendieck.SO.FiniteOrbits₃
