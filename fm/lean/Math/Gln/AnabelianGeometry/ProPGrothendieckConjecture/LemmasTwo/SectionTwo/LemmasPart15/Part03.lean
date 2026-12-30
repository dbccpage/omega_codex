import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart15.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.Density
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IwasawaAlgebraRigidity.TwistedRanks.FiniteModuleDual

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.G
open MvPowerSeries Multiplicative Filter Topology
open scoped MvPowerSeries.WithPiTopology Classical
variable {p : ℕ} [hp : Fact p.Prime] {ζ : ℂ_[p]} {N : ℕ}
theorem norm_div_pow_sub_one_lt_one_of_norm_eq (hζ : IsPrimitiveRoot ζ (p ^ (N + 1))) (n : ℕ) : ∀ x ∈ Subring.closure {ζ}, ∀ y ∈ Subring.closure {ζ}, ‖ζ - 1‖ ^ n < ‖x‖ → ‖x‖ = ‖y‖ → ‖(x / y) ^ (p - 1) - 1‖ < 1 := by
  have π0 : ζ - 1 ≠ 0 := sub_ne_zero.2 (hζ.ne_one (Nat.one_lt_pow (Nat.succ_ne_zero N) hp.out.one_lt))
  induction n with
  | zero => intro x hx y _ l _; exact absurd (norm_le_one_of_mem_closure_singleton₂ (norm_root_of_unity_le_one hζ) x hx) (not_le.2 (by simpa using l))
  | succ n ih =>
    intro x hx y hy l e
    rcases (norm_le_one_of_mem_closure_singleton₂ (norm_root_of_unity_le_one hζ) x hx).lt_or_eq with s | s
    · obtain ⟨x', hx', rfl⟩ := exists_eq_zeta_sub_one_mul_of_norm_lt_one hζ hx s
      obtain ⟨y', hy', rfl⟩ := exists_eq_zeta_sub_one_mul_of_norm_lt_one hζ hy (e ▸ s)
      rw [mul_div_mul_left _ _ π0]
      refine ih x' hx' y' hy' ?_ ?_
      · rw [norm_mul, pow_succ'] at l; exact lt_of_mul_lt_mul_left l (norm_nonneg _)
      · rw [norm_mul, norm_mul] at e; exact mul_left_cancel₀ (norm_ne_zero_iff.2 π0) e
    · rw [div_pow, div_eq_mul_inv]; exact padicComplex_norm_mul_sub_one_lt_one (norm_pow_pred_sub_one_lt_one hζ hx s) (padicComplex_norm_inv_sub_one_lt_one (norm_pow_pred_sub_one_lt_one hζ hy (e ▸ s)))
theorem norm_div_pow_sub_one_lt_one_of_pow_eq (hζ : IsPrimitiveRoot ζ (p ^ (N + 1))) {x y : ℂ_[p]} (hx : x ∈ closure (Subring.closure {ζ} : Set ℂ_[p])) (hy : y ∈ closure (Subring.closure {ζ} : Set ℂ_[p])) (y0 : y ≠ 0)
    {n : ℕ} (n0 : n ≠ 0) (e : x ^ n = y ^ n) : ‖(x / y) ^ (p - 1) - 1‖ < 1 := by
  have ne : ‖x‖ = ‖y‖ := (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) n0).1 (by rw [← norm_pow, e, norm_pow])
  have x0 : x ≠ 0 := norm_ne_zero_iff.1 (ne ▸ norm_ne_zero_iff.2 y0)
  obtain ⟨a, ha, da⟩ := Metric.mem_closure_iff.1 hx ‖x‖ (norm_pos_iff.2 x0)
  obtain ⟨b, hb, db⟩ := Metric.mem_closure_iff.1 hy ‖y‖ (norm_pos_iff.2 y0)
  rw [dist_eq_norm] at da db
  have A := padicComplex_norm_div_sub_one_lt_one x0 da
  have B := padicComplex_norm_div_sub_one_lt_one y0 db
  have na : ‖a‖ = ‖x‖ := by have := IR.norm_eq_one_of_norm_sub_one_lt_one A; rwa [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 x0)] at this
  have nb : ‖b‖ = ‖y‖ := by have := IR.norm_eq_one_of_norm_sub_one_lt_one B; rwa [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 y0)] at this
  have a0 : a ≠ 0 := norm_ne_zero_iff.1 (na ▸ norm_ne_zero_iff.2 x0)
  have b0 : b ≠ 0 := norm_ne_zero_iff.1 (nb ▸ norm_ne_zero_iff.2 y0)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 a0) (norm_zeta_sub_one_lt_one hζ)
  have R := norm_div_pow_sub_one_lt_one_of_norm_eq hζ k a ha b hb hk (na.trans (ne.trans nb.symm))
  have : x / y = a / b * (b / y * (a / x)⁻¹) := by field_simp
  rw [this, mul_pow]
  exact padicComplex_norm_mul_sub_one_lt_one R (norm_pow_sub_one_lt_one₆ (padicComplex_norm_mul_sub_one_lt_one B (padicComplex_norm_inv_sub_one_lt_one A)) _)
theorem eval_mvPowerSeries_mem_closed_subring {I : Type} (S : Subring ℂ_[p]) (c : IsClosed (S : Set ℂ_[p])) (e : MvPowerSeries I ℤ_[p] →+* ℂ_[p]) (ce : Continuous e) (h : ∀ i, e (X i) ∈ S) (f) : e f ∈ S := by
  refine DenseRange.induction_on (p := fun f => e f ∈ S) WithPiTopology.denseRange_toMvPowerSeries f (c.preimage ce) fun P => ?_
  induction P using MvPolynomial.induction_on with
  | C z =>
    rw [MvPolynomial.coe_C]
    exact PadicInt.denseRange_intCast.induction_on (p := fun z => e (C z) ∈ S) z (c.preimage (ce.comp WithPiTopology.continuous_C)) (fun n => by simp)
  | add _ _ s t => simpa using add_mem s t
  | mul_X _ i s => simpa using mul_mem s (h i)
section
variable {h : ℕ} {χ : PadicCoordinateGroup p h →* MvPowerSeries (Fin h) ℤ_[p]} (un : IsUniversalCharacter₃ χ) {ω : PadicCoordinateGroup p h →* ℂ_[p]} (lc : IsLocallyConstant ω) {e : MvPowerSeries (Fin h) ℤ_[p] →+* ℂ_[p]} (ce : Continuous e)
  (ee : e.toMonoidHom.comp χ = ω)
include un ee
theorem one_add_eval_X_eq_omega_single (i : Fin h) : 1 + e (X i) = ω (ofAdd (Pi.single i 1)) := by
  rw [← map_one e, ← map_add, ← un.2 i, ← ee]; rfl
include lc ce
theorem exists_primitiveRoot_mem_closure : ∃ (N : ℕ) (ζ : ℂ_[p]), IsPrimitiveRoot ζ (p ^ (N + 1)) ∧ ∀ f, e f ∈ closure (Subring.closure {ζ} : Set ℂ_[p]) := by
  choose k hk using fun i : Fin h => VirtuallySolubleAction.mk_or lc (ofAdd (Pi.single i 1))
  obtain ⟨ζ, hζ⟩ := SurfaceGroupOuterActions.C.exists_isPrimitiveRoot_prime_pow₄ (p := p) (∑ i, k i + 1)
  refine ⟨_, ζ, hζ, eval_mvPowerSeries_mem_closed_subring (Subring.closure {ζ}).topologicalClosure (Subring.isClosed_topologicalClosure _) e ce fun i => ?_⟩
  have o : ω (ofAdd (Pi.single i 1)) ^ p ^ (∑ i, k i + 1) = 1 := by
    obtain ⟨d, hd⟩ := pow_dvd_pow p ((Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (Nat.le_add_right _ 1))
    rw [hd, pow_mul, hk, one_pow]
  obtain ⟨t, -, ht⟩ := hζ.eq_pow_of_pow_eq_one o
  rw [eq_sub_of_add_eq' (one_add_eval_X_eq_omega_single un ee i), ← ht]
  have z : ζ ∈ Subring.closure {ζ} := Subring.subset_closure rfl
  exact Subring.le_topologicalClosure (Subring.closure {ζ}) (sub_mem (pow_mem z t) (one_mem _))
theorem exists_rootOfUnity_pow_eq_mul_pow_of_pow_eq (u v : MvPowerSeries (Fin h) ℤ_[p]) {n : ℕ} (n0 : n ≠ 0) (E : e u ^ n = e v ^ n) : ∃ (ξ : ℂ_[p]) (j : ℕ), ξ ^ p ^ j = 1 ∧ e u ^ (p - 1) = ξ * e v ^ (p - 1) := by
  have p1 : p - 1 ≠ 0 := by have := hp.out.two_le; omega
  by_cases v0 : e v = 0
  · have u0 : e u = 0 := by rw [v0, zero_pow n0] at E; exact (pow_eq_zero_iff n0).1 E
    exact ⟨1, 0, by simp, by rw [u0, v0, zero_pow p1]; simp⟩
  obtain ⟨N, ζ, hζ, m⟩ := exists_primitiveRoot_mem_closure un lc ce ee
  have T := norm_div_pow_sub_one_lt_one_of_pow_eq hζ (m u) (m v) v0 n0 E
  obtain ⟨j, hj⟩ := FreeQuotientUniqueCurveFinGen.exists_pow_prime_pow_eq_one_of_norm_sub_one_lt (p := p) (Nat.pos_of_ne_zero n0)
  refine ⟨(e u / e v) ^ (p - 1), j, hj _ T ?_, ?_⟩
  · rw [← pow_mul, mul_comm, pow_mul, div_pow, E, div_self (pow_ne_zero _ v0), one_pow]
  · rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ v0)]
end
theorem eval_comp_mem_ch {I : Type} [Fintype I] {χ : Multiplicative (I → ℤ_[p]) →* MvPowerSeries I ℤ_[p]} (c : Continuous χ) (hχ : ∀ i, χ (ofAdd (Pi.single i 1)) = 1 + X i) {ev : MvPowerSeries I ℤ_[p] →+* ℂ_[p]}
    (ce : Continuous ev) (h : ∀ i, ∃ n, (1 + ev (X i)) ^ p ^ n = 1) : ev.toMonoidHom.comp χ ∈ VirtuallySolubleAction.FiniteOrderCharacters₂ p _ := by
  choose k hk using h
  have cΨ : Continuous (ev.toMonoidHom.comp χ) := ce.comp c
  have o : ∀ y, (ev.toMonoidHom.comp χ) y ^ p ^ (∑ i, k i) = 1 := VirtuallySolubleAction.mem_closed_submonoid_of_single_mem (((powMonoidHom (p ^ ∑ i, k i)).comp (ev.toMonoidHom.comp χ)).eqLocusM 1) (isClosed_eq (cΨ.pow _) continuous_const) fun i => by
    obtain ⟨d, hd⟩ := pow_dvd_pow p (Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    change ev (χ _) ^ _ = 1
    rw [hχ, map_add, map_one, hd, pow_mul, hk, one_pow]
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_
  have pp : 0 < ‖(p : ℂ_[p])‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 hp.out.ne_zero)
  filter_upwards [cΨ.continuousAt.eventually (Metric.ball_mem_nhds _ pp)] with z hz
  by_contra ne
  have ny := IR.norm_eq_one_of_norm_sub_one_lt_one (VirtuallySolubleAction.mk_lt (o y))
  have y0 : (ev.toMonoidHom.comp χ) y ≠ 0 := norm_pos_iff.1 (ny ▸ one_pos)
  have := VirtuallySolubleAction.mk_lo _ (z := (ev.toMonoidHom.comp χ) z / (ev.toMonoidHom.comp χ) y) (by rw [div_pow, o, o, div_one]) (fun q => ne ((div_eq_one_iff_eq y0).1 q))
  rw [div_sub_one y0, norm_div, ny, div_one] at this
  exact (mem_ball_iff_norm.1 hz).not_ge this
end ProPGrothendieck.MotivicMarkedExtensions.G
