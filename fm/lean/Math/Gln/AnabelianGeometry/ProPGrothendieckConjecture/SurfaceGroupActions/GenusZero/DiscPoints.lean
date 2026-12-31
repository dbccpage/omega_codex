import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.Combined
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.KummerOrderMain

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open ProPGrothendieck.MarkedLine Polynomial IntermediateField LaurentSeries
open scoped PowerSeries
theorem exists_chart_at_rational_point {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] [Algebra.EssFiniteType K F] (d : Algebra.trdeg K F = 1) {O : ValuationSubring K} [IsDiscreteValuationRing O]
    {D : Set (ValuationSubring F)} (fd : D.Finite) {W} (wp : ProPGrothendieck.IsPlaceTrivialOnConstants K W) (wd : W ∉ D) (r : ∀ f ∈ W, ∃ c : K, HasValueAtPlace₄ W f c) :
    ∃ ε : F →ₐ[K] K⸨X⸩, ((∃ t, ε t = io O .X) ∧ ∀ f, ∃ a b, b ≠ 0 ∧ ε f * io O b = io O a) ∧ ∀ U, ProPGrothendieck.IsPlaceTrivialOnConstants K U → U ∈ D → ∃ f a, ε f = io O a ∧ f ∉ U := by
  obtain ⟨α, g, c, t0, t1, y1, g0, g1, s⟩ := exists_integral_plane_model_smooth_at_origin (O := O) wp d r
  have φc : ∀ a, bivariateEvalRingHom (.id O) 0 0 (C (C a)) = a := by simp
  obtain ⟨-, z, n, mw, lf⟩ := mem_valuationSubring_and_exists_fraction_at_point wp c g0 s φc (by simpa using t1) (by simpa using y1)
  have : ∀ U ∈ D, ∃ u v, bivariateEvalRingHom (.id O) 0 0 v ≠ 0 ∧ (U ≠ ⊤ → α u / α v ∉ U) := fun U m => by_contra fun o => by
    push Not at o
    exact wd (valuationSubring_eq_of_fractions_mem n (lf g1) (o 1 1 (by simp)).1 wp.1 (fun u v a => (o u v a).2) mw ▸ m)
  choose! u v v0 vU using this
  obtain ⟨e, e0, e2⟩ : ∃ e : O, e ≠ 0 ∧ ∀ U ∈ D, bivariateEvalRingHom (.id O) 0 0 (v U) ∣ e :=
    ⟨∏ U ∈ fd.toFinset, bivariateEvalRingHom (.id O) 0 0 (v U), Finset.prod_ne_zero_iff.2 fun U m => v0 U (by simpa using m),
      fun U m => Finset.dvd_prod_of_mem (fun U => bivariateEvalRingHom (.id O) 0 0 (v U)) (fd.mem_toFinset.2 m)⟩
  obtain ⟨b, hb⟩ : ∃ b, bivariateEvalRingHom (.id O) 0 0 (derivative g) = b := ⟨_, rfl⟩
  obtain ⟨ψ, ψc, ψt, ψg, ψd⟩ := exists_powerSeries_hom_parametrizing_plane_curve z hb e
  have b0 := hb ▸ g1
  have ij : Function.Injective (io O) := integralSeriesToLaurent_injective_of_valuationSubring
  have ic := integralSeriesToLaurent_C (O := O)
  obtain ⟨ε, hε⟩ := exists_ringHom_fraction_lift_of_ker_iff α ((io O).comp ψ) (fun P => by
    obtain ⟨u, v, r, k, o, w, q⟩ := exists_mul_eq_pow_mul_add_of_derivative_ne_zero φc z g1 P
    exact (map_eq_zero_iff_of_mul_eq_pow_mul_add n g0 (by simpa using t0) o w q).trans (map_eq_zero_iff_of_mul_eq_pow_mul_add (fun v o a => o (by simpa [(map_eq_zero_iff _ ij).1 a] using _root_.map_dvd PowerSeries.constantCoeff (ψd v))) (by simp [ψg])
      (by simp [ψt, ic, b0, e0, map_eq_zero_iff _ ij, PowerSeries.X_ne_zero]) o w q).symm) s
  simp only [RingHom.comp_apply] at hε
  have εc : ∀ x, ε (algebraMap K F x) = algebraMap K _ x := fun x => by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := O) x
    simp [← c, ← ic, hε, ψc]
  refine ⟨⟨ε, εc⟩, ⟨⟨α (C X) / α (C (C (b * (b * e)))), ?_⟩, fun f => ?_⟩, fun U pU m => ?_⟩
  · show ε _ = _
    rw [map_div₀, hε, hε, ψt, ψc, map_mul, mul_div_cancel_left₀ _ (by simp [ic, b0, e0])]
  · obtain ⟨P, Q, q, o⟩ := s f
    exact ⟨ψ P, ψ Q, fun a => q (ε.injective (by simp [hε, a])), by rw [← hε, ← hε, ← o, map_mul]; rfl⟩
  obtain ⟨e, rfl⟩ := e2 _ m
  obtain ⟨r, o⟩ := ψd (v U)
  obtain ⟨w, i⟩ := (PowerSeries.isUnit_iff_constantCoeff (φ := 1 + .C (b * e) * .X * r).2 (by simp)).exists_right_inv
  have v1 := v0 _ m
  refine ⟨α (C (C (bivariateEvalRingHom (.id O) 0 0 (v U)))) * (α (u U) / α (v U)), ψ (u U) * w, ?_, fun a => vU _ m pU.1 ?_⟩
  · show ε _ = _
    rw [map_mul, map_div₀, ← mul_div_assoc, div_eq_iff ((_root_.map_ne_zero ε).2 (n _ v1)), hε, hε, hε, ψc, ← map_mul, ← map_mul]
    simp only [map_mul] at o i
    congr 1
    linear_combination -(ψ (u U) * w) * o - ψ (u U) * .C (bivariateEvalRingHom (.id O) 0 0 (v U)) * i
  have := mul_mem (pU.2 _ (isAlgebraic_algebraMap (bivariateEvalRingHom (.id O) 0 0 (v U)).1).inv) a
  rwa [c, inv_mul_cancel_left₀ (by simpa using v1)] at this
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {F : IntermediateField K Ω} {O : ValuationSubring K} {ε : F →ₐ[K] K⸨X⸩}
  [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
theorem X_sub_C_dvd_iff_eval_eq_zero (ev : O⟦X⟧ →ₐ[O] O) (a : O⟦X⟧) : PowerSeries.X - .C (ev .X) ∣ a ↔ ev a = 0 := by
  have ec : ∀ a, ev (.C a) = a := ev.commutes
  refine ⟨by rintro ⟨b, rfl⟩; simp [ec], fun o => ?_⟩
  obtain ⟨P, w, w1, e⟩ := exists_polynomial_eq_mul_unit a
  have h1 : ev (P : O⟦X⟧) = P.eval (ev .X) := by
    simpa using (aeval_algHom_apply (ev.comp (coeToPowerSeries.algHom O)) X P).symm
  rw [e, map_mul, o, zero_mul] at h1
  obtain ⟨Q, q⟩ := dvd_iff_isRoot.2 h1.symm
  exact w1.dvd_mul_right.1 ⟨Q, by rw [← e]; simpa using congrArg (fun P : O[X] => (P : O⟦X⟧)) q⟩
theorem exists_place_of_disc_point {D} (ch : IsOpenDiscChart O ε) (cd : DiscMissesPlaces O ε D) (ev : O⟦X⟧ →ₐ[O] O) : ∃ U, LiesOverRationalPointOutside F D U ∧ ∀ (f : F) a, ε f = io O a → HasValueAtPlace₄ U f (ev a).1 := by
  have ec : ∀ a, ev (.C a) = a := ev.commutes
  have k := X_sub_C_dvd_iff_eval_eq_zero ev
  obtain ⟨t, ht⟩ := ch.1
  obtain ⟨g, hg⟩ : ∃ g, ε g = io O (.X - .C (ev .X)) := ⟨t - algebraMap K F (ev .X), by rw [map_sub, map_sub, ht, integralSeriesToLaurent_C, ε.commutes]⟩
  have q0 : (PowerSeries.X - .C (ev .X) : O⟦X⟧) ≠ 0 := fun e => by simpa using congrArg (PowerSeries.coeff 1) e
  generalize PowerSeries.X - PowerSeries.C (ev .X) = q at k hg q0
  have j : Prime q := ⟨q0, fun u => by simpa using (k 1).1 u.dvd, fun a b => by simp [k]⟩
  obtain ⟨U, u, l, b1, b2⟩ := exists_place_valuation_eq_one_of_not_dvd j (fun e e0 => by simpa [k, ec] using e0) hg
  have p0 := integralSeriesToLaurent_ne_zero q0
  have g0 : g ≠ 0 := (_root_.map_ne_zero ε).1 (hg ▸ p0)
  have dv : ∀ (f : F) a, ε (f * g) = io O (q * a) → ε f = io O a := fun f a e => by rwa [map_mul, map_mul, hg, mul_comm, mul_right_inj' p0] at e
  have lt : ∀ f : F, f.1 ∈ U → U.valuation (f * g :) < 1 := fun f m => by
    push_cast; rw [map_mul]; exact (mul_le_of_le_one_left' ((U.valuation_le_one_iff _).2 m)).trans_lt l
  have vl : ∀ (f : F) a, ε f = io O a → HasValueAtPlace₄ U f (ev a).1 := fun f a e => by
    obtain ⟨b, o⟩ := (k (a - .C (ev a))).2 (by simp [ec])
    have := lt _ (b1 _ b (dv ((f - algebraMap K F (ev a)) / g) b (by rw [div_mul_cancel₀ _ g0, ← o, map_sub, map_sub, e, integralSeriesToLaurent_C, ε.commutes])))
    rwa [div_mul_cancel₀ _ g0] at this
  have gm := b1 _ _ hg
  have id : ∀ f : F, f.1 ∈ U → ∀ n a, ε (f * g ^ n) = io O a → ∃ a, ε f = io O a := fun f m n => by
    induction n with
    | zero => exact fun a e => ⟨a, by simpa using e⟩
    | succ n i =>
      intro a e
      rw [pow_succ, ← mul_assoc] at e
      obtain ⟨b, rfl⟩ : q ∣ a := by_contra fun o => (b2 _ _ e o).not_lt (lt _ (mul_mem m (pow_mem gm n)))
      exact i b (dv _ _ e)
  refine ⟨U, ⟨u, fun x => let ⟨f, a, b, c⟩ := cd U u x; c (b1 f a b), fun f m w => ?_⟩, vl⟩
  obtain ⟨y, a, b, y0, c, d⟩ := exists_denominator_of_isOpenDiscChart ch ⟨f, m⟩
  obtain ⟨n, b, nb, rfl⟩ := WfDvdMonoid.max_power_factor' (a₀ := b) (by rintro rfl; simp [y0] at c) j.not_isUnit
  have e : ε (y / g ^ n) = io O b := by rw [map_div₀, c, map_pow, hg, map_mul, map_pow, mul_div_cancel_left₀ _ (pow_ne_zero _ p0)]
  obtain ⟨x, o⟩ := id (⟨f, m⟩ * (y / g ^ n)) (mul_mem w (b1 _ _ e)) n a (by rw [mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ g0), d])
  have b0 : (ev b).1 ≠ 0 := by simpa [k] using nb
  have := HasValueAtPlace₄.div (c := (ev x).1 / ev b) u (by rw [div_mul_cancel₀ _ b0]; exact vl _ _ o) (vl _ _ e) b0
  have y1 : ((y / g ^ n :) : Ω) ≠ 0 := by simp [y0, g0]
  exact ⟨_, by rwa [MulMemClass.coe_mul, mul_div_cancel_right₀ _ y1] at this⟩
end ProPGrothendieck.SurfaceGroupOuterActions.K
