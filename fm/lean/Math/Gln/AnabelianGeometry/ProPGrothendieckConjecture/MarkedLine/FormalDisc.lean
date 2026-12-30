import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.PlaceRestriction

noncomputable section
namespace ProPGrothendieck.MarkedLine
open Polynomial IntermediateField LaurentSeries
open scoped PowerSeries
theorem map_eq_zero_iff_of_mul_eq_pow_mul_add {A B F : Type} [CommRing A] [CommRing B] [Field F] {φ : A →+* B} {α : A →+* F} {g τ P u v r : A} {k : ℕ} (n : ∀ v, φ v ≠ 0 → α v ≠ 0) (g0 : α g = 0) (t : α τ ≠ 0)
    (o : φ v ≠ 0) (z : u = 0 ∨ φ u ≠ 0) (e : v * P = τ ^ k * u + g * r) : α P = 0 ↔ u = 0 := by
  replace e := congrArg α e
  exact ⟨fun a => z.resolve_right fun b => by simp [a, g0, t, n _ b] at e, by rintro rfl; simpa [g0, n _ o] using e⟩
theorem exists_discChart_hasValueAtPlace {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] [Algebra.EssFiniteType K F] (d : Algebra.trdeg K F = 1) {O : ValuationSubring K} [IsDiscreteValuationRing O]
    (hev : ∀ s : O, ¬ IsUnit s → ∃ ev : O⟦X⟧ →ₐ[O] O, ev .X = s) {D : Set (ValuationSubring F)} (fd : D.Finite) {V : ℕ → ValuationSubring F} {W} (wp : IsPlaceTrivialOnConstants K W) (vp : ∀ m, IsPlaceTrivialOnConstants K (V m)) (wd : W ∉ D)
    (r : ∀ f ∈ W, ∃ c : K, HasValueAtPlace₄ W f c) (vi : V.Injective) (sm : ∀ (f : F) (d : O), d ≠ 0 → HasValueAtPlace₄ W f (0 : K) → ∀ᶠ m in Filter.atTop, ∃ x : O, ¬ IsUnit x ∧ HasValueAtPlace₄ (V m) f (d * x).1) :
    ∃ (ε : F →ₐ[K] K⸨X⸩) (N : ℕ) (ev : ℕ → O⟦X⟧ →ₐ[O] O), ((∃ t, ε t = io O .X) ∧ ∀ f, ∃ a b, b ≠ 0 ∧ ε f * io O b = io O a) ∧ (∀ U, IsPlaceTrivialOnConstants K U → U ∈ D → ∃ f a, ε f = io O a ∧ f ∉ U) ∧
      Set.InjOn ev (Set.Ici N) ∧ ∀ m ≥ N, ∀ f a, ε f = io O a → HasValueAtPlace₄ (V m) f (ev m a).1 := by
  obtain ⟨α, g, c, t0, t1, y1, g0, g1, s⟩ := exists_integral_plane_model_smooth_at_origin (O := O) wp d r
  have φc : ∀ a, bivariateEvalRingHom (.id O) 0 0 (C (C a)) = a := by simp
  obtain ⟨-, z, n, mw, lf⟩ := mem_valuationSubring_and_exists_fraction_at_point wp c g0 s φc (by simpa using t1) (by simpa using y1)
  have : ∀ U ∈ D, ∃ u v, bivariateEvalRingHom (.id O) 0 0 v ≠ 0 ∧ (U ≠ ⊤ → α u / α v ∉ U) := fun U m => by_contra fun o => by
    push Not at o
    exact wd (valuationSubring_eq_of_fractions_mem n (lf g1) (o 1 1 (by simp)).1 wp.1 (fun u v a => (o u v a).2) mw ▸ m)
  choose! u v v0 vU using this
  obtain ⟨e, e0, e1, e2⟩ : ∃ e : O, e ≠ 0 ∧ ¬ IsUnit e ∧ ∀ U ∈ D, bivariateEvalRingHom (.id O) 0 0 (v U) ∣ e := by
    obtain ⟨π, i⟩ := IsDiscreteValuationRing.exists_irreducible O
    exact ⟨π * ∏ U ∈ fd.toFinset, bivariateEvalRingHom (.id O) 0 0 (v U), mul_ne_zero i.ne_zero (Finset.prod_ne_zero_iff.2 fun U m => v0 U (by simpa using m)),
      mt isUnit_of_mul_isUnit_left i.1, fun U m => (Finset.dvd_prod_of_mem (fun U => bivariateEvalRingHom (.id O) 0 0 (v U)) (fd.mem_toFinset.2 m)).mul_left _⟩
  obtain ⟨b, hb⟩ : ∃ b, bivariateEvalRingHom (.id O) 0 0 (derivative g) = b := ⟨_, rfl⟩
  obtain ⟨ψ, ψc, ψt, ψg, ψd⟩ := exists_powerSeries_hom_parametrizing_plane_curve z hb e
  have b0 := hb ▸ g1
  have ij : Function.Injective (io O) := fun _ _ h => PowerSeries.map_injective O.subtype Subtype.val_injective (HahnSeries.ofPowerSeries_injective (Γ := ℤ) h)
  have ic : ∀ a : O, io O (.C a) = algebraMap K _ a := fun a => by simp [io, algebraMap_apply]
  obtain ⟨ε, hε⟩ := exists_ringHom_fraction_lift_of_ker_iff α ((io O).comp ψ) (fun P => by
    obtain ⟨u, v, r, k, o, w, q⟩ := exists_mul_eq_pow_mul_add_of_derivative_ne_zero φc z g1 P
    exact (map_eq_zero_iff_of_mul_eq_pow_mul_add n g0 (by simpa using t0) o w q).trans (map_eq_zero_iff_of_mul_eq_pow_mul_add (fun v o a => o (by simpa [(map_eq_zero_iff _ ij).1 a] using _root_.map_dvd PowerSeries.constantCoeff (ψd v))) (by simp [ψg])
      (by simp [ψt, ic, b0, e0, map_eq_zero_iff _ ij, PowerSeries.X_ne_zero]) o w q).symm) s
  simp only [RingHom.comp_apply] at hε
  have εc : ∀ x, ε (algebraMap K F x) = algebraMap K _ x := fun x => by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := O) x
    simp [← c, ← ic, hε, ψc]
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 ((sm _ (b * (b * e)) (by simp [b0, e0]) t1).and (sm _ (b * e) (by simp [b0, e0]) y1))
  have : ∀ m, ∃ ev : O⟦X⟧ →ₐ[O] O, N ≤ m → ev (ψ (derivative g)) ≠ 0 ∧ HasValueAtPlace₄ (V m) (α (C X)) (ev (ψ (C X))).1 ∧
      HasValueAtPlace₄ (V m) (α X) (ev (ψ X)).1 := fun m => (em (N ≤ m)).elim (fun l => by
    obtain ⟨⟨x, x1, x2⟩, y, -, y2⟩ := hN m l
    obtain ⟨ev, rfl⟩ := hev x x1
    have ec : ∀ a, ev (.C a) = a := ev.commutes
    have d : ∀ P, ev (ψ P) - bivariateEvalRingHom (.id O) 0 0 P ∈ Ideal.span {b * e} := fun P => Ideal.mem_span_singleton.2 (dvd_of_mul_right_dvd (by simpa only [map_mul ev, map_sub, ec] using _root_.map_dvd ev (ψd P)))
    have := derivative_ne_zero_and_root_unique (φ := ev.toRingHom.comp ψ) (ψ := bivariateEvalRingHom (.id O) (b * (b * e) * ev .X) (b * e * y)) (by simp [ψc, ec]) (by simp) φc _ (by simp [ψg])
      (mem_valuationSubring_and_exists_fraction_at_point (vp m) c g0 s (by simp) (by simpa using x2) (by simpa using y2)).2.1 (fun o => e1 (isUnit_of_dvd_one ((mul_dvd_mul_iff_left b0).1 (by simpa [hb, Ideal.mem_span_singleton] using o))))
      (by simp [ψt, ec]) (d _) (d _) (by simp [Ideal.mem_span_singleton])
    exact ⟨ev, fun _ => ⟨this.1, by simpa [ψt, ec] using x2, (show _ = ev (ψ X) from this.2) ▸ by simpa using y2⟩⟩) fun l => ⟨(hev e e1).choose, (l · |>.elim)⟩
  choose ev hv using this
  have ec : ∀ m a, ev m (.C a) = a := fun m => (ev m).commutes
  have A := fun m l => mem_valuationSubring_and_exists_fraction_at_point (vp m) c g0 s (φ := (ev m).toRingHom.comp ψ) (by simp [ψc, ec]) (hv m l).2.1 (hv m l).2.2
  refine ⟨⟨ε, εc⟩, N, ev, ⟨⟨α (C X) / α (C (C (b * (b * e)))), ?_⟩, fun f => ?_⟩, fun U pU m => ?_, fun m l k l' q => vi (valuationSubring_eq_of_fractions_mem (A m l).2.2.1 ((A m l).2.2.2.2 (hv m l).1)
    (vp m).1 (vp k).1 (A m l).2.2.2.1 (q ▸ (A k l').2.2.2.1)), fun m l f a (q : ε f = _) => ?_⟩
  · show ε _ = _
    rw [map_div₀, hε, hε, ψt, ψc, map_mul, mul_div_cancel_left₀ _ (by simp [ic, b0, e0])]
  · obtain ⟨P, Q, q, o⟩ := s f
    exact ⟨ψ P, ψ Q, fun a => q (ε.injective (by simp [hε, a])), by rw [← hε, ← hε, ← o, map_mul]; rfl⟩
  · obtain ⟨e, rfl⟩ := e2 _ m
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
  obtain ⟨u, v, k, o, w, r⟩ := (A m l).2.2.2.2 (hv m l).1 f
  have t := congrArg ε r
  rw [map_mul, q, hε, hε, ← map_mul] at t
  replace t := congrArg (ev m) (ij t)
  cases k with
  | succ k => exact (w.resolve_left k.succ_ne_zero (by simpa [ψc, ec] using t.symm)).elim
  | zero =>
  rw [pow_zero, one_mul] at r t
  rw [eq_div_of_mul_eq ((A m l).2.2.1 v o) r]
  exact HasValueAtPlace₄.div (vp m) (by simpa [← t] using (A m l).1 u) ((A m l).1 v) (by simpa using o)
theorem discChartExists_of_rationalPointDecomposition : PowerDivisibleElementsFinite → RationalPointDecomposition → DiscChartExists := by
  intro ok _ p _ K Ω _ _ _ _ _ _ F D O cv hO V W lm
  obtain ⟨_, -, hev, -⟩ := (ok p K).2.2 O hO
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have := cv.2.2.2.1
  have : Algebra.EssFiniteType K F := essFiniteType_iff.2 cv.1
  obtain ⟨ε, N, ev, a, b, c, d⟩ := exists_discChart_hasValueAtPlace cv.2.1 (fun s o => (hev s o).exists) cv.2.2.2.2 ((place_comap_and_hasValueAtPlace_comap_iff F W).1 lm.2.1.1) (fun m => (place_comap_and_hasValueAtPlace_comap_iff F (V m)).1 (lm.1 m).1) lm.2.1.2.1
    (fun f m => (lm.2.1.2.2 f f.2 m).imp fun c => ((place_comap_and_hasValueAtPlace_comap_iff F W).2 f c).2) lm.2.2.1 fun f d d0 l => by
    replace d0 : d.1 ≠ 0 := by simpa using d0
    refine (lm.2.2.2 f f.2 (by simpa [HasValueAtPlace₄] using ((place_comap_and_hasValueAtPlace_comap_iff F W).2 f 0).1 l) _ (norm_pos_iff.2 d0)).mono fun m ⟨x, a, b⟩ => ?_
    rw [← div_lt_one (norm_pos_iff.2 d0), ← norm_div] at a
    refine ⟨⟨x / d, (hO _).2 a.le⟩, fun i => ?_, ((place_comap_and_hasValueAtPlace_comap_iff ..).2 ..).2 (by simpa [HasValueAtPlace₄, mul_div_cancel₀ _ d0] using b)⟩
    obtain ⟨w, i⟩ := i.exists_right_inv
    have := mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) a ((hO _).1 w.2)
    rw [← norm_mul, show x / d * w = 1 from congrArg Subtype.val i] at this
    simp at this
  exact ⟨ε, N, ev, a, fun U u => b _ ((place_comap_and_hasValueAtPlace_comap_iff F U).1 u), c, fun m l f x e => ((place_comap_and_hasValueAtPlace_comap_iff F _).2 ..).1 (d m l f x e)⟩
end ProPGrothendieck.MarkedLine
