import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.TowerStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HomConjecture.GaussPlace
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.ConstantsQuadraticExtension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.NumberFieldCase.AbsoluteForm.Embeddings

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine.G
open IntermediateField Polynomial ProPGrothendieck.FinitelyGeneratedFields NumberField
theorem exists_integer_denominator_of_mem_valuationSubring {k : Type} [Field k] [CharZero k] (W : ValuationSubring k) {x : k} (a : IsAlgebraic ℤ x) (m : x ∈ W) : ∃ u y : 𝓞 k, ¬ W.valuation (u : k) < 1 ∧ u * x = y := by
  obtain ⟨f, f0, e⟩ := a
  let q := f.primPart.map (Int.castRingHom k)
  have hq : q.eval x = 0 := (eval_map_algebraMap _ _).trans (aeval_primPart_eq_zero f0 e)
  have hc : ∀ i (U : ValuationSubring k), q.coeff i ∈ U := fun i U => by rw [coeff_map]; exact intCast_mem U _
  have hs := fun j U => eval_divX_iterate_mem_of_root₂ q x hq U (hc · U) j
  by_contra n
  have h1 : ∀ j, W.valuation ((divX^[j] q).eval x) < 1 := by
    rintro (_ | j)
    · simp [hq]
    · exact by_contra fun h => n ⟨⟨_, NumberFieldCase₂.W.isIntegral_int_of_forall_mem_valuationSubring (hs _)⟩, ⟨_, NumberFieldCase₂.W.isIntegral_int_of_forall_mem_valuationSubring fun U => sub_mem (hs j U) (hc j U)⟩, h, eval_divX_iterate_succ_mul q x j⟩
  let I := (IsLocalRing.maximalIdeal W).comap (Int.castRingHom W)
  refine (Ideal.comap_isPrime _ _ : I.IsPrime).ne_top (I.eq_top_of_isUnit_mem (Submodule.IsPrincipal.generator_mem I) (f.isPrimitive_primPart _ ((C_dvd_iff_dvd_coeff _ _).2 fun j =>
    (Submodule.IsPrincipal.mem_iff_generator_dvd I).1 ((W.valuation_lt_one_iff _).2 ?_))))
  have := W.valuation.map_sub_lt (h1 j) (show W.valuation ((divX^[j + 1] q).eval x * x) < 1 from map_mul W.valuation _ _ ▸ mul_lt_one_of_lt_of_le (h1 _) ((W.valuation_le_one_iff x).2 m))
  rwa [eval_divX_iterate_succ_mul, sub_sub_cancel, coeff_map] at this
theorem apply_mem_iff_of_inertia {Ω : Type} [Field Ω] {V : ValuationSubring Ω} (s : Ω ≃+* Ω) (i : ∀ a ∈ V, V.valuation (s a - a) < 1) (a : Ω) : s a ∈ V ↔ a ∈ V := ⟨fun m => by_contra fun n => by
    have l := (valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ V a⁻¹).2 (.inr (by rwa [inv_inv]))
    have := V.valuation.map_add_lt (i _ ((V.valuation_le_one_iff _).1 l.le)) l
    rw [sub_add_cancel, valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, map_inv₀, inv_inv, inv_eq_zero, map_eq_zero] at this
    exact this.elim (fun z => n (z ▸ zero_mem _)) (· m),
  fun m => by simpa using add_mem ((V.valuation_le_one_iff _).1 (i a m).le) m⟩
theorem exists_inertia_lift_over_place₂ {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {t : Ω} (n : Transcendental K t) (a1 : Algebra.IsAlgebraic K⟮t⟯ Ω) (W : ValuationSubring (algebraicClosure K Ω))
    (σ : algebraicClosure K Ω ≃+* algebraicClosure K Ω) (c : ∀ x, σ (algebraMap K _ x) = algebraMap K _ x) (i : ∀ x ∈ W, W.valuation (σ x - x) < 1) : ∃ (V : ValuationSubring Ω) (s : Ω ≃ₐ[K⟮t⟯] Ω),
      V.comap (algebraMap _ Ω) = W ∧ (t ∈ V ∧ t⁻¹ ∈ V ∧ (t - 1)⁻¹ ∈ V) ∧ (∀ z, s z.1 = (σ z).1) ∧ ∀ x ∈ V, V.valuation (s x - x) < 1 := by
  have : Normal K⟮t⟯ Ω := ⟨fun x => IsAlgClosed.splits _⟩
  have : IsGalois K⟮t⟯ Ω := {}
  obtain ⟨s, hs⟩ := gh_surj (algebraicClosure K Ω) K⟮t⟯ (algebraicClosure_adjoin_transcendental_eq_bot n) (.ofRingEquiv (f := σ) c)
  have sc : ∀ z, s z.1 = (σ z).1 := fun z => by rw [← restrictRestrictAlgEquivMapHom_apply _ K⟮t⟯ s z, hs]; rfl
  have le : K⟮t⟯ ≤ (algebraicClosure K Ω)⟮t⟯.restrictScalars K := adjoin_simple_le_iff.2 (mem_adjoin_simple_self (algebraicClosure K Ω) _)
  have : Algebra.IsAlgebraic (algebraicClosure K Ω)⟮t⟯ Ω := ⟨fun x => (a1.isAlgebraic x).tower_top_of_subalgebra_le le⟩
  obtain ⟨V, h, e, j, r⟩ := GaussPlace.gi (fun a => n (a.restrictScalars K)) W σ i s.toRingEquiv sc (s.commutes ⟨t, mem_adjoin_simple_self K t⟩)
  have y : ∀ (q : ℤ[X]) i, (q.map (Int.castRingHom _)).coeff i ∈ W := fun q i => by rw [coeff_map]; exact intCast_mem W _
  replace r := fun p q (m : q.Monic) => r _ _ (y p) (y q) (m.map _)
  exact ⟨V, .ofRingEquiv (f := h.toRingEquiv.trans s.toRingEquiv) fun x => (congrArg s (h.commutes ⟨x, le x.2⟩)).trans (s.commutes x), e,
    ⟨by simpa using r X 1 monic_one, by simpa using r 1 X monic_X, by simpa using r 1 (X - C 1) (monic_X_sub_C 1)⟩, fun z => (congrArg s (h.commutes (algebraMap _ _ z))).trans (sc z), j⟩
theorem inertiaLiftsToGaussPoint_holds : InertiaLiftsToGaussPoint := by
  intro p Ω _ _ _ t w σ n a m hp hσ
  obtain ⟨W, hW⟩ := NumberFieldCase₂.W.exists_valuationSubring_centre_eq_prime (algebraMap (𝓞 (algebraicClosure ℚ Ω)) (algebraicClosure ℚ Ω)) Subtype.val_injective w
  have k : ∀ b : 𝓞 (algebraicClosure ℚ Ω), W.valuation (σ b - b) < 1 := fun b => (hW _).2.2 (hσ b)
  obtain ⟨V, s, e, ⟨v1, v2, v3⟩, c, j⟩ := exists_inertia_lift_over_place₂ n a W σ.toRingEquiv (fun x => by simp) fun x o => by
    obtain ⟨u, y, b, c⟩ := exists_integer_denominator_of_mem_valuationSubring W ((isAlgebraic_algebraMap_iff (A := Ω) Subtype.val_injective).1 ((IsFractionRing.isAlgebraic_iff ℤ ℚ Ω).2 (mem_algebraicClosure_iff.1 x.2))) o
    have u1 : W.valuation (u : algebraicClosure ℚ Ω) = 1 := ((W.valuation_le_one_iff _).2 (hW u).1).eq_of_not_lt b
    have u2 : W.valuation (σ u) = 1 := by rw [← sub_add_cancel (σ u) u, W.valuation.map_add_eq_of_lt_right (u1 ▸ k u), u1]
    have := W.valuation.map_sub_lt (k y) (show W.valuation ((σ u - u) * x) < 1 by rw [map_mul]; exact mul_lt_one_of_lt_of_le (k u) ((W.valuation_le_one_iff _).2 o))
    rwa [← c, show σ (u * x) - u * x - (σ u - u) * x = σ u * (σ x - x) by simp only [map_mul]; ring, map_mul, u2, one_mul] at this
  have u : ∀ z : Ω, z ≠ 0 → z ∈ V → z⁻¹ ∈ V → V.valuation z = 1 := fun z a b c => ((V.valuation_le_one_iff _).2 b).eq_of_not_lt fun l => ((valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ V z).1 l).elim a (· c)
  have q := mt (hW p).2.1 hp
  rw [valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, not_or, not_not, map_natCast, ← e, ValuationSubring.mem_comap, map_inv₀, map_natCast, Nat.cast_eq_zero] at q
  refine ⟨V, s, ⟨?_, v1⟩, c, apply_mem_iff_of_inertia s.toRingEquiv j, j⟩
  rw [map_mul, map_mul, u _ (Nat.cast_ne_zero.2 q.1) (natCast_mem V p) q.2, u t (fun z => n (z ▸ isAlgebraic_zero)) v1 v2, Valuation.map_sub_swap,
    u (t - 1) (sub_ne_zero.2 fun z : t = 1 => n (z ▸ isAlgebraic_one)) (sub_mem v1 (one_mem _)) v3, mul_one, mul_one]
end ProPGrothendieck.FourPuncturedLine.G
