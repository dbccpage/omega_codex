import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine

noncomputable section
namespace ProPGrothendieck.MarkedLine
open PowerSeries IsLocalRing

theorem existsUnique_powerSeries_algHom_X_eq {A : Type} [CommRing A] [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A] (s : A) (hs : ¬ IsUnit s) :
    ∃! ev : A⟦X⟧ →ₐ[A] A, ev X = s := by
  have H : (Polynomial.X - Polynomial.C s).IsDistinguishedAt (maximalIdeal A) := by
    refine ⟨⟨fun {n} hn => ?_⟩, Polynomial.monic_X_sub_C s⟩
    rw [Polynomial.natDegree_X_sub_C, Nat.lt_one_iff] at hn
    subst hn
    simpa using hs
  let φ := H.algEquivQuotient.symm.trans (Polynomial.quotientSpanXSubCAlgEquiv s)
  have hg : ((Polynomial.X - Polynomial.C s : Polynomial A) : A⟦X⟧) = X - algebraMap A _ s := by
    simp [PowerSeries.algebraMap_apply]
  let ev : A⟦X⟧ →ₐ[A] A := φ.toAlgHom.comp (Ideal.Quotient.mkₐ A _)
  have hk : ∀ a, ev a = 0 ↔ X - algebraMap A _ s ∣ a := fun a => by
    rw [← hg, ← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
    exact map_eq_zero_iff φ φ.injective
  refine ⟨ev, ?_, fun e he => AlgHom.ext fun a => ?_⟩
  · have := (hk _).2 dvd_rfl
    rwa [map_sub, AlgHom.commutes, sub_eq_zero] at this
  · obtain ⟨q, hq⟩ := (hk (a - algebraMap A _ (ev a))).1 (by rw [map_sub, AlgHom.commutes]; simp)
    have := congrArg e hq
    rw [map_mul, map_sub, map_sub, AlgHom.commutes, AlgHom.commutes, he] at this
    simpa [sub_eq_zero] using this

theorem not_isUnit_algHom_powerSeries_X {A : Type} [CommRing A] [Nontrivial A] (e : A⟦X⟧ →ₐ[A] A) : ¬ IsUnit (e X) := fun h => by
  have : IsUnit (algebraMap A A⟦X⟧ (e X) - X) := by simpa [isUnit_iff_constantCoeff, PowerSeries.algebraMap_apply] using h
  have := this.map e
  rw [map_sub, AlgHom.commutes] at this
  simp at this

theorem finite_setOf_powerSeries_algHom_eq_zero {A : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [IsAdicComplete (maximalIdeal A) A] (a : A⟦X⟧) (ha : a ≠ 0) :
    {ev : A⟦X⟧ →ₐ[A] A | ev a = 0}.Finite := by
  classical
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := (wellFounded_dvdNotUnit (α := A)).has_min (Set.range fun k => coeff k a) (Set.range_nonempty _)
  have hd : ∀ k, coeff n a ∣ coeff k a := fun k => by
    by_contra h
    exact hn _ ⟨k, rfl⟩ (dvdNotUnit_of_dvd_of_not_dvd ((ValuationRing.dvd_total _ _).resolve_left h) h)
  choose b hb using hd
  have hab : a = algebraMap A _ (coeff n a) * mk b := by
    ext k
    rw [PowerSeries.algebraMap_apply, coeff_C_mul, coeff_mk]
    exact hb k
  have hc : coeff n a ≠ 0 := fun h => ha (by rw [hab, h]; simp)
  have hb1 : b n = 1 := mul_left_cancel₀ hc (by rw [← hb, mul_one])
  obtain ⟨f, h, H⟩ := (mk b).exists_isWeierstrassFactorization fun h0 => by
    have := congrArg (coeff n) h0
    simp [hb1] at this
  refine Set.Finite.of_finite_image (f := fun e => e X) ((f.roots.toFinset.finite_toSet).subset ?_)
    fun e _ e' _ h => (existsUnique_powerSeries_algHom_X_eq _ (not_isUnit_algHom_powerSeries_X e')).unique h rfl
  rintro _ ⟨e, he, rfl⟩
  have h1 : e (f : A⟦X⟧) = f.eval (e X) := by
    have := Polynomial.aeval_algHom_apply (e.comp (Polynomial.coeToPowerSeries.algHom A)) Polynomial.X f
    simpa using this.symm
  have he : e a = 0 := he
  rw [hab, H.eq_mul, map_mul, map_mul, AlgHom.commutes, h1] at he
  simpa [hc, H.isDistinguishedAt.monic.ne_zero, (H.isUnit.map e).ne_zero] using he

theorem finite_infinitely_p_divisible {A : Type} [CommRing A] [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A] [Finite (ResidueField A)] (p : ℕ) [Fact p.Prime]
    (hp : (p : A) ∈ maximalIdeal A) : {c : A | ∀ m, ∃ d, d ^ p ^ m = c}.Finite := by
  have : CharP (ResidueField A) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
    rw [← map_natCast (residue A), residue_eq_zero_iff]; exact hp)
  refine Set.Finite.of_finite_image (f := residue A) (Set.toFinite _) fun c hc c' hc' h => ?_
  rw [← sub_eq_zero]
  refine IsHausdorff.haus' (I := maximalIdeal A) _ fun m => ?_
  obtain ⟨d, rfl⟩ := hc m
  obtain ⟨d', rfl⟩ := hc' m
  have h2 : d ≡ d' [SMOD maximalIdeal A] := by
    rw [SModEq.sub_mem, ← residue_eq_zero_iff, map_sub]
    refine pow_eq_zero_iff (pow_ne_zero m (Fact.out : p.Prime).ne_zero) |>.1 ?_
    rw [sub_pow_char_pow, ← map_pow, ← map_pow, h, sub_self]
  have := SModEq.sub_mem.1 (SModEq.pow_pow_add_one hp h2 m)
  simpa [SModEq.zero] using Ideal.pow_le_pow_right m.le_succ this

open scoped NormedField Pointwise in
theorem isDiscreteValuationRing_isAdicComplete_finite_residue (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [ProperSpace K] (O : ValuationSubring K) (hO : ∀ c, c ∈ O ↔ ‖c‖ ≤ 1) :
    IsDiscreteValuationRing O ∧ IsAdicComplete (maximalIdeal O) O ∧ Finite (ResidueField O) := by
  have hc : CompactSpace O := isCompact_iff_compactSpace.mp (by
    convert isCompact_closedBall (0 : K) 1 using 1
    ext c; simpa using hO c)
  have h : IsDiscreteValuationRing O ∧ Finite (ResidueField O) := by
    obtain rfl : O = (NormedField.valuation (K := K)).valuationSubring := by
      ext c; rw [hO]; exact Valued.integer.mem_iff.symm
    let : (Valued.v : Valuation K NNReal).RankOne := inferInstanceAs (NormedField.valuation (K := K)).RankOne
    exact (Valued.integer.compactSpace_iff_completeSpace_and_isDiscreteValuationRing_and_finite_residueField.mp hc).2
  obtain ⟨h1, h2⟩ := h
  have : IsTopologicalRing O := inferInstanceAs (IsTopologicalRing O.toSubring)
  refine ⟨h1, { prec' := fun f hf => ?_ }, h2⟩
  let S n : Set O := f n +ᵥ ((maximalIdeal O ^ n : Ideal O) : Set O)
  have hS n : S (n + 1) ⊆ S n := by
    apply (Set.vadd_set_subset_vadd_set_iff.mpr (Ideal.pow_le_pow_right n.le_succ)).trans
    simpa [S] using (hf n.le_succ).symm
  have h n : IsClosed (S n) := (IsNoetherianRing.isClosed_ideal (maximalIdeal O ^ n)).vadd (f n)
  obtain ⟨L, hL⟩ := (h 0).isCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S hS (by simp [S]) h
  refine ⟨L, fun n => ?_⟩
  obtain ⟨y, hy, rfl⟩ := Set.mem_iInter.mp hL n
  simpa [SModEq.sub_mem] using hy

theorem powerDivisibleElementsFinite_holds : PowerDivisibleElementsFinite := by
  intro p _ K nK _ _
  have hp : ‖(p : K)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap']; exact Padic.norm_p_lt_one
  have hp0 : (p : K) ≠ 0 := by
    rw [← map_natCast (algebraMap ℚ_[p] K), map_ne_zero]; exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hi : 1 < ‖(p : K)⁻¹‖ := by rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.2 hp0)).2 hp
  have := IsUltrametricDist.of_normedAlgebra ℚ_[p] (L := K)
  have : ProperSpace K := FiniteDimensional.proper ℚ_[p] K
  let : NontriviallyNormedField K := { nK with non_trivial := ⟨_, hi⟩ }
  have hO : ∃ O : ValuationSubring K, ∀ c, c ∈ O ↔ ‖c‖ ≤ 1 :=
    ⟨(NormedField.valuation (K := K)).valuationSubring, fun _ => Valued.integer.mem_iff⟩
  refine ⟨?_, hO, fun O hO => ?_⟩
  · obtain ⟨O, hO⟩ := hO
    obtain ⟨_, _, _⟩ := isDiscreteValuationRing_isAdicComplete_finite_residue K O hO
    have hf := (finite_infinitely_p_divisible (A := O) p fun h => by
      obtain ⟨u, hu⟩ := h.exists_right_inv
      have h1 : (p : K) * u = 1 := by simpa using congrArg (fun z : O => (z : K)) hu
      rw [← eq_inv_of_mul_eq_one_right h1] at hi
      exact hi.not_ge ((hO _).1 u.2)).image O.subtype
    have key : ∀ c ∈ O, (∀ m, ∃ d, d ^ p ^ m = c) → c ∈ O.subtype '' {c : O | ∀ m, ∃ d, d ^ p ^ m = c} := fun c hc h =>
      ⟨⟨c, hc⟩, fun m => by
        obtain ⟨d, rfl⟩ := h m
        refine ⟨⟨d, ?_⟩, rfl⟩
        rw [hO, norm_pow] at hc
        exact (hO _).2 ((pow_le_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero m (Fact.out : p.Prime).ne_zero)).1 hc), rfl⟩
    refine (hf.union hf.inv).subset fun c hc => (O.mem_or_inv_mem c).imp (key c · hc) fun h => key _ h fun m => ?_
    obtain ⟨d, rfl⟩ := hc m
    exact ⟨d⁻¹, inv_pow _ _⟩
  · obtain ⟨h1, h2, _⟩ := isDiscreteValuationRing_isAdicComplete_finite_residue K O hO
    exact ⟨h1, h2, existsUnique_powerSeries_algHom_X_eq, finite_setOf_powerSeries_algHom_eq_zero⟩

end ProPGrothendieck.MarkedLine
