import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesAutomorphy.PointCount
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesAutomorphy.ReductionAtLargePrimes
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesOverNumberFields.RestrictionOfScalars

open MvPolynomial NumberField Filter GaussianCohomology.Weil GaussianVarieties

noncomputable section
namespace GeneralLinearForms.Link.VarietiesAutomorphy
variable {K : Type} [Field K] [NumberField K] {d c : ℕ} {S : Set (MvPolynomial (Fin (d + c + 1)) (𝓞 K))}

theorem exists_count {v α} (h : CountsAt K d S v α) {n : ℕ} (pos : 0 < n) : ∃ N : ℕ, (N : ℂ) = ∑ j ∈ .range (2 * d + 1), (-1) ^ j * powerSum (α j) n := by
  have := v.isMaximal
  let _ := Ideal.Quotient.field v.asIdeal
  have : Finite (𝓞 K ⧸ v.asIdeal) := v.asIdeal.finiteQuotientOfFreeOfNeBot v.ne_bot
  obtain ⟨p, _⟩ := CharP.exists (𝓞 K ⧸ v.asIdeal)
  have := Fact.mk (CharP.char_is_prime (𝓞 K ⧸ v.asIdeal) p)
  have := NeZero.of_pos pos
  exact ⟨_, h.2 _ ((algebraMap _ (FiniteField.Extension (𝓞 K ⧸ v.asIdeal) p n)).comp (Ideal.Quotient.mk v.asIdeal)) n
    (by rw [RingHom.ker_comp_of_injective _ (RingHom.injective _), Ideal.mk_ker]) (FiniteField.natCard_extension (𝓞 K ⧸ v.asIdeal) p n)⟩

theorem exists_monic_of_pure {v α} (h : CountsAt K d S v α) (pure : ∀ j ≤ 2 * d, ∀ a ∈ α j, ∀ τ : ℂ ≃+* ℂ, ‖τ a‖ = ‖a‖) {j} (l : j ≤ 2 * d) :
    ∃ P : Polynomial ℤ, P.Monic ∧ P.aroots ℂ = α j := by
  have q : (1 : ℝ) < Ideal.absNorm v.asIdeal := mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  let s (P : ℕ → Prop) [DecidablePred P] := ∑ i ∈ Finset.range (2 * d + 1) with P i, α i
  have sum (r) : powerSum (s Even) r - powerSum (s (¬Even ·)) r = ∑ j ∈ .range (2 * d + 1), (-1) ^ j * powerSum (α j) r := by
    have (t : Finset ℕ) : powerSum (∑ i ∈ t, α i) r = ∑ i ∈ t, powerSum (α i) r := by induction t using Finset.induction <;> simp_all
    simp [s, this, neg_one_pow_eq_ite, Finset.sum_ite, sub_eq_add_neg]
  have mem {P : ℕ → Prop} [DecidablePred P] {a} (m : a ∈ s P) : ∃ j < 2 * d + 1, P j ∧ a ∈ α j :=
    let ⟨i, hi, m⟩ := Multiset.mem_sum.1 m; ⟨i, Finset.mem_range.1 (Finset.mem_filter.1 hi).1, (Finset.mem_filter.1 hi).2, m⟩
  have : GaussianCohomology.Weil.Counts (s Even) (s (¬Even ·)) := by
    refine ⟨fun a m n => ?_, fun r => ?_⟩
    · obtain ⟨⟨i, -, hi, m⟩, k, -, hk, n⟩ := And.intro (mem m) (mem n)
      exact hk (pow_right_injective₀ (by positivity) q.ne' ((h.1 i a m).symm.trans (h.1 k a n)) ▸ hi)
    obtain rfl | n := r.eq_zero_or_pos
    · exact ⟨(s Even).card - (s (¬Even ·)).card, by simp [powerSum]⟩
    obtain ⟨N, e⟩ := exists_count h n
    exact ⟨N, by rw [sum, ← e, Int.cast_natCast]⟩
  obtain ⟨P, m, e⟩ := this.exists_polynomials q (n := 2 * d + 1) (fun a m => (mem m).imp fun j k => ⟨k.1, k.2.1, h.1 j a k.2.2⟩)
    (fun a m => (mem m).imp fun j k => ⟨k.1, Nat.not_even_iff_odd.1 k.2.1, h.1 j a k.2.2⟩)
    fun a m => (Multiset.mem_add.1 m).elim (fun m => let ⟨j, l, _, k⟩ := mem m; pure j (by omega) a k) fun m => let ⟨j, l, _, k⟩ := mem m; pure j (by omega) a k
  exact ⟨P j, (m j).1, weights q (fun j => (m j).2) h.1 (fun n _ => (e n).symm.trans (sum n)) j (by omega)⟩

theorem smooth_mod {P : Factor} {k : Type} [Field k] (h : Jets.Jacobian P k) : SmoothEquations (map (Int.castRingHom k) '' P.eqs) P.c := by
  have ev (x : P.Var → AlgebraicClosure k) (f) : aeval x (map (Int.castRingHom k) f) = aeval x f := aeval_map_algebraMap k x f
  refine ⟨Set.forall_mem_image.2 fun f m => (P.homogeneous m).imp fun _ e => e.map _, fun x n z => ?_⟩
  obtain ⟨f, m, ind, gen⟩ := h _ x n fun f m => ev x f ▸ z _ ⟨f, m, rfl⟩
  refine ⟨fun i => map (Int.castRingHom k) (f i), fun i => ⟨_, m i, rfl⟩, by simp only [pderiv_map, ev]; exact ind, Set.forall_mem_image.2 fun g mg => ?_⟩
  obtain ⟨u, a, b⟩ := gen g mg
  refine ⟨map (Int.castRingHom k) u, by rwa [ev], ?_⟩
  have := Ideal.mem_map_of_mem (map (σ := P.Var) (Int.castRingHom k)) b
  rwa [map_mul, Ideal.map_span, ← Set.range_comp] at this

theorem exists_ker {E : Type} [Field E] (p : Nat.Primes) [CharP E p.1] (φ : 𝓞 K →+* E) : ∃ v ∈ Maass.Legs.primesAbove K p, RingHom.ker φ = v.asIdeal :=
  have m : (p.1 : 𝓞 K) ∈ RingHom.ker φ := by simp [RingHom.mem_ker]
  ⟨⟨_, RingHom.ker_isPrime φ, fun e => p.2.ne_zero (by simpa [e] using m)⟩, Maass.Legs.mem_primesAbove.2 m, rfl⟩

theorem exists_descend {k E : Type} [Field k] [Finite k] [Field E] (p : Nat.Primes) [CharP E p.1] {D} (c : Nat.card k = p.1 ^ D) (h : ∀ v ∈ Maass.Legs.primesAbove K p, LanglandsGroupTheory.primeDegree v ∣ D)
    (e : k →+* E) : Function.Bijective fun φ : 𝓞 K →+* k => e.comp φ := ⟨fun _ _ h => RingHom.ext fun a => e.injective (RingHom.congr_fun h a), fun φ => by
  have := Fintype.ofFinite k
  obtain ⟨v, m, ker⟩ := exists_ker p φ
  choose f hf using fun a => exists_of_pow_card e (c := φ a) (by rw [← Nat.card_eq_fintype_card, c]; exact (pow_fixes m φ ker D).2 (h v m) a)
  exact ⟨⟨⟨⟨f, e.injective (by simp [hf])⟩, fun _ _ => e.injective (by simp [hf])⟩, e.injective (by simp [hf]), fun _ _ => e.injective (by simp [hf])⟩, RingHom.ext hf⟩⟩

theorem ncard_pointsOver {E I : Type} [Field E] [Finite E] [Fintype I] {f : I → 𝓞 K →+* E} (b : f.Bijective) : (pointsOver K S E).ncard = ∑ i, (solutions S (f i)).ncard := by
  simp only [← Nat.card_coe_set_eq]
  rw [← Nat.card_sigma]
  refine (Nat.card_eq_of_bijective (fun x => ⟨(f x.1, x.2.1), x.2.2⟩) ⟨?_, fun ⟨⟨φ, x⟩, m⟩ => ?_⟩).symm
  · rintro ⟨i, x, _⟩ ⟨j, y, _⟩ e
    obtain ⟨e, rfl⟩ := Prod.mk.inj (Subtype.mk.inj e)
    obtain rfl := b.1 e
    rfl
  obtain ⟨i, rfl⟩ := b.2 φ
  exact ⟨⟨i, x, m⟩, rfl⟩

theorem eventually_monic (RH : GaussianCohomology.Weil.RiemannHypothesis) (hS : SmoothEquations (map (algebraMap (𝓞 K) K) '' S) c) {α : RamanujanSelberg.Pl K → ℕ → Multiset ℂ} (hα : ∀ᶠ v in cofinite, CountsAt K d S v (α v)) {j} (l : j ≤ 2 * d) :
    ∀ᶠ v in cofinite, ∃ P : Polynomial ℤ, P.Monic ∧ P.aroots ℂ = α v j := by
  obtain ⟨c', S', s', e1⟩ := W.s_res K d c S hS
  obtain ⟨X, rfl, e2⟩ := Count.exists_points s'
  obtain ⟨N, N0, jac⟩ := Jets.exists_jacobian X
  refine Maass.Legs.eventually_primesAbove.1 ?_
  filter_upwards [Maass.Legs.eventually_primesAbove.2 hα, (Nat.cofinite_eq_atTop ▸ Nat.Primes.coe_nat_injective.tendsto_cofinite).eventually (e1.and (e2.and (eventually_gt_atTop N.natAbs)))]
    with p h ⟨e1, e2, big⟩ v mv
  refine exists_monic_of_pure (h v mv) (fun j l a ma τ => ?_) l
  let D := ∏ v ∈ Maass.Legs.primesAbove K p, LanglandsGroupTheory.primeDegree v
  have D0 : D ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ => (LanglandsGroupTheory.primeDegree_pos v).ne'
  have dvd (v) (m : v ∈ Maass.Legs.primesAbove K p) : LanglandsGroupTheory.primeDegree v ∣ D := Finset.dvd_prod_of_mem _ m
  let k := GaloisField p.1 D
  have ck : Nat.card k = p.1 ^ D := GaloisField.card _ _ D0
  obtain ⟨P, mon, cnt⟩ := RH k X.d X.c _ (smooth_mod (jac k (.mk0 _ fun z =>
    N0 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((CharP.intCast_eq_zero_iff k p.1 N).1 z) (by simpa using big)))))
  have : Finite (𝓞 K →+* k) := .of_injective (fun φ i => φ (RingOfIntegers.basis K i)) fun φ ψ e => RingHom.ext (LinearMap.congr_fun
    (f := φ.toAddMonoidHom.toIntLinearMap) (g := ψ.toAddMonoidHom.toIntLinearMap) ((RingOfIntegers.basis K).ext (congrFun e)))
  have := Fintype.ofFinite (𝓞 K →+* k)
  choose w mw ker using exists_ker (K := K) (E := k) p
  choose r hr using fun φ => dvd _ (mw φ)
  have nw (φ) : Nat.card k = Ideal.absNorm (w φ).asIdeal ^ r φ := by rw [ck, hr φ, pow_mul]; exact congrArg (· ^ _) (LanglandsGroupTheory.pnorm_eq_pow (mw φ)).symm
  have key := weights (Q := Nat.card k) (D := 2 * X.d + 1) (α := fun j => ∑ φ, (α (w φ) j).map (· ^ r φ)) (mod_cast Finite.one_lt_card) (fun j a m => ?_) (fun j => (mon j).2) (fun n pos => ?_) j (by omega)
  · obtain ⟨h₀, k₀⟩ := exists_hom v p (Maass.Legs.mem_primesAbove.1 mv)
    let i := (IsAlgClosed.lift (R := ZMod p.1) (S := k) (M := ZModAlgebraicClosure p)).toRingHom
    obtain ⟨φ, e⟩ := (exists_descend p ck dvd i).2 (h₀.comp ((algebraMap (𝓞 K) K).codRestrict _ fun a => v.valuation_le_one a))
    obtain rfl : w φ = v := IsDedekindDomain.HeightOneSpectrum.ext <| Ideal.ext fun a => by
      rw [← ker, RingHom.mem_ker, ← map_eq_zero i]
      exact (Eq.congr_left (RingHom.congr_fun e a)).trans ((k₀ _).trans (v.valuation_lt_one_iff_mem _))
    have m : a ^ r φ ∈ (P j).aroots ℂ := key ▸ Multiset.mem_sum.2 ⟨φ, Finset.mem_univ _, Multiset.mem_map_of_mem _ ma⟩
    have m' : τ a ^ r φ ∈ (P j).aroots ℂ := by
      rw [Polynomial.mem_aroots] at m ⊢
      exact ⟨m.1, by rw [← map_pow]; exact (Polynomial.aeval_algHom_apply τ.toRingHom.toIntAlgHom _ _).trans (by rw [m.2, map_zero])⟩
    have := ((mon j).2 _ m').trans ((mon j).2 _ m).symm
    rwa [norm_pow, norm_pow, ← pow_mul, ← pow_mul, pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (mul_ne_zero (right_ne_zero_of_mul (hr φ ▸ D0)) two_ne_zero)] at this
  · obtain ⟨φ, -, m⟩ := Multiset.mem_sum.1 m
    obtain ⟨b, mb, rfl⟩ := Multiset.mem_map.1 m
    rw [norm_pow, pow_right_comm, (h _ (mw φ)).1 j b mb, nw φ, Nat.cast_pow, pow_right_comm]
  have := NeZero.of_pos pos
  let E := FiniteField.Extension k p.1 n
  have : CharP E p.1 := charP_of_injective_algebraMap' k _
  have t := cnt E
  rw [FiniteField.finrank_extension, show points (map (Int.castRingHom k) '' X.eqs) E = X.points E from Set.ext fun x => Set.forall_mem_image.trans
    (forall₂_congr fun f _ => Eq.congr_left (aeval_map_algebraMap k x.rep f)), e2, e1 p.2, ncard_pointsOver (exists_descend p ck dvd (algebraMap k E)), Nat.cast_sum] at t
  rw [← t, Finset.sum_congr rfl fun φ _ => (h _ (mw φ)).2 E _ (r φ * n) ((RingHom.ker_comp_of_injective _ (RingHom.injective _)).trans (ker φ))
    (by rw [FiniteField.natCard_extension, nw φ, pow_mul]), Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum]
  exact congrArg _ ((map_sum (Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom (· ^ n))) _ _).trans (by simp [pow_mul]))

end GeneralLinearForms.Link.VarietiesAutomorphy
