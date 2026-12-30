import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesAutomorphy.Steps
import Gln.GaussianModel.RankTwo.Automorphic.Ideals.DegreeOnePrimes

noncomputable section
namespace GeneralLinearForms.Link.VarietiesAutomorphy
open NumberField IsDedekindDomain

theorem exists_hom {M : Type} [Field M] [NumberField M] (𝔭 : HeightOneSpectrum (𝓞 M)) (p : Nat.Primes) (m : (p.1 : 𝓞 M) ∈ 𝔭.asIdeal) :
    ∃ h : (𝔭.valuation M).integer →+* ZModAlgebraicClosure p, ∀ a, h a = 0 ↔ 𝔭.valuation M a < 1 := by
  have := 𝔭.isMaximal
  let _ := Ideal.Quotient.field 𝔭.asIdeal
  have := 𝔭.asIdeal.finiteQuotientOfFreeOfNeBot 𝔭.ne_bot
  have : CharP (𝓞 M ⧸ 𝔭.asIdeal) p.1 := (CharP.charP_iff_prime_eq_zero p.2).2 (by rw [← map_natCast (Ideal.Quotient.mk _)]; exact Ideal.Quotient.eq_zero_iff_mem.2 m)
  let _ := ZMod.algebra (𝓞 M ⧸ 𝔭.asIdeal) p.1
  obtain ⟨ψ, k⟩ : ∃ ψ : 𝓞 M →+* ZModAlgebraicClosure p, ∀ a, ψ a = 0 ↔ a ∈ 𝔭.asIdeal :=
    let l := (IsAlgClosed.lift (R := ZMod p.1) (S := 𝓞 M ⧸ 𝔭.asIdeal) (M := ZModAlgebraicClosure p)).toRingHom
    ⟨l.comp (Ideal.Quotient.mk _), fun a => (map_eq_zero l).trans Ideal.Quotient.eq_zero_iff_mem⟩
  have u (a : 𝔭.asIdeal.primeCompl) : IsUnit (ψ a) := .mk0 _ (mt (k _).1 a.2)
  have le : (𝔭.valuation M).integer ≤ (𝔭.valuationSubringAtPrime M).toSubring := by rw [HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]; exact le_rfl
  obtain ⟨h, e⟩ : ∃ h : (𝔭.valuation M).integer →+* ZModAlgebraicClosure p, ∀ a : 𝓞 M, h ⟨algebraMap _ M a, 𝔭.valuation_le_one a⟩ = ψ a :=
    ⟨(IsLocalization.lift (S := 𝔭.valuationSubringAtPrime M) u).comp (Subring.inclusion le), fun a =>
      (congrArg (IsLocalization.lift (S := 𝔭.valuationSubringAtPrime M) u) (Subtype.ext rfl)).trans (IsLocalization.lift_eq u a)⟩
  refine ⟨h, fun a => ?_⟩
  obtain ⟨n, d, q⟩ := 𝔭.exists_primeCompl_mul_eq_of_integer a.1 a.2
  have q1 : h a * ψ d = ψ n := by rw [← e, ← e, ← map_mul]; exact congrArg h (Subtype.ext q)
  have q2 := congrArg (𝔭.valuation M) q
  rw [map_mul, (𝔭.valuation_eq_one_iff_notMem (K := M)).2 d.2, mul_one] at q2
  rw [q2, 𝔭.valuation_lt_one_iff_mem, ← k, ← q1, (u d).mul_left_eq_zero]

theorem pow_fixes {K E : Type} [Field K] [NumberField K] [Field E] {p : Nat.Primes} {w} (m : w ∈ Maass.Legs.primesAbove K p) (φ : 𝓞 K →+* E) (h : RingHom.ker φ = w.asIdeal) (k : ℕ) :
    (∀ a, φ a ^ p.1 ^ k = φ a) ↔ LanglandsGroupTheory.primeDegree w ∣ k := by
  have := w.isMaximal
  let _ := Ideal.Quotient.field w.asIdeal
  have := w.asIdeal.finiteQuotientOfFreeOfNeBot w.ne_bot
  have : CharP (𝓞 K ⧸ w.asIdeal) p.1 := (CharP.charP_iff_prime_eq_zero p.2).2 (by rw [← map_natCast (Ideal.Quotient.mk _)]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Maass.Legs.mem_primesAbove.1 m))
  let _ := ZMod.algebra (𝓞 K ⧸ w.asIdeal) p.1
  have e : LanglandsGroupTheory.primeDegree w = Module.finrank (ZMod p.1) (𝓞 K ⧸ w.asIdeal) := Nat.pow_right_injective p.2.two_le <| by
    have := Module.natCard_eq_pow_finrank (K := ZMod p.1) (V := 𝓞 K ⧸ w.asIdeal)
    rw [Nat.card_zmod] at this
    exact (LanglandsGroupTheory.pnorm_eq_pow m).symm.trans this
  rw [e, ← FiniteField.orderOf_frobeniusAlgHom, orderOf_dvd_iff_pow_eq_one, DFunLike.ext_iff, Ideal.Quotient.mk_surjective.forall]
  refine forall_congr' fun a => ?_
  rw [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate, AlgHom.one_apply, ZMod.card, ← map_pow, ← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, h, ← Ideal.Quotient.eq, map_pow]

open GaussianVarieties Pascal GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places GaussianFoundations.Integers GaussianFoundations.Motives.Fields Filter Topology MeasureTheory Setting Ground
open GaussianFoundations.Motives (GalQ)

variable [Ground] {K : Type} [Field K] [NumberField K]

theorem ae_under {n} (f : K →+* layer n) (𝔭 : Ideles.Place (layer n)) :
    ∀ᵐ v, 0 < order (matrices.splitting.part n 𝔭) v → 0 < order (RayClassTheory.primeDiv matrices ((algebraMap _ Qbar).comp f) (NumberFieldEmbedding.under f 𝔭)) v := by
  classical
  have e := matrices.sum_part (algebraMap _ Qbar) f (some (NumberFieldEmbedding.under f 𝔭))
  rw [← Finset.add_sum_erase _ _ ((Maass.Adic.mem_placesAbove₂ f (v := some 𝔭) (u := some (NumberFieldEmbedding.under f 𝔭))).2 rfl)] at e
  filter_upwards [order_add (matrices.part_nonneg (algebraMap _ Qbar) (some 𝔭)) (Finset.sum_nonneg (s := (Maass.Adic.placesAbove₂ f (some (NumberFieldEmbedding.under f 𝔭))).erase (some 𝔭)) fun v _ => matrices.part_nonneg (algebraMap _ Qbar) v),
    order_smul ((Maass.Legs.factors matrices (D := matrices.splitting.toPrimeDivisors) (fun _ => rfl) ((algebraMap _ Qbar).comp f)).nonneg (NumberFieldEmbedding.under f 𝔭)) (Nat.cast_nonneg (NumberFieldEmbedding.weight (some (NumberFieldEmbedding.under f 𝔭))))] with v a b pos
  rw [e] at a
  exact pos_of_mul_pos_left ((add_pos_of_pos_of_nonneg pos (order_nonneg ..)).trans_eq (a.symm.trans (b.trans (mul_comm ..)))) (Nat.cast_nonneg _)

theorem eventually_prime (i : K →+* Qbar) (s : Finset Qbar) : ∀ᶠ x in Ground.frobenius, ∃ (n : ℕ) (𝔭 : Ideles.Place (layer n)) (f : K →+* layer n), (algebraMap _ Qbar).comp f = i ∧
    (x.1.1.1 : 𝓞 (layer n)) ∈ 𝔭.asIdeal ∧ .exp (-1) ≤ 𝔭.valuation (layer n) x.1.1.1 ∧ ActsAt x.1.2 (localRing 𝔭) ∧ 0 < order (RayClassTheory.primeDiv matrices i (NumberFieldEmbedding.under f 𝔭)) x.1.2 ∧
      ∀ a ∈ s, ∀ j, Raises (localRing 𝔭) x.1.1 j a (gal (x.2 ^ j) a) := by
  simp only [gal_eq]
  obtain ⟨θ, selects⟩ := matrices.splitting.exists_selects
  obtain ⟨n, ⟨rel, same⟩, f, rfl⟩ := (((s.eventually_all.2 fun a _ => eventually_conj (f := atTop.curry cofinite) (P := fun (x : ℕ × Nat.Primes) m => ∀ 𝔭 φ,
    IsFrob x.2 𝔭 (GalQ.res (layer x.1) φ) → ∀ j, Option.Rel (Raises (localRing 𝔭) x.2 j) (conj (φ ^ j) m).1 m.1) eventually_rel (a, 0)) |> eventually_curry_iff.1).and
      (s.eventually_all.2 fun a _ => eventually_conj_eq (a, 0))).and (RankTwoForms.Planes.Adm.eventually_layer i) |>.exists
  have above : ∀ᶠ x in likely Θ.primes, ∃ 𝔭, IsFrob x.1 𝔭 (GalQ.res (layer n) (Flow.snd GalQ (θ.cls x))) ∧ ActsAt x.2 (localRing 𝔭) ∧
      0 < order (RayClassTheory.primeDiv matrices ((algebraMap _ Qbar).comp f) (NumberFieldEmbedding.under f 𝔭)) x.2 := by
    rw [primes_eq]; refine likely_order_pos.mp (likely_of_ae ((selects.above n).mono fun p above => ?_))
    filter_upwards [above, (withDensity_absolutelyContinuous ..).ae_le (ae_all_iff.2 fun 𝔭 : Ideles.Place (layer n) =>
      (eventually_imp_distrib_left.2 fun m => (part_localRing (p := p) (𝔭 := 𝔭) matrices m).ae_value).and (ae_under f 𝔭))] with v ⟨𝔭, g, le⟩ q pos
      using ⟨𝔭, g, actsAt_of ((q 𝔭).1 g.mem (pos.trans_le le)), (q 𝔭).2 (pos.trans_le le)⟩
  filter_upwards [tendsto_place.eventually (above.and (tendsto_fst_likely.eventually (rel.and (Motives.eventually_primes_iff.2 (eventually_squarefree (layer n)))))),
    (tendsto_gal selects).eventually (eventually_res n)] with x ⟨⟨𝔭, g, q⟩, rel, free⟩ one
  refine ⟨n, 𝔭, f, rfl, g.mem, ?_, q.1, q.2, fun a m j => ?_⟩
  · rw [← map_natCast (algebraMap (𝓞 (layer n)) _), 𝔭.valuation_of_algebraMap]
    refine le_of_not_gt fun l => 𝔭.irreducible.not_isUnit (free _ (sq 𝔭.asIdeal ▸ (𝔭.intValuation_le_pow_iff_dvd _ 2).1 ?_))
    exact (WithZero.lt_mul_exp_iff_le WithZero.exp_ne_zero).1 l
  have := rel a m (galOf (x.2 ^ j)) 𝔭 _ g j
  rw [map_mul, mul_eq_one_iff_eq_inv] at one
  rw [← conj_mul, same a m _ 1 (by simp [one]), conj_one] at this
  exact Option.rel_some_some.1 this

theorem frobeniusPlaceSelection_holds : FrobeniusPlaceSelection := by
  classical
  intro K _ _ i s
  let b := RingOfIntegers.basis K
  refine (eventually_prime i (s ∪ (Finset.univ.image fun x : (K →+* Qbar) × _ => x.1 (b x.2)) ∪ Finset.univ.image fun x : (K →+* Qbar) × _ => (x.1 (b x.2) - i (b x.2))⁻¹)).mono ?_
  rintro x ⟨n, 𝔭, f, fi, mem, val, acts, pos, raise⟩
  obtain ⟨h₀, k₀⟩ := exists_hom 𝔭 x.1.1 mem
  let iso := (𝔭.valuation (layer n)).integer.equivMapOfInjective (algebraMap _ Qbar) (RingHom.injective _)
  let h : localRing 𝔭 →+* ZModAlgebraicClosure x.1.1 := h₀.comp iso.symm.toRingHom
  have hh (y) (m) : h ⟨algebraMap _ Qbar y.1, m⟩ = h₀ y := congrArg h₀ (iso.symm_apply_apply y)
  let r (a : Qbar) := if m : a ∈ localRing 𝔭 then h ⟨a, m⟩ else 0
  have hr {a} (m) : r a = h ⟨a, m⟩ := dite_eq_left m
  have up {a c j} (q : Raises (localRing 𝔭) x.1.1 j a c) : r c ^ x.1.1.1 ^ j = r a := by
    have ⟨m, y, my, e⟩ := q
    rw [hr m, hr q.mem, ← map_pow, show (⟨c, m⟩ ^ x.1.1.1 ^ j : localRing 𝔭) = ⟨a, q.mem⟩ + (x.1.1.1 : ℕ) * ⟨y, my⟩ from Subtype.ext (by simpa using e)]
    simp
  have bas (τ : K →+* Qbar) (k j) := raise (τ (b k)) (by simp) j
  have int (τ : K →+* Qbar) (a : 𝓞 K) : τ.comp (algebraMap _ K) a ∈ localRing 𝔭 := by
    rw [← b.sum_repr a, map_sum]
    exact sum_mem fun k _ => by rw [map_zsmul]; exact zsmul_mem (bas τ k 0).mem _
  let φ (τ : K →+* Qbar) := h.comp ((τ.comp (algebraMap (𝓞 K) K)).codRestrict _ (int τ))
  have hφ (τ : K →+* Qbar) (a : 𝓞 K) : φ τ a = r (τ a) := (hr (int τ a)).symm
  have ne : (x.1.1.1 : layer n) ≠ 0 := mod_cast x.1.1.2.ne_zero
  refine ⟨_, r, ⟨acts, ⟨h, fun a => (hr a.2).symm⟩, ?_, fun a m j => have q := raise a (by simp [m]) j; ⟨q.1, up q⟩⟩, φ, hφ, fun w o k => ?_⟩
  · rintro _ ⟨y, m, rfl⟩ z
    replace z := (k₀ ⟨y, m⟩).1 (((hr _).trans (hh ⟨y, m⟩ ⟨y, m, rfl⟩)).symm.trans z)
    refine ⟨_, ⟨y / x.1.1.1, (map_div₀ ..).trans_le (div_le_one_of_le₀ (le_trans ?_ val) zero_le), rfl⟩, by simp [mul_div_cancel₀, x.1.1.2.ne_zero]⟩
    exact (WithZero.lt_mul_exp_iff_le WithZero.exp_ne_zero).1 (by rwa [← WithZero.exp_add])
  obtain rfl : NumberFieldEmbedding.under f 𝔭 = w := by_contra fun e => pos.ne' (o.other _ e)
  have ker : RingHom.ker (φ i) = (NumberFieldEmbedding.under f 𝔭).asIdeal := Ideal.ext fun a => by
    subst fi
    exact (Eq.congr_left (hh ⟨RingOfIntegers.mapRingHom f a, 𝔭.valuation_le_one _⟩ _)).trans ((k₀ _).trans (𝔭.valuation_lt_one_iff_mem _))
  have fr (a) : φ (mv (x.2 ^ k) i) a ^ x.1.1.1 ^ k = φ i a :=
    LinearMap.congr_fun (f := ((iterateFrobenius _ x.1.1.1 k).comp (φ (mv (x.2 ^ k) i))).toAddMonoidHom.toIntLinearMap) (g := (φ i).toAddMonoidHom.toIntLinearMap)
      (b.ext fun l => by change φ _ _ ^ _ = φ _ _; rw [hφ, hφ]; exact up (bas i l k)) a
  refine ⟨ker ▸ Ideal.ext fun a => by rw [RingHom.mem_ker, RingHom.mem_ker, ← fr, pow_eq_zero_iff (pow_ne_zero _ x.1.1.2.ne_zero)], ?_⟩
  rw [← pow_fixes o.mem _ ker]
  refine ⟨fun e a => by simpa only [e] using fr a, fun e => ?_⟩
  generalize mv (x.2 ^ k) i = τ at fr
  have q (l) : τ (b l) = i (b l) := by_contra fun d => by
    have m := (raise (τ (b l) - i (b l))⁻¹ (by simp) 0).mem
    have z : φ τ (b l) = φ i (b l) := (iterateFrobenius _ x.1.1.1 k).injective ((fr _).trans (e _).symm)
    have : (⟨_, int τ (b l)⟩ - ⟨_, int i (b l)⟩ : localRing 𝔭) * ⟨_, m⟩ = 1 := Subtype.ext (mul_inv_cancel₀ (sub_ne_zero.2 d))
    replace := congrArg h this
    rw [map_mul, map_sub, map_one] at this
    exact left_ne_zero_of_mul_eq_one this (sub_eq_zero.2 z)
  exact RingHom.ext (LinearMap.congr_fun (f := τ.toRatAlgHom.toLinearMap) (g := i.toRatAlgHom.toLinearMap) ((integralBasis K).ext fun l => by simpa using q l))

theorem exists_over (i : K →+* Qbar) {Q : PrimePlace L → Prop} (h : ∀ᶠ x in likely Θ.primes, Q x) : ∀ᶠ w in cofinite, ∃ x, Over i x w ∧ Q x :=
  Maass.Legs.eventually_primesAbove.1 (((Maass.Legs.factors matrices (fun p => by rw [primes_eq]) i).exists_selects h).mono fun p h w m =>
    let ⟨v, _, k⟩ := h w m ∅ (by simp); ⟨(p, v), k⟩)

theorem likely_of {Q : PrimePlace L × Z → Prop} (h : ∀ᶠ x in Ground.frobenius, Q x) : ∀ᶠ x in likely Θ.primes, ∀ z, modulus z = x.1 → Fixes z x.2 → Q (x, z) := by
  rw [Ground.frobenius, eventually_inf_principal, eventually_comap] at h
  exact h.mono fun x h z a b => h (x, z) rfl ⟨a, b⟩

theorem s_split : St_split := fun s bad => by
  let K := IntermediateField.adjoin ℚ (s : Set Qbar)
  have : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin fun a _ => (Algebra.IsAlgebraic.isAlgebraic a).isIntegral
  have : NumberField K := {}
  obtain ⟨w, ⟨x, o, h, z, a, b⟩, one⟩ := (((exists_over (algebraMap K Qbar) ((likely_of (bad.and (frobeniusPlaceSelection_holds K (algebraMap K Qbar) ∅))).and Ground.exists_frobenius)).filter_mono
    (f₁ := Automorphic.degOne K) inf_le_left).and (mem_inf_of_right (mem_principal_self _))).exists
  obtain ⟨n, _, _, -, _, -, k⟩ := h z a b
  have := (k w o 1).2.2 (dvd_of_eq (ArithmeticFunction.cardFactors_apply_prime one))
  exact n fun a m => by simpa using RingHom.congr_fun this ⟨a, IntermediateField.subset_adjoin _ _ m⟩

end GeneralLinearForms.Link.VarietiesAutomorphy
