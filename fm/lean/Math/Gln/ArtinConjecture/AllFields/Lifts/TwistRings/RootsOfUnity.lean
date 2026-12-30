import Gln.ArtinConjecture.AllFields.Lifts.TwistRings.IwasawaSubstitution
noncomputable section
open scoped Classical
namespace ArtinAllFields.GaloisLifts.TwistRingValuations
open ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing
open Ideal hiding map_mul map_pow
variable {p : ℕ} [hp : Fact p.Prime] {C V R G H : Type} [CommRing C] [CommRing V] [CommRing R] [CommGroup G] [TopologicalSpace G] [hG : IsFiniteZpModule p G]
  [CommGroup H] [TopologicalSpace H] [hH : IsFiniteZpModule p H]

theorem root_mem {I : Ideal R} [pr : I.IsPrime] (m : (p : R) ∈ I) {ζ : R} {a : ℕ} (h : ζ ^ p ^ a = 1) : ζ - 1 ∈ I :=
  pr.radical.le (sub_one_mem_radical_of_pow hp.1 m (n := a) (by simp [h]))

theorem roots_apart [IsDomain V] [IsLocalRing V] (odd : p ≠ 2) (m : (p : V) ∈ maximalIdeal V) {a : ℕ} {ζ x y : V} (hζ : IsPrimitiveRoot ζ (p ^ a)) (hx : x ^ p ^ a = 1)
    (hy : y ^ p ^ a = 1) {ι : Type} {s : Finset ι} {z : ι → V} (hz : ∀ i ∈ s, z i ^ p ^ a = 1) (big : p ^ a < 2 * s.card)
    (h : x - y ∈ span {(p : V), ∏ i ∈ s, (x - z i)}) : x = y := by
  obtain _ | a := a
  · simp_all
  have hξ : IsPrimitiveRoot (ζ ^ p ^ a) p := hζ.pow (NeZero.pos _) (pow_succ _ _)
  have l := root_mem m hζ.1
  let J := span {ζ ^ p ^ a - 1} * maximalIdeal V
  have pJ : (p : V) ∈ J := by
    obtain ⟨k, e⟩ : ∃ k, p = k + 2 + 1 := ⟨p - 3, by have := hp.1.two_le; omega⟩
    have := (show IsPrimitiveRoot (ζ ^ p ^ a) (k + 2 + 1) from e ▸ hξ).prod_one_sub_pow_eq_order
    rw [← Nat.cast_succ, Nat.succ_eq_add_one, ← e, Finset.prod_range_succ', Finset.prod_range_succ', mul_assoc] at this
    rw [← this]
    exact mul_mem_left _ _ (mem_eq (mul_mem_mul (mem_span_singleton_self _) (mem_of_dvd _ (sub_one_dvd_pow_sub_one ζ (p ^ a * 2)) l)) (by ring))
  have dv {w : V} (h : w ^ p ^ (a + 1) = 1) : ζ - 1 ∣ w - 1 := let ⟨i, _, e⟩ := hζ.eq_pow_of_pow_eq_one h; e ▸ sub_one_dvd_pow_sub_one _ _
  have lJ : (ζ - 1) ^ (p ^ a + 1) ∈ J := by
    obtain ⟨r, e⟩ := exists_add_pow_prime_pow_eq hp.1 (ζ - 1) 1 a
    rw [sub_add_cancel, one_pow] at e
    exact mem_eq (sub_mem (mul_mem_mul (mem_span_singleton_self _) l) (mul_mem_right ((ζ - 1) ^ 2 * r) _ pJ)) (by rw [e]; ring)
  have qJ : ∏ i ∈ s, (x - z i) ∈ J := mem_of_dvd _ ((pow_dvd_pow _ (show _ ≤ s.card by rw [pow_succ] at big; nlinarith [Nat.mul_le_mul_left (p ^ a) hp.1.two_le])).trans
    (Finset.prod_const (ζ - 1) ▸ Finset.prod_dvd_prod_of_dvd _ _ fun i m => by simpa using dvd_sub (dv hx) (dv (hz i m)))) lJ
  have e := Ideal.Quotient.eq.2 (span_le.2 (Set.pair_subset pJ qJ) h)
  have o : orderOf (Ideal.Quotient.mk J ζ) = p ^ (a + 1) := orderOf_eq_prime_pow (fun e => by
    obtain ⟨r, m, e⟩ := mem_span_singleton_mul.1 ((Ideal.Quotient.eq (I := J) (x := ζ ^ p ^ a) (y := 1)).1 (by simpa using e))
    exact hξ.sub_one_ne_zero hp.1.one_lt ((isUnit_one_sub_self_of_mem_nonunits r m).mul_left_eq_zero.1 (by linear_combination -e))) (by rw [← map_pow, hζ.1, map_one])
  obtain ⟨i, hi, rfl⟩ := hζ.eq_pow_of_pow_eq_one hx
  obtain ⟨j, hj, rfl⟩ := hζ.eq_pow_of_pow_eq_one hy
  rw [pow_injOn_Iio_orderOf (x := Ideal.Quotient.mk J ζ) (hi.trans_eq o.symm) (hj.trans_eq o.symm) (by simpa using e)]

variable (p) in
def IsIntegralQuotientByP (f : R) : Prop := ∃ (m : ℕ) (c : ℕ → R), f ^ m = ∑ k ∈ .range m, c k * p ^ (m - k) * f ^ k

omit hp in
theorem IsIntegralQuotientByP.mem {f : R} (h : IsIntegralQuotientByP p f) {I : Ideal R} (pr : I.IsPrime) (m : (p : R) ∈ I) : f ∈ I :=
  let ⟨n, _, e⟩ := h
  pr.mem_of_pow_mem n (e ▸ sum_mem _ fun _ l => mul_mem_right _ _ (mul_mem_left _ _ (pow_mem_of_mem _ m _ (Nat.sub_pos_of_lt (Finset.mem_range.1 l)))))

theorem IsIntegralQuotientByP.content [IsMulTorsionFree G] [IsNoetherianRing C] [IsDomain V] [ValuationRing V] (j : C →+* V) (m : (p : V) ∈ maximalIdeal V) {f : Iwasawa C G} (h : IsIntegralQuotientByP p f) (U g) :
    (p : V) ∣ j ((proj U f).coeff g) := by
  let I := span {x | ∃ U g, (proj U f).coeff g = x}
  obtain ⟨a, ha : _ = span _⟩ := IsBezout.isPrincipal_of_FG (I.map j) (Ideal.FG.map (IsNoetherian.noetherian I) j)
  refine dvd_trans ?_ (mem_span_singleton.1 (ha.le (mem_map_of_mem j (subset_span ⟨U, g, rfl⟩))))
  by_contra n
  obtain ⟨π, hπ⟩ := (ValuationRing.dvd_total (p : V) a).resolve_left n
  have a0 : a ≠ 0 := by rintro rfl; simp at n
  have rπ : residue V π = 0 := (residue_eq_zero_iff _).2 fun u => n (hπ ▸ u.mul_right_dvd.2 dvd_rfl)
  obtain ⟨f₀, e₀⟩ : algebraMap V _ a ∣ mapCoeff G j f := by
    have := mem_map_of_mem (mapCoeff G j) (mem_ext (I := I) (f := f) |>.2 fun U g => subset_span ⟨U, g, rfl⟩)
    rwa [map_map, show (mapCoeff G j).comp (algebraMap C _) = (algebraMap V _).comp j from RingHom.ext (by simp), ← map_map, ha, map_span, Set.image_singleton,
      mem_span_singleton] at this
  obtain ⟨N, c, e⟩ := h
  have e' : f₀ ^ N = ∑ k ∈ .range N, mapCoeff G j (c k) * algebraMap V _ π ^ (N - k) * f₀ ^ k := by
    refine (mul_cancel_left_mem_nonZeroDivisors (pow_mem (algebraMap_mem_nonZeroDivisors (G := G) (mem_nonZeroDivisors_of_ne_zero a0)) N)).1 ?_
    rw [← mul_pow, ← e₀, ← map_pow, e, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k l => ?_
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_range.1 l).le
    simp only [map_mul, map_pow, map_natCast, e₀, Nat.add_sub_cancel_left]
    rw [← map_natCast (algebraMap V (Iwasawa V G)) p, hπ, map_mul]; ring
  have : PComplete p (ResidueField V) := .of_isNilpotent ⟨1, by rw [pow_one, ← map_natCast (residue V), residue_eq_zero_iff]; exact m⟩
  have z : mapCoeff G (residue V) f₀ = 0 := IsNilpotent.eq_zero ⟨N, by
    rw [← map_pow, e', map_sum]
    exact Finset.sum_eq_zero fun k l => by simp [rπ, Nat.sub_ne_zero_of_lt (Finset.mem_range.1 l)]⟩
  have : I.map j ≤ span {a} * maximalIdeal V := map_le_iff_le_comap.2 (span_le.2 (by
    rintro _ ⟨U, g, rfl⟩
    refine mem_span_singleton_mul.2 ⟨(proj U f₀).coeff g, (residue_eq_zero_iff _).1 ?_, ?_⟩
    · rw [← coeff_proj_mapCoeff, z]; simp
    · rw [← coeff_proj_algebraMap_mul, ← e₀, coeff_proj_mapCoeff]))
  obtain ⟨r, m, e⟩ := mem_span_singleton_mul.1 (this (ha.ge (mem_span_singleton_self a)))
  exact m ((mul_eq_left₀ a0).1 e ▸ isUnit_one)

variable [IsCNL C] [PComplete p C]

include hG hH

theorem exists_shift (χ : H →* C) (sm : ∀ c, χ c - 1 ∈ maximalIdeal C) (q : H →ₜ* G) :
    ∃ Ψ : Iwasawa C H →ₐ[C] Iwasawa C G, ∀ c, Ψ (of C c) = algebraMap C _ (χ c) * of C (q c) := by
  have m := PComplete.mem_maximalIdeal p C
  obtain ⟨e, h⟩ := exists_twist _ m χ.toHomUnits (.of_sub_one_mem m sm)
  exact ⟨(push C q).comp e.toAlgHom, by simp [h]⟩

omit hG in
theorem alg_local (ψ : Iwasawa C H →ₐ[C] C) : IsLocalHom ψ.toRingHom := .of_surjective _ fun c => ⟨_, ψ.commutes c⟩

theorem alg_local' (Ψ : Iwasawa C H →ₐ[C] Iwasawa C G) : IsLocalHom Ψ.toRingHom := ⟨fun a u => (alg_local ((aug C G).comp Ψ)).1 a (u.map (aug C G))⟩

theorem alg_congr (Ψ Ψ' : Iwasawa C H →ₐ[C] Iwasawa C G) (J : Ideal _) (h : ∀ c, Ψ (of C c) - Ψ' (of C c) ∈ J) (f) : Ψ f - Ψ' f ∈ J :=
  have := alg_local' Ψ
  congr_of (PComplete.mem_maximalIdeal p _) Ψ.toRingHom Ψ'.toRingHom J (fun c => mem_eq (map_nonunit Ψ.toRingHom _ (of_small c)) (by simp)) (by simp) h f

theorem mem_of_split (q : H →ₜ* G) (s : G →ₜ* H) (fin : ∀ c, IsOfFinOrder (c / s (q c))) (A : Subring (Iwasawa C H)) (h : ∀ f, push C s f ∈ A)
    (h' : ∀ c, of C (c / s (q c)) ∈ A) (f) : f ∈ A := by
  let r : H →* H := MonoidHom.id H / (s.comp q).toMonoidHom
  have fr : (Set.range r).Finite := (show (CommGroup.torsion H : Set H).Finite from IsFiniteZpModule.finite_torsion (p := p) (G := H)).subset (Set.range_subset_iff.2 fin)
  have : Finite r.range := fr
  let U : OpenSubgroup H := ⟨r.ker, r.ker.isOpen_of_isClosed_of_finiteIndex (isClosed_eq (continuous_id.div' (s.comp q).continuous) continuous_const)⟩
  have loc := alg_local' (push C s)
  have key {P Q : Type} [CommRing P] [CommRing Q] [IsCNL P] [IsCNL Q] (σ : P →+* Q) [IsLocalHom σ] (t : Set Q) (ft : t.Finite) (ot : ∀ a ∈ t, IsOfFinOrder a)
      (k : ∀ A : Subring Q, (∀ f, σ f ∈ A) → t ⊆ A → ∀ f, ∃ a ∈ A, a - f ∈ (maximalIdeal P).map σ) (A : Subring Q) (h : ∀ f, σ f ∈ A) (h' : t ⊆ A) (f) : f ∈ A := by
    let _ := σ.toAlgebra
    let D := Algebra.adjoin P t
    have fD : Module.Finite P D := Algebra.finite_adjoin_of_finite_of_isIntegral ft fun a m =>
      let ⟨_, l, e⟩ := (ot a m).exists_pow_eq_one; .of_pow l (e ▸ isIntegral_one)
    have := ArtinAllFields.complete_of_finite (I := maximalIdeal P) inferInstance (RingHom.finite_algebraMap.2 fD)
    have e : ((maximalIdeal P).map (algebraMap P D)).map D.val.toRingHom = (maximalIdeal P).map σ := map_map ..
    have : IsHausdorff (((maximalIdeal P).map (algebraMap P D)).map D.val.toRingHom) Q := .of_isLocalRing _ _ (e ▸ (map_maximalIdeal_lt_top σ).ne)
    obtain ⟨a, rfl⟩ := surjective_of_mk_map_comp_surjective (I := (maximalIdeal P).map (algebraMap P D)) D.val.toRingHom (Ideal.Quotient.mk_surjective.forall.2 fun f =>
      let ⟨a, m, c⟩ := k D.toSubring D.algebraMap_mem Algebra.subset_adjoin f; ⟨⟨a, m⟩, Ideal.Quotient.eq.2 (e.ge c)⟩) f
    exact Algebra.adjoin_le (S := ⟨A.toSubsemiring, h⟩) h' a.2
  refine key (push C s).toRingHom _ (fr.image (of C)) (by rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩; exact (of C).isOfFinOrder (fin c)) (fun A h h' f => ?_) A h
    (by rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩; exact h' c) f
  obtain ⟨a, m, e⟩ := exists_proj_eq U A (fun a => by simpa using h (algebraMap C _ a))
    (fun c => by simpa [← map_mul] using A.mul_mem (x := of C (c / s (q c))) (h' ⟨_, ⟨c, rfl⟩, rfl⟩) (h (of C (q c)))) (proj U f)
  refine ⟨a, m, span_le.2 ?_ ((ker_proj (p := p) U).le (show a - f ∈ RingHom.ker (proj (A := C) U) by simp [e]))⟩
  rintro _ ⟨c, m, rfl⟩
  exact mem_eq (mem_map_of_mem _ (of_small (q c))) (by simp [← div_eq_one.1 (show c / s (q c) = 1 from m)])

end ArtinAllFields.GaloisLifts.TwistRingValuations
