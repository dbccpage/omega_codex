import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.DecompositionGroups.DivisibleClassesStatements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.KummerCharacters.RootsOfUnity

noncomputable section
namespace ProPGrothendieck.RestrictedRamification.B
open NumberField MulAction ProPGrothendieck.MeasureValuedCocycles
open scoped Pointwise
variable {m : ℕ} {K N : Type} [Field K] [Field N] {w : Ideal (𝓞 N)} {r : ℕ} {a b c : 𝓞 N}
theorem lr_rfl (h : IsPlaceOver₃ m w) (r : ℕ) (a : 𝓞 N) : IsNearAtPlace m w r a a := ⟨1, (Ideal.ne_top_iff_one w).1 h.1.ne_top, by simp⟩
theorem lr_mono {r' : ℕ} (l : r ≤ r') (x : IsNearAtPlace m w r' a b) : IsNearAtPlace m w r a b := x.imp fun _ y => ⟨y.1, (mul_dvd_mul_left a (pow_dvd_pow _ l)).trans y.2⟩
theorem lr_trans (h : IsPlaceOver₃ m w) (x : IsNearAtPlace m w r a b) (y : IsNearAtPlace m w r b c) : IsNearAtPlace m w r a c := by
  obtain ⟨s, s1, e, s2⟩ := x
  obtain ⟨t, t1, f, t2⟩ := y
  exact ⟨s * t, fun o => (h.1.isPrime.mem_or_mem o).elim s1 t1, (s + m ^ r * e) * f + t * e, by linear_combination s * t2 + (m ^ r * f + t) * s2⟩
theorem lr_symm (h : IsPlaceOver₃ m w) (x : IsNearAtPlace m w (r + 1) a b) : IsNearAtPlace m w (r + 1) b a ∧ (a ≠ 0 → b ≠ 0) := by
  obtain ⟨s, s1, e, s2⟩ := x
  have n : s + m ^ (r + 1) * e ∉ w := fun o => s1 ((w.add_mem_iff_left (w.mul_mem_right _ (w.pow_mem_of_mem h.2 _ r.succ_pos))).1 o)
  refine ⟨⟨s * (s + m ^ (r + 1) * e), fun o => (h.1.isPrime.mem_or_mem o).elim s1 n, -(s * e), by linear_combination -s * s2⟩, fun a0 b0 => n ?_⟩
  rw [(mul_eq_zero.1 (show a * (s + m ^ (r + 1) * e) = 0 by linear_combination s * b0 - s2)).resolve_left a0]
  exact w.zero_mem
theorem lr_mul (h : IsPlaceOver₃ m w) {a' b' : 𝓞 N} (x : IsNearAtPlace m w r a b) (y : IsNearAtPlace m w r a' b') : IsNearAtPlace m w r (a * a') (b * b') :=
  lr_trans h (b := b * a') (x.imp fun s ⟨u, e, v⟩ => ⟨u, e, by linear_combination a' * v⟩) (y.imp fun s ⟨u, e, v⟩ => ⟨u, e, by linear_combination b * v⟩)
theorem lr_prod (h : IsPlaceOver₃ m w) {I : Type} (T : Finset I) {f g : I → 𝓞 N} (x : ∀ i ∈ T, IsNearAtPlace m w r (f i) (g i)) : IsNearAtPlace m w r (∏ i ∈ T, f i) (∏ i ∈ T, g i) := by
  induction T using Finset.cons_induction with
  | empty => exact lr_rfl h _ _
  | cons i T n ih => rw [Finset.prod_cons, Finset.prod_cons]; exact lr_mul h (x i (Finset.mem_cons_self _ _)) (ih fun j o => x j (Finset.mem_cons_of_mem o))
variable [Algebra K N]
theorem lr_fix (g : N ≃ₐ[K] N) (ν : 𝓞 K) : g • algebraMap _ (𝓞 N) ν = algebraMap _ _ ν := RingOfIntegers.ext (g.commutes (ν : K))
theorem lr_smul (g : N ≃ₐ[K] N) (x : IsNearAtPlace m w r a b) : IsNearAtPlace m (g • w) r (g • a) (g • b) := by
  obtain ⟨s, s1, s2⟩ := x
  exact ⟨g • s, mt Ideal.smul_mem_pointwise_smul_iff.1 s1, by
    have := map_dvd (MulSemiringAction.toRingHom _ _ g) s2
    rwa [map_mul, map_mul, map_sub, map_pow, map_natCast] at this⟩
theorem smul_mem_nonzeroDecompositionFixedIntegers (g : N ≃ₐ[K] N) (x : a ∈ NonzeroDecompositionFixedIntegers K w) : g • a ∈ NonzeroDecompositionFixedIntegers K (g • w) :=
  ⟨(smul_ne_zero_iff_ne g).2 x.1, fun h e => by rw [← mul_smul, ← inv_smul_eq_iff, ← mul_smul, x.2 _ (by rw [mul_smul, mul_smul, e, inv_smul_smul])]⟩
theorem lr_cm (g : N ≃ₐ[K] N) (w : Ideal (𝓞 N)) : (g • w).comap (algebraMap (𝓞 K) _) = w.comap (algebraMap _ _) :=
  Ideal.ext fun x => by rw [Ideal.mem_comap, Ideal.mem_comap, ← lr_fix g x, Ideal.smul_mem_pointwise_smul_iff, lr_fix]
theorem lr_loc {R S : Type} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDomain S] (f : R →+* S) {w : Ideal S} (p : w.IsPrime) {a b : R} (a0 : f a ≠ 0) (h : ∃ s ∉ w, f a ∣ s * f b) :
    ∃ t ∉ w.comap f, a ∣ t * b := by
  obtain ⟨s, s1, c, s2⟩ := h
  obtain ⟨A, hA⟩ := Ideal.dvd_iff_le.2 (le_sup_left : Ideal.span {a} ≤ Ideal.span {a} ⊔ Ideal.span {b})
  obtain ⟨B, hB⟩ := Ideal.dvd_iff_le.2 (le_sup_right : Ideal.span {b} ≤ Ideal.span {a} ⊔ Ideal.span {b})
  have g0 : Ideal.span {a} ⊔ Ideal.span {b} ≠ 0 := fun o => a0 (by rw [Ideal.span_singleton_eq_bot.1 (sup_eq_bot_iff.1 o).1, map_zero])
  have t : A ⊔ B = 1 := mul_left_cancel₀ g0 (by rw [Ideal.mul_sup, ← hA, ← hB, mul_one])
  have e : Ideal.span {b} * A = Ideal.span {a} * B := by generalize Ideal.span {a} ⊔ Ideal.span {b} = G at *; rw [hA, hB, mul_right_comm]
  by_contra! n
  have l : A ≤ w.comap f := fun t o => by_contra fun z => n t z (Ideal.mem_span_singleton.1 ((e.le.trans Ideal.mul_le_left) (mul_comm b t ▸ Ideal.mul_mem_mul (Ideal.mem_span_singleton_self b) o)))
  refine (p.comap f).ne_top (top_le_iff.1 ((t.trans Ideal.one_eq_top).ge.trans (sup_le l fun u o => ?_)))
  obtain ⟨π, q, y⟩ := Ideal.mem_span_singleton_mul.1 (e.ge (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self a) o))
  have y := congrArg f y
  rw [map_mul, map_mul] at y
  refine (p.mem_or_mem (show s * f u ∈ w from ?_)).resolve_left s1
  rw [mul_left_cancel₀ a0 (show f a * (s * f u) = f a * (c * f π) by linear_combination f π * s2 - s * y)]
  exact w.mul_mem_left _ (l q)
variable [NumberField K]
theorem lr_dn (m0 : m ≠ 0) (h : IsPlaceOver₃ m w) {ν ν' : 𝓞 K} (n0 : ν ≠ 0) (x : IsNearAtPlace m w r (algebraMap _ _ ν) (algebraMap _ _ ν')) : ∃ t ∉ w.comap (algebraMap (𝓞 K) _), ν * m ^ r ∣ t * (ν' - ν) :=
  lr_loc _ h.1.isPrime ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).2 (mul_ne_zero n0 (pow_ne_zero _ (Nat.cast_ne_zero.2 m0)))) (by simpa [IsNearAtPlace] using x)
omit [NumberField K] in
theorem place_comap_algebraMap (h : IsPlaceOver₃ m w) : IsPlaceOver₃ m (w.comap (algebraMap (𝓞 K) _)) := ⟨have := h.1; CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal w, by simpa [Ideal.mem_comap] using h.2⟩
theorem lr_to (m0 : m ≠ 0) (h : IsPlaceOver₃ m w) {ν : 𝓞 K} (x : IsNearAtPlace m w r 1 (algebraMap _ _ ν)) : ν - 1 ∈ w.comap (algebraMap (𝓞 K) _) ^ r := by
  obtain ⟨t, u, v⟩ := lr_dn m0 h (one_ne_zero (α := 𝓞 K)) (by simpa using x)
  have := (place_comap_algebraMap (K := K) h).1
  exact (Ideal.IsMaximal.mul_mem_pow _ (Ideal.mem_of_dvd _ v (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow (place_comap_algebraMap h).2 r)))).resolve_left u
theorem lr_from (m0 : m ≠ 0) (r : ℕ) : ∃ r', ∀ (w : Ideal (𝓞 N)) (ν : 𝓞 K), IsPlaceOver₃ m w → ν - 1 ∈ w.comap (algebraMap (𝓞 K) _) ^ r' → IsNearAtPlace m w r 1 (algebraMap _ _ ν) := by
  classical
  refine ⟨(UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(m : 𝓞 K) ^ r})).card, fun w ν h x => ?_⟩
  have := (place_comap_algebraMap (K := K) h).1
  obtain ⟨Q, q, e⟩ := Ideal.eq_prime_pow_mul_coprime (I := Ideal.span {(m : 𝓞 K) ^ r}) (by simp [m0]) (w.comap (algebraMap (𝓞 K) _))
  obtain ⟨t, u, v⟩ := SetLike.not_le_iff_exists.1 fun l : Q ≤ _ => this.ne_top ((sup_eq_left.2 l).symm.trans q)
  exact ⟨_, v, by simpa [mul_comm] using map_dvd (algebraMap _ (𝓞 N)) (Ideal.mem_span_singleton.1 (e.ge (Ideal.mul_mem_mul (Ideal.pow_le_pow_right (Multiset.count_le_card _ _) x) u)))⟩
omit [NumberField K] in
theorem lr_up {v : Ideal (𝓞 K)} (h : IsPlaceOver₃ m v) : ∃ w : Ideal (𝓞 N), IsPlaceOver₃ m w ∧ w.comap (algebraMap _ _) = v := by
  have := h.1
  obtain ⟨w, a, rfl⟩ := exists_isMaximal_comap_eq K N v
  exact ⟨w, ⟨a, by simpa [Ideal.mem_comap] using h.2⟩, rfl⟩
end ProPGrothendieck.RestrictedRamification.B
