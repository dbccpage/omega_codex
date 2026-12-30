import Mathlib

namespace ArthurParameters.Ambient.Zip

open RingHom IsLocalRing

variable {R : Type} [CommRing R] {I J : Ideal R} {K L : Type} [Field K] [Field L]

theorem exists_centre (g : R →+* L) [J.IsPrime] (h : ker g ≤ J) :
    ∃ (O : ValuationSubring L) (y : R →+* O), O.subtype.comp y = g ∧ ker ((residue O).comp y) = J := by
  let f : Localization.AtPrime J →+* L := IsLocalization.lift (M := J.primeCompl) (g := g) fun y => Ne.isUnit fun z => y.2 (h z)
  obtain ⟨O, m, loc⟩ := exists_factor_valuationRing f
  refine ⟨O, (f.codRestrict O.toSubring m).comp (algebraMap R _), RingHom.ext fun r => IsLocalization.lift_eq _ r, Ideal.ext fun r => ?_⟩
  rw [mem_ker, comp_apply, residue_eq_zero_iff, ← IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime J) J]
  exact (@isUnit_map_iff _ _ _ _ _ _ _ _ loc _).not

variable (I) in
structure Rule where
  Val {K : Type} [Field K] : (R →+* K) → K → Prop
  unique {K : Type} [Field K] {x : R →+* K} {c c' : K} : I ≤ ker x → Val x c → Val x c' → c = c'
  exists_val {O : Type} [CommRing O] [IsDomain O] [ValuationRing O] (x : R →+* O) : I ≤ ker x →
    ∃ c, ∀ (K : Type) [Field K] (f : O →+* K), Val (f.comp x) (f c)

namespace Rule

variable (V : Rule I)

theorem transfer {x : R →+* K} {y : R →+* L} {r : R} (h : I ≤ ker x) (e : ker y = ker x) (v : V.Val y (y r)) : V.Val x (x r) := by
  have := ker_isPrime x
  obtain ⟨c, k⟩ := V.exists_val (algebraMap R (ker x).ResidueField) (by simpa using h)
  have lift {L : Type} [Field L] (y : R →+* L) (e : ker y = ker x) : ∃ f : (ker x).ResidueField →+* L, f.comp (algebraMap ..) = y :=
    have u : (ker x).primeCompl ≤ (IsUnit.submonoid L).comap y := fun r n => Ne.isUnit fun z => n (e.le z)
    ⟨Ideal.ResidueField.lift _ y e.ge u, RingHom.ext (Ideal.ResidueField.lift_algebraMap _ y e.ge u)⟩
  obtain ⟨f, a⟩ := lift y e
  obtain ⟨g, b⟩ := lift x rfl
  obtain rfl : c = algebraMap R _ r := f.injective ((V.unique (h.trans e.ge) (a ▸ k _ f) v).trans congr($a r).symm)
  simpa only [← comp_apply, b] using k _ g

theorem exists_mem {O : ValuationSubring L} (y : R →+* O) {c : L} (h : I ≤ ker (O.subtype.comp y)) (v : V.Val (O.subtype.comp y) c) :
    ∃ m : c ∈ O, V.Val ((residue O).comp y) (residue O ⟨c, m⟩) := by
  obtain ⟨d, k⟩ := V.exists_val y fun r m => Subtype.ext (h m)
  obtain rfl := V.unique h v (k _ _)
  exact ⟨d.2, k ..⟩

theorem isIntegral [Algebra R L] {c : L} (h : I ≤ ker (algebraMap R L)) (v : V.Val (algebraMap R L) c) : IsIntegral R c := by
  by_contra n
  have : IsIntegrallyClosedIn (integralClosure R L).toSubring L := inferInstanceAs (IsIntegrallyClosedIn (integralClosure R L) L)
  obtain ⟨O, l, n⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn (R := (integralClosure R L).toSubring) n
  exact n (V.exists_mem (O := O) ((algebraMap R L).codRestrict O fun _ => l isIntegral_algebraMap) h v).1

def PowEqOnZeroLocus (J : Ideal R) (n : ℕ) (r : R) : Prop := ∀ (K : Type) [Field K] (x : R →+* K) (c : K), J ≤ ker x → V.Val x c → c ^ n = x r

def pow (n : ℕ) : Rule I where
  Val x d := ∃ c, V.Val x c ∧ c ^ n = d
  unique := by rintro _ _ x _ _ h ⟨c, a, rfl⟩ ⟨d, b, rfl⟩; rw [V.unique h a b]
  exists_val x h := let ⟨c, k⟩ := V.exists_val x h; ⟨c ^ n, fun _ _ f => ⟨_, k _ f, by simp⟩⟩

theorem is_of_generic {g : R →+* L} {c : L} {n : ℕ} {r : R} (h : I ≤ ker g) (v : V.Val g c) (e : c ^ n = g r) : V.PowEqOnZeroLocus (ker g) n r := by
  intro K _ x d l w
  have := ker_isPrime x
  obtain ⟨O, y, rfl, k⟩ := exists_centre g l
  exact (V.pow n).unique (h.trans l) ⟨d, w, rfl⟩ ((V.pow n).transfer (h.trans l) k ((V.pow n).exists_mem y h ⟨c, v, e⟩).2)

variable {V} in
theorem PowEqOnZeroLocus.pow {n : ℕ} {r : R} (h : V.PowEqOnZeroLocus J n r) (m : ℕ) : V.PowEqOnZeroLocus J (n * m) (r ^ m) := fun _ _ x c l v => by rw [pow_mul, h _ x c l v, map_pow]

variable (p : ℕ) [hp : Fact p.Prime] [CharP R p]

theorem charP (x : R →+* K) : CharP K p := (CharP.charP_iff_prime_eq_zero hp.out).2 (by rw [← map_natCast x]; simp)

theorem exists_of_prime [J.IsPrime] (h : I ≤ J) (ih : ∀ b ∉ J, ∃ e r, V.PowEqOnZeroLocus (.span {b} ⊔ J) (p ^ e) r) : ∃ e r, V.PowEqOnZeroLocus J (p ^ e) r := by
  let L := J.ResidueField
  have k : ker (algebraMap R L) = J := J.ker_algebraMap_residueField
  have := charP p (algebraMap R L)
  obtain ⟨c, v⟩ := V.exists_val (algebraMap R L) (k.symm ▸ h)
  replace v : V.Val (algebraMap R L) c := v _ (.id _)
  let A := Algebra.adjoin R {c}
  obtain ⟨b, n, cond⟩ : ∃ b ∉ J, ∀ a ∈ A.toSubmodule, b • a ∈ (⊥ : Subalgebra R L) := by
    refine Submodule.fg_induction (motive := fun M _ => ∃ b ∉ J, ∀ a ∈ M, b • a ∈ (⊥ : Subalgebra R L)) (fun x => ?_) ?_ _
      (V.isIntegral (k.symm ▸ h) v).fg_adjoin_singleton
    · obtain ⟨⟨a, b, n⟩, e⟩ := IsLocalization.surj (nonZeroDivisors (R ⧸ J)) x
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
      refine ⟨b, fun m => nonZeroDivisors.ne_zero n (Ideal.Quotient.eq_zero_iff_mem.2 m), fun y m => ?_⟩
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 m
      rw [smul_comm]; refine Subalgebra.smul_mem _ (Algebra.mem_bot.2 ⟨a, ?_⟩) _
      rw [Algebra.smul_def, mul_comm]; exact e.symm
    · rintro M M' - - ⟨b, n, u⟩ ⟨b', n', u'⟩
      refine ⟨b * b', Ideal.IsPrime.mul_notMem ‹_› n n', fun a m => ?_⟩
      obtain ⟨x, mx, y, m', rfl⟩ := Submodule.mem_sup.1 m
      rw [smul_add, mul_smul, mul_smul, smul_comm]; exact add_mem (Subalgebra.smul_mem _ (u x mx) _) (Subalgebra.smul_mem _ (u' y m') _)
  obtain ⟨e, r, is⟩ := ih b n
  let c' : A := ⟨c, Algebra.self_mem_adjoin_singleton R c⟩
  obtain ⟨m, rad⟩ : c' ^ p ^ e - algebraMap R A r ∈ (Ideal.span {algebraMap R A b}).radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro P ⟨l, _⟩
    obtain ⟨O, y, a, rfl⟩ := exists_centre (J := P) A.val.toRingHom fun z h => (Subtype.ext h : z = 0) ▸ P.zero_mem
    have a' : O.subtype.comp (y.comp (algebraMap R A)) = algebraMap R L := by rw [← comp_assoc, a]; rfl
    obtain ⟨m, w⟩ := V.exists_mem (y.comp (algebraMap R A)) (by rwa [a', k]) (a'.symm ▸ v)
    rw [sub_mem_ker_iff, map_pow, comp_apply, show y c' = ⟨c, m⟩ from Subtype.ext congr($a c')]
    refine is _ _ _ (sup_le ((Ideal.span_singleton_le_iff_mem _).2 (l (Ideal.mem_span_singleton_self _))) fun z m => ?_) w
    simp [show algebraMap R A z = 0 from Subtype.ext (k.ge m)]
  obtain ⟨a, d⟩ := Ideal.mem_span_singleton.1 (Ideal.pow_mem_of_pow_mem _ rad (Nat.lt_pow_self hp.out.one_lt).le)
  obtain ⟨t, u⟩ := Algebra.mem_bot.1 (cond a a.2)
  refine ⟨e + m, t + r ^ p ^ m, k ▸ V.is_of_generic (k.symm ▸ h) v ?_⟩
  replace d : (c ^ p ^ e - algebraMap R L r) ^ p ^ m = algebraMap R L b * a := congr($d.1)
  rw [map_add, u, Algebra.smul_def, ← d, sub_pow_char_pow, map_pow]; ring

theorem exists_is [IsNoetherianRing R] : ∃ e r, V.PowEqOnZeroLocus I (p ^ e) r := by
  suffices ∀ J, I ≤ J → ∃ e r, V.PowEqOnZeroLocus J (p ^ e) r from this I le_rfl
  intro J
  induction J using WellFoundedGT.induction with | _ J ih => ?_
  intro h
  replace ih (b) (n : b ∉ J) := ih (Ideal.span {b} ⊔ J) (by simpa) (le_sup_of_le_right h)
  by_cases prime : J.IsPrime
  · exact V.exists_of_prime p h ih
  obtain rfl | ⟨a, n, b, n', m⟩ := Ideal.not_isPrime_iff.1 prime
  · exact ⟨0, 0, fun _ _ x _ l => (ker_ne_top x (top_le_iff.1 l)).elim⟩
  obtain ⟨e, r, r', u, u'⟩ : ∃ e r r', V.PowEqOnZeroLocus (.span {a} ⊔ J) (p ^ e) r ∧ V.PowEqOnZeroLocus (.span {b} ⊔ J) (p ^ e) r' := by
    obtain ⟨⟨e, r, u⟩, e', r', u'⟩ := And.intro (ih a n) (ih b n')
    exact ⟨e + e', _, _, pow_add p .. ▸ u.pow _, by rw [add_comm, pow_add]; exact u'.pow _⟩
  obtain ⟨i, rad⟩ : r - r' ∈ ((.span {a} ⊔ J) ⊔ (.span {b} ⊔ J) : Ideal R).radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro P ⟨l, _⟩
    rw [← P.ker_algebraMap_residueField] at l ⊢
    obtain ⟨l, l'⟩ := sup_le_iff.1 l
    obtain ⟨c, v⟩ := V.exists_val (algebraMap R P.ResidueField) ((le_sup_of_le_right h).trans l)
    exact (sub_mem_ker_iff _).2 ((u _ _ c l (v _ (.id _))).symm.trans (u' _ _ c l' (v _ (.id _))))
  obtain ⟨s, ms, t, mt, st⟩ := Submodule.mem_sup.1 (Ideal.pow_mem_of_pow_mem _ rad (Nat.lt_pow_self hp.out.one_lt).le)
  rw [sub_pow_char_pow] at st
  refine ⟨e + i, r ^ p ^ i - s, fun K _ x c l v => ?_⟩
  obtain z | z := mul_eq_zero.1 ((map_mul x a b).symm.trans (l m)) <;> have l := sup_le ((Ideal.span_singleton_le_iff_mem (ker x)).2 z) l
  · rw [pow_add, u.pow _ _ x c l v, map_sub, l ms, sub_zero]
  · rw [pow_add, u'.pow _ _ x c l v, show r ^ p ^ i - s = r' ^ p ^ i + t by linear_combination -st, map_add, l mt, add_zero]

end Rule

end ArthurParameters.Ambient.Zip
