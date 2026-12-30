import Gln.ArtinConjecture.AllFields.BaseChange.ConicCount.Defs
import Gln.ArtinConjecture.AllFields.BaseChange.IntersectionLength.RegularIwasawaAlgebra
import Gln.ArtinConjecture.AllFields.BaseChange.ConicCount.CohenMacaulay
import Gln.ArtinConjecture.AllFields.BaseChange.IntersectionLength.Rank
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.LargeLevelJetDerivation
open ArtinAllFields ArtinAllFields.BaseChange₃ ArtinSoluble Iwasawa Fld IsLocalRing

theorem height_quotient_add_one_le {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] (J : Ideal R) (hJ : J ≠ ⊥)
    (Q : Ideal (R ⧸ J)) [Q.IsPrime] : Q.height + 1 ≤ (Q.comap (Ideal.Quotient.mk J)).height := by
  obtain ⟨l, hl, hlen⟩ := Q.exists_ltSeries_length_eq_height
  let c : PrimeSpectrum (R ⧸ J) → PrimeSpectrum R := PrimeSpectrum.comap (Ideal.Quotient.mk J)
  have hc : StrictMono c := fun a b h => by
    refine lt_of_le_not_ge (Ideal.comap_mono (le_of_lt h : a ≤ b)) fun k => not_le_of_gt h ?_
    exact (Ideal.comap_le_comap_iff_of_surjective _ Ideal.Quotient.mk_surjective _ _).1 k
  let l' : LTSeries (PrimeSpectrum R) := (l.map c hc).cons ⟨⊥, Ideal.isPrime_bot⟩ (by
    refine lt_of_le_not_ge (show (⊥ : Ideal R) ≤ _ from bot_le) fun k => hJ (le_bot_iff.1 ?_)
    intro x hx
    refine k ?_
    show Ideal.Quotient.mk J x ∈ (l.head).asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hx]
    exact zero_mem _)
  have e := Order.length_le_height_last (p := l')
  have last : l'.last = c l.last := by simp [l']
  rw [last, ← PrimeSpectrum.height_eq_orderHeight] at e
  rw [← hlen]
  refine le_trans (le_of_eq ?_) (e.trans (le_of_eq ?_))
  · simp [l']
  · simp [c, hl]

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} (T : F.Lev) (W : Type) [CommRing W] [IsCoef p W]

def ClosedFibreHeightBound : Prop := ∀ (r : ℕ) (f : Fin r → Iwasawa W T.LevelClassGroup) (𝔓 : Ideal (Iwasawa W T.LevelClassGroup)),
  𝔓 ∈ (fib T W ⊔ Ideal.span (Set.range f)).minimalPrimes → (𝔓.comap (coef T W)).height ≤ (r + 1 : ℕ)

abbrev Free : Type := T.LevelClassGroup ⧸ CommGroup.torsion T.LevelClassGroup

def toFree : T.LevelClassGroup →ₜ* Free T := ⟨QuotientGroup.mk' _, continuous_quotient_mk'⟩

def π : Iwasawa W T.LevelClassGroup →+* Iwasawa W (Free T) := (push W (toFree T)).toRingHom

theorem π_surjective : Function.Surjective (π T W) := push_surjective (QuotientGroup.mk'_surjective _)

theorem ker_π : RingHom.ker (π T W) = tors W T.LevelClassGroup :=
  (ker_push (toFree T)).trans (congrArg (augIdeal W) (Set.ext fun a => QuotientGroup.eq_one_iff a))

instance isCM_free : IsCM (Iwasawa W (Free T)) :=
  have := isDiscreteValuationRing_of_isCoef W
  Near.isCohenMacaulay_of_isRegularRing _

theorem p_ne_zero : (p : Iwasawa W (Free T)) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero

variable {T W}

theorem height_le (hh : ClosedFibreHeightBound T W) (Q : Ideal (Iwasawa W (Free T))) [Q.IsPrime] (hp : (p : Iwasawa W (Free T)) ∈ Q) :
    ((Q.comap (π T W)).comap (coef T W)).height ≤ Q.height := by
  classical
  let J : Ideal (Iwasawa W (Free T)) := Ideal.span {(p : Iwasawa W (Free T))}
  let q := Ideal.Quotient.mk J
  have hJQ : RingHom.ker q ≤ Q := by rw [Ideal.mk_ker, Ideal.span_singleton_le_iff_mem]; exact hp
  have := Ideal.map_isPrime_of_surjective (f := q) Ideal.Quotient.mk_surjective hJQ
  obtain ⟨s, hs, hcard⟩ := (Q.map q).exists_finset_card_eq_height_of_isNoetherianRing
  let g := q.comp (π T W)
  have hg : Function.Surjective g := Ideal.Quotient.mk_surjective.comp (π_surjective T W)
  have kerg : RingHom.ker g = fib T W := by
    rw [← RingHom.comap_ker, Ideal.mk_ker, fib, IsCoef.maximalIdeal_eq, Ideal.map_span, Set.image_singleton, map_natCast,
      show J = (Ideal.span {(p : Iwasawa W T.LevelClassGroup)}).map (π T W) by rw [Ideal.map_span, Set.image_singleton, map_natCast],
      Ideal.comap_map_of_surjective _ (π_surjective T W), ← RingHom.ker_eq_comap_bot, ker_π]
  let f : Fin s.card → Iwasawa W T.LevelClassGroup := fun i => (hg (s.equivFin.symm i).1).choose
  have hf : ∀ i, g (f i) = (s.equivFin.symm i).1 := fun i => (hg (s.equivFin.symm i).1).choose_spec
  have hspan : (Ideal.span (Set.range f)).map g = Ideal.span (s : Set _) := by
    rw [Ideal.map_span, ← Set.range_comp]
    congr 1
    ext x
    refine ⟨?_, fun hx => ⟨s.equivFin ⟨x, hx⟩, by simp [hf]⟩⟩
    rintro ⟨i, rfl⟩
    simp [hf]
  have hQ : Q.comap (π T W) = (Q.map q).comap g := by
    rw [← Ideal.comap_comap, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      sup_eq_left.2 hJQ]
  have hmin : Q.comap (π T W) ∈ (fib T W ⊔ Ideal.span (Set.range f)).minimalPrimes := by
    rw [hQ, show fib T W ⊔ Ideal.span (Set.range f) = (Ideal.span (s : Set _)).comap g by
      rw [← hspan, Ideal.comap_map_of_surjective _ hg, ← RingHom.ker_eq_comap_bot, kerg, sup_comm]]
    exact Ideal.minimalPrimes_comap_of_surjective hg hs
  refine (hh _ f _ hmin).trans ?_
  rw [Nat.cast_add, Nat.cast_one, hcard]
  refine (height_quotient_add_one_le J ?_ (Q.map q)).trans (le_of_eq ?_)
  · simpa [J, Ideal.span_singleton_eq_bot] using p_ne_zero T W
  · rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot, sup_eq_left.2 hJQ]

theorem comap_le_of_tors {P : Ideal (Iwasawa W T.LevelClassGroup)} (h : tors W T.LevelClassGroup ≤ P) : (P.map (π T W)).comap (π T W) = P := by
  rw [Ideal.comap_map_of_surjective _ (π_surjective T W), ← RingHom.ker_eq_comap_bot, ker_π, sup_eq_left.2 h]

theorem memAt_down {P : Ideal (Iwasawa W (Free T))} {a b x : Iwasawa W T.LevelClassGroup}
    (h : MemAt (P.comap (π T W)) (tors W T.LevelClassGroup ⊔ Ideal.span {b, a}) x) : MemAt P (Ideal.ofList [π T W a, π T W b]) (π T W x) := by
  obtain ⟨s, hs, h⟩ := h
  refine ⟨π T W s, hs, ?_⟩
  rw [← map_mul]
  have := Ideal.mem_map_of_mem (π T W) h
  rw [Ideal.map_sup, Ideal.map_span, (Ideal.map_eq_bot_iff_le_ker _).2 (ker_π T W).ge, bot_sup_eq] at this
  simpa [Ideal.ofList_cons, Ideal.span_insert, sup_comm, Set.image_insert_eq] using this

theorem memAt_up {P : Ideal (Iwasawa W (Free T))} {a b x : Iwasawa W T.LevelClassGroup}
    (h : MemAt P (Ideal.ofList [π T W a, π T W b]) (π T W x)) : MemAt (P.comap (π T W)) (tors W T.LevelClassGroup ⊔ Ideal.span {b, a}) x := by
  obtain ⟨s, hs, h⟩ := h
  obtain ⟨s, rfl⟩ := π_surjective T W s
  refine ⟨s, hs, ?_⟩
  have e : (Ideal.span {b, a}).map (π T W) = Ideal.ofList [π T W a, π T W b] := by
    simp [Ideal.map_span, Ideal.ofList_cons, Ideal.span_insert, Ideal.map_sup, sup_comm]
  rw [← map_mul, ← e, ← Ideal.mem_comap, Ideal.comap_map_of_surjective _ (π_surjective T W), ← RingHom.ker_eq_comap_bot, ker_π,
    sup_comm] at h
  exact h

theorem cancel_pow {P : Ideal (Iwasawa W T.LevelClassGroup)} [P.IsPrime] (ht : tors W T.LevelClassGroup ≤ P) {a b : Iwasawa W T.LevelClassGroup}
    (h : Near.HasExpectedHeight (P.map (π T W)) [(p : Iwasawa W (Free T)), π T W a, π T W b]) (n : ℕ) :
    ∀ x, (p : Iwasawa W T.LevelClassGroup) ^ n * x ∈ tors W T.LevelClassGroup ⊔ Ideal.span {b, a} → MemAt P (tors W T.LevelClassGroup ⊔ Ideal.span {b, a}) x := by
  have := Ideal.map_isPrime_of_surjective (π_surjective T W) ((ker_π T W).trans_le ht)
  induction n with
  | zero => exact fun x hx => ⟨1, P.one_notMem, by simpa using hx⟩
  | succ n ih =>
    intro x hx
    rw [pow_succ', mul_assoc] at hx
    have hd : (p : Iwasawa W (Free T)) * π T W ((p : Iwasawa W T.LevelClassGroup) ^ n * x) ∈ Ideal.ofList [π T W a, π T W b] := by
      have := Ideal.mem_map_of_mem (π T W) hx
      rw [Ideal.map_sup, Ideal.map_span, (Ideal.map_eq_bot_iff_le_ker _).2 (ker_π T W).ge, bot_sup_eq, map_mul, map_natCast] at this
      simpa [Ideal.ofList_cons, Ideal.span_insert, sup_comm, Set.image_insert_eq] using this
    have := memAt_up (h.cancel _ hd)
    rw [comap_le_of_tors ht] at this
    obtain ⟨s, hs, k⟩ := this
    obtain ⟨t, hts, l⟩ := ih (s * x) (by rwa [mul_left_comm])
    exact ⟨t * s, ‹P.IsPrime›.mul_notMem hts hs, by rwa [mul_assoc]⟩

end ArtinAllFieldsProofs.LargeLevelJetDerivation
