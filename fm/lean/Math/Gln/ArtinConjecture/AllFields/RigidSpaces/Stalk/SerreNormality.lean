import Gln.ArtinConjecture.SolubleLayers.Algebra.Normality.NormalDomains
import Gln.ArtinConjecture.SolubleLayers.Algebra.CohenMacaulay.FlatColonIdeals
namespace ArtinAllFields.Stalk
open IsLocalRing ArtinSoluble nonZeroDivisors

variable {A B : Type} [CommRing A] [CommRing B] [IsNoetherianRing A] [IsNoetherianRing B]

theorem exists_mem_ideal_nonZeroDivisors {I : Ideal A} (h : ∀ z, (∀ a ∈ I, z * a = 0) → z = 0) : ∃ a ∈ I, a ∈ A⁰ := by
  by_contra! n
  obtain ⟨z, m, ne⟩ := SetLike.exists_of_lt (Ideal.bot_lt_annihilator_of_disjoint_nonZeroDivisors (Set.disjoint_left.2 n))
  exact ne (h z fun a ha => congrArg Subtype.val (Module.mem_annihilator.1 m ⟨a, ha⟩))

theorem dvd_of_associatedPrimes {a b : B} (h : ∀ (Q : Ideal B) [Q.IsPrime] (y : B), (∀ q, q ∈ Q ↔ a ∣ q * y) →
    algebraMap B (Localization.AtPrime Q) a ∣ algebraMap B _ b) : a ∣ b := by
  by_contra n
  obtain ⟨Q, ass, le⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing B _ (mt (Ideal.Quotient.eq_zero_iff_dvd a b).1 n)
  obtain ⟨_, y, e⟩ := isAssociatedPrime_iff.1 ass
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  have E (q y : B) : q ∈ (⊥ : Submodule B (B ⧸ Ideal.span {a})).colon {Ideal.Quotient.mk _ y} ↔ a ∣ q * y :=
    Submodule.mem_colon_singleton.trans (Ideal.Quotient.eq_zero_iff_dvd a (q * y))
  have := h Q y fun q => by rw [e, E]
  rw [← Ideal.mem_span_singleton, ← Set.image_singleton, ← Ideal.map_span,
    IsLocalization.algebraMap_mem_map_algebraMap_iff Q.primeCompl] at this
  obtain ⟨s, m, d⟩ := this
  exact m (le ((E _ _).2 (Ideal.mem_span_singleton.1 d)))

def NormalAt (Q : Ideal B) [Q.IsPrime] : Prop := IsDomain (Localization.AtPrime Q) ∧ IsIntegrallyClosed (Localization.AtPrime Q)

theorem normal_of_dvd [IsLocalRing B] [IsReduced B] (h : ∀ a ∈ B⁰, ∀ b, (∀ (Q : Ideal B) [Q.IsPrime], NormalAt Q →
    algebraMap B (Localization.AtPrime Q) a ∣ algebraMap B _ b) → a ∣ b) : IsDomain B ∧ IsIntegrallyClosed B := by
  have : NoZeroDivisors B := ⟨fun {u v} z => by
    obtain ⟨a, m, reg⟩ := exists_mem_ideal_nonZeroDivisors (I := Ideal.span {u} ⊔ LinearMap.ker (LinearMap.toSpanSingleton B B u)) fun z h =>
      IsReduced.eq_zero z ⟨2, (sq z).trans (h z (Ideal.mem_sup_right (h u (Ideal.mem_sup_left (Ideal.mem_span_singleton_self u)))))⟩
    obtain ⟨c, x, (hx : x * u = 0), rfl⟩ := Ideal.mem_span_singleton_sup.1 m
    obtain ⟨e, he⟩ := h _ reg x fun Q _ n => by
      have := n.1
      have := congrArg (algebraMap B (Localization.AtPrime Q)) hx
      rw [map_mul, map_zero, mul_eq_zero] at this
      rcases this with h | h <;> simp [h]
    exact (isUnit_or_isUnit_one_sub_self e).imp (fun i => i.mul_right_eq_zero.1 (reg.2 _ (by linear_combination hx - u * he)))
      fun i => i.mul_right_eq_zero.1 (reg.2 _ (by linear_combination v * he + c * z))⟩
  have := NoZeroDivisors.to_isDomain B
  refine ⟨this, (isIntegrallyClosed_iff (FractionRing B)).2 fun {z} i => ?_⟩
  obtain ⟨b, a, reg, rfl⟩ := IsFractionRing.div_surjective (A := B) z
  have a0 := nonZeroDivisors.ne_zero reg
  obtain ⟨c, c0, d⟩ := (CA.isIntegral_div_iff a0 b).1 i
  obtain ⟨e, rfl⟩ := h a reg b fun Q _ n => by
    have := n.2
    exact CA.dvd_of_pow_dvd (c := algebraMap B _ c) (by simpa) (by simpa) fun n => by
      simpa using map_dvd (algebraMap B (Localization.AtPrime Q)) (d n)
  exact ⟨e, by simp [a0]⟩

omit [IsNoetherianRing A] in
theorem regular_of_ann {P : Ideal A} [P.IsPrime] {z : A} (n : z ∉ P) (h : ∀ a ∈ P, z * a = 0) :
    IsRegularLocalRing (Localization.AtPrime P) := by
  have : IsField (Localization.AtPrime P) := by
    rw [isField_iff_maximalIdeal_eq, ← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_eq_bot_iff_le_ker]
    exact fun a m => (IsLocalization.map_eq_zero_iff P.primeCompl _ _).2 ⟨⟨z, n⟩, h a m⟩
  let := this.toField
  infer_instance

variable [Algebra A B] [Module.Flat A B]
  (H : ∀ (Q : Ideal B) [Q.IsPrime], IsRegularLocalRing (Localization.AtPrime (Q.comap (algebraMap A B))) → NormalAt Q)
include H

theorem isReduced_of_flat [IsReduced A] : IsReduced B := by
  refine ⟨fun b n => zero_dvd_iff.1 (dvd_of_associatedPrimes fun Q pr y e => ?_)⟩
  simp only [zero_dvd_iff] at e
  suffices h : NormalAt Q by
    have := h.1
    simp [(n.map (algebraMap B (Localization.AtPrime Q))).eq_zero]
  refine H Q (by_contra fun n => ?_)
  obtain ⟨a, m, reg⟩ := exists_mem_ideal_nonZeroDivisors (I := Q.comap (algebraMap A B)) fun z h =>
    IsReduced.eq_zero z ⟨2, (sq z).trans (h z (by_contra fun m => n (regular_of_ann m h)))⟩
  have := FlatColon.mem (I := ⊥) (J := ⊥) (a := a) (y := y) (fun x => reg.1 x) (by simpa using (e _).1 m)
  exact pr.one_notMem ((e 1).2 (by simpa using this))

theorem normal_of_flat [IsDomain A] [IsIntegrallyClosed A] [IsLocalRing B] : IsDomain B ∧ IsIntegrallyClosed B := by
  have := isReduced_of_flat H
  refine normal_of_dvd fun a reg b h => dvd_of_associatedPrimes fun Q pr y e => h Q (H Q (by_contra fun n => ?_))
  set P := Q.comap (algebraMap A B)
  refine n (regular_of_ann (Ideal.IsPrime.one_notMem inferInstance) fun u hu => by_contra fun u0 => ?_)
  rw [one_mul] at u0
  obtain ⟨P', ass, le⟩ : ∃ P' ∈ associatedPrimes A (A ⧸ Ideal.span {u}), P ≤ P' := by
    refine (P.subset_union_prime_finite (associatedPrimes.finite ..) (f := id) 0 0 fun _ h _ _ => h.1).1 fun v hv =>
      (biUnion_associatedPrimes_eq_zero_divisors A (A ⧸ Ideal.span {u})).ge (by_contra fun n => ?_)
    obtain ⟨y₁, h₁⟩ := (e _).1 hu
    obtain ⟨y₂, h₂⟩ := (e _).1 hv
    have := FlatColon.mem (I := .span {u}) (J := .span {u}) (a := v) (y := y₁) fun x m => by_contra fun k =>
      n ⟨Ideal.Quotient.mk _ x, mt Ideal.Quotient.eq_zero_iff_mem.1 k, Ideal.Quotient.eq_zero_iff_mem.2 m⟩
    simp only [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at this
    obtain ⟨z, rfl⟩ := this ⟨y₂, sub_eq_zero.1 (reg.2 _ (by linear_combination algebraMap A B u * h₂ - algebraMap A B v * h₁))⟩
    have := FlatColon.prime (I := ⊥) (a := u) inferInstance u0 (y := 1 * y - a * z)
    simp only [Ideal.map_bot, Ideal.mem_bot] at this
    exact pr.one_notMem ((e 1).2 ⟨z, sub_eq_zero.1 (this (by linear_combination h₁))⟩)
  have := CA.isDiscreteValuationRing_of_height_one P (le_antisymm ((Ideal.height_mono le).trans (CA.height_of_isAssociatedPrime u0 ass).le)
    (Order.one_le_iff_ne_zero.2 fun z => u0 ((Ideal.height_eq_zero_iff_eq_bot.1 z).le hu)))
  exact n inferInstance

end ArtinAllFields.Stalk
