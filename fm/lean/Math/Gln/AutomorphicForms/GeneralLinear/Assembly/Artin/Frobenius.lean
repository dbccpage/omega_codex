import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.InfinitePlaces
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly

open NumberField IsDedekindDomain Filter RamanujanSelberg

namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Main.Top

theorem fr_pow {R : Type} [CommRing R] {I : Ideal R} {x y : R} (h : x - y ∈ I) (n : ℕ) : x ^ n - y ^ n ∈ I :=
  I.mem_of_dvd (sub_dvd_pow_sub_pow x y n) h

attribute [local instance] Ideal.Quotient.field in
theorem s_fr : St_fr := by
  intro K M _ _ _ _ _ _
  have mul : ∀ (Q : Pl M) n n' (g g' : Gal(M/K)), IsFr Q n g → IsFr Q n' g' → IsFr Q (n * n') (g * g') := fun Q n n' g g' h h' x => by
    have := add_mem (h (g' • x)) (fr_pow (h' x) n)
    rwa [sub_add_sub_cancel, ← mul_smul, ← pow_mul, mul_comm n'] at this
  refine ⟨(numberFieldPlaces_aux_holds K M).2.1, fun Q => ?_, fun Q n n' g g' _ => mul Q n n' g g', fun Q n g j _ h => ?_, fun Q n g g' h h' x => ?_,
    fun Q n g m ζ hζ hm h => ?_, fun Q g c e k he h => ?_, ?_⟩
  · have := Q.isPrime
    have : Finite (𝓞 M ⧸ Q.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ Q.ne_bot
    obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) Gal(M/K) Q.asIdeal
    exact ⟨σ, hσ⟩
  · induction j with
    | zero => intro x; simp
    | succ j ih => rw [pow_succ, pow_succ]; exact mul Q _ _ _ _ ih h
  · simpa [mul_smul] using sub_mem (h (g'⁻¹ • x)) (h' (g'⁻¹ • x))
  · have m0 : m ≠ 0 := by rintro rfl; exact hm (by simp)
    let z : 𝓞 M := ⟨ζ, hζ.isIntegral (Nat.pos_of_ne_zero m0)⟩
    have hz : z ^ m = 1 := RingOfIntegers.coe_injective (by rw [map_pow, map_one]; exact hζ.pow_eq_one)
    have := congrArg (algebraMap (𝓞 M) M) (Proofs₂.CyclotomicCharacterImage.pow_root (MulSemiringAction.toAlgHom (𝓞 K) (𝓞 M) g) Q.asIdeal n h hz hm)
    rw [map_pow] at this
    exact this
  · set v := Q.under (𝓞 K)
    have := v.isMaximal
    have : Finite (𝓞 K ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot
    have := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
    have cd : Fintype.card (𝓞 K ⧸ v.asIdeal) = c ^ e := by rw [← he, ← Nat.card_eq_fintype_card]; rfl
    have c1 : 1 < c ^ e := cd ▸ Fintype.one_lt_card
    have c2 : 1 < c := by
      by_contra hc
      have : c ^ e ≤ 1 := pow_le_one₀ (Nat.zero_le c) (not_lt.1 hc)
      omega
    have all : ∀ y : 𝓞 K ⧸ v.asIdeal, y = y ^ c ^ k := fun y => by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [← map_pow, Ideal.Quotient.eq]
      have := h (algebraMap (𝓞 K) (𝓞 M) x)
      rw [smul_algebraMap, ← map_pow, ← map_sub] at this
      exact this
    have d : c ^ e - 1 ∣ c ^ k - 1 := by
      rw [← cd]
      refine (FiniteField.forall_pow_eq_one_iff _ _).1 fun u => ?_
      have h1 : u = u ^ c ^ k := Units.ext (by simpa using all u)
      have h2 : c ^ k = c ^ k - 1 + 1 := (Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega))).symm
      rw [h2, pow_succ] at h1
      exact (mul_eq_right.1 h1.symm)
    have := Nat.pow_sub_one_mod_pow_sub_one c e k
    rw [Nat.mod_eq_zero_of_dvd d] at this
    refine Nat.dvd_of_mod_eq_zero (by_contra fun hne => ?_)
    have := Nat.one_lt_pow hne c2
    omega
  · obtain ⟨T, hT⟩ := number_field_places_unramified_statement K M
    filter_upwards [T.eventually_cofinite_notMem] with v hv Q hQ g h
    have : g ∈ Q.asIdeal.inertia Gal(M/K) := fun x => by simpa using h x
    rwa [hT Q (hQ ▸ hv), Subgroup.mem_bot] at this

end GeneralLinearForms.LanglandsGroupStatements
