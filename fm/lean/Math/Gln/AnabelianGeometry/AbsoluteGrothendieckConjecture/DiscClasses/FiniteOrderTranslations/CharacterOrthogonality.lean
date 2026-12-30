import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.FiniteOrderTranslations.QuotientCharacters
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

namespace AbsoluteGrothendieck.DiscClassDeformation.FiniteOrderTranslations
noncomputable section

theorem finite_addChar_and_exists_apply_ne_one (Q F : Type) [AddCommGroup Q] [Finite Q] [Field F] [IsAlgClosed F] [CharZero F] :
    Finite (AddChar Q F) ∧ ∀ a : Q, a ≠ 0 → ∃ ψ : AddChar Q F, ψ a ≠ 1 := by
  haveI : NeZero ((Monoid.exponent (Multiplicative Q) : ℕ) : F) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  constructor
  · haveI : Finite (Multiplicative Q →* Fˣ) := Nat.finite_of_card_ne_zero (by
      rw [CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity]; exact Nat.card_pos.ne')
    refine Finite.of_injective (fun ψ : AddChar Q F => ψ.toMonoidHom.toHomUnits) fun ψ φ e => ?_
    ext a
    have := congrArg (fun u : Multiplicative Q →* Fˣ => (u (Multiplicative.ofAdd a) : F)) e
    simpa using this
  · intro a ha
    obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (Multiplicative Q) F
      (a := Multiplicative.ofAdd a) (by simpa using ha)
    refine ⟨AddChar.toMonoidHomEquiv.symm ((Units.coeHom F).comp φ), ?_⟩
    simpa using hφ

theorem exists_orthogonal_quotient_addChars {A : Type} [AddCommGroup A] (T : AddSubgroup A) (Ξ : Finset A)
    (hΞ : ∀ a, ∃! ξ, ξ ∈ Ξ ∧ a - ξ ∈ T) (F : Type) [Field F] [IsAlgClosed F] [CharZero F] :
    ∃ (q : ℕ) (χ : Fin q → AddChar A F), q ≠ 0 ∧ (∀ t a, a ∈ T → χ t a = 1) ∧
      (∀ a, a ∉ T → ∑ t, χ t a = 0) ∧ ∀ t t', t ≠ t' → ∑ c ∈ Ξ, χ t c * χ t' (-c) = 0 := by
  classical
  have hb : Function.Bijective fun ξ : Ξ => (QuotientAddGroup.mk (ξ : A) : A ⧸ T) := by
    constructor
    · intro x y e
      have e' : (x : A) - y ∈ T := QuotientAddGroup.eq_iff_sub_mem.mp e
      exact Subtype.ext ((hΞ x).unique ⟨x.2, by simp⟩ ⟨y.2, e'⟩)
    · intro c
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective c
      obtain ⟨ξ, ⟨hξ, hT⟩, -⟩ := hΞ a
      exact ⟨⟨ξ, hξ⟩, (QuotientAddGroup.eq_iff_sub_mem.mpr hT).symm⟩
  haveI : Finite (A ⧸ T) := Finite.of_surjective _ hb.2
  haveI : Fintype (A ⧸ T) := Fintype.ofFinite _
  obtain ⟨hf, hs⟩ := finite_addChar_and_exists_apply_ne_one (A ⧸ T) F
  haveI : Fintype (AddChar (A ⧸ T) F) := Fintype.ofFinite _
  let e := (Fintype.equivFin (AddChar (A ⧸ T) F)).symm
  refine ⟨_, fun t => (e t).compAddMonoidHom (QuotientAddGroup.mk' T), Fintype.card_ne_zero, fun t a ha => ?_,
    fun a ha => ?_, fun t t' htt => ?_⟩
  · simp [(QuotientAddGroup.eq_zero_iff a).mpr ha]
  · obtain ⟨ψ, hψ⟩ := hs (QuotientAddGroup.mk a) fun h0 => ha ((QuotientAddGroup.eq_zero_iff a).mp h0)
    have h1 := AddChar.sum_eq_zero_iff_ne_zero (ψ := AddChar.doubleDualEmb (M := F) (QuotientAddGroup.mk a : A ⧸ T))
    rw [← h1.mpr fun h0 => hψ (by simpa using DFunLike.congr_fun h0 ψ)]
    exact Equiv.sum_comp e fun φ => φ (QuotientAddGroup.mk a)
  · have h1 := AddChar.sum_eq_zero_iff_ne_zero (ψ := e t - e t')
    rw [← h1.mpr (sub_ne_zero.mpr fun h0 => htt (e.injective h0)), ← Finset.sum_coe_sort,
      ← hb.sum_comp fun c => (e t - e t') c]
    exact Finset.sum_congr rfl fun c _ => by simp [AddChar.sub_apply]
end
end AbsoluteGrothendieck.DiscClassDeformation.FiniteOrderTranslations
