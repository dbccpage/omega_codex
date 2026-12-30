import Mathlib
set_option autoImplicit false
open scoped nonZeroDivisors
noncomputable section
namespace ArtinGaloisProofs.f2_21k

def cond {A K : Type} [CommRing A] [CommRing K] [Algebra A K] (z : K) : Ideal A where
  carrier := {t | ∃ b, algebraMap A K t * z = algebraMap A K b}
  add_mem' := by
    rintro s t ⟨b, hb⟩ ⟨b', hb'⟩
    exact ⟨b + b', by rw [map_add, add_mul, hb, hb', map_add]⟩
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := by
    rintro r t ⟨b, hb⟩
    exact ⟨r * b, by rw [smul_eq_mul, map_mul, mul_assoc, hb, map_mul]⟩

theorem pow_mem_cond {A : Type} [CommRing A] [IsDomain A] (a0 : A)
    [IsIntegrallyClosed (Localization.Away a0)] (z : FractionRing A) (hz : IsIntegral A z) :
    ∃ k : ℕ, a0 ^ k ∈ cond z := by
  by_cases h0 : a0 = 0
  · exact ⟨1, 0, by simp [h0]⟩
  let : Algebra (Localization.Away a0) (FractionRing A) :=
    IsLocalization.localizationAlgebraOfSubmonoidLe _ _ (Submonoid.powers a0) A⁰
      (powers_le_nonZeroDivisors_of_noZeroDivisors h0)
  have : IsScalarTower A (Localization.Away a0) (FractionRing A) :=
    IsLocalization.localization_isScalarTower_of_submonoid_le _ _ _ _ _
  have : IsFractionRing (Localization.Away a0) (FractionRing A) :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Submonoid.powers a0) _ _
  obtain ⟨w, hw⟩ := (IsIntegrallyClosed.isIntegral_iff (K := FractionRing A)).1
    (hz.tower_top (A := Localization.Away a0))
  obtain ⟨⟨b, _, k, rfl⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers a0) w
  refine ⟨k, b, ?_⟩
  have := congrArg (algebraMap (Localization.Away a0) (FractionRing A))
    (IsLocalization.mk'_spec (Localization.Away a0) b (⟨a0 ^ k, k, rfl⟩ : Submonoid.powers a0))
  rw [map_mul, hw, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply] at this
  rw [mul_comm]; exact this

theorem away_bij {A : Type} [CommRing A] [IsDomain A] (J0 : Ideal A)
    (hJ0 : ∀ a0 ∈ J0, IsIntegrallyClosed (Localization.Away a0)) (a : A) (ha : a ∈ J0.radical) :
    Function.Bijective (Localization.awayMap (algebraMap A (integralClosure A (FractionRing A))) a) := by
  set f := algebraMap A (integralClosure A (FractionRing A)) with hfdef
  have hf : Function.Injective f := fun x y h =>
    IsFractionRing.injective A (FractionRing A) (congrArg Subtype.val h)
  have key : ∀ z : integralClosure A (FractionRing A), ∃ m b, f (a ^ m) * z = f b := by
    intro z
    have hle : J0 ≤ (cond (z : FractionRing A)).radical := fun a0 h0 => by
      have := hJ0 a0 h0
      exact pow_mem_cond a0 (z : FractionRing A) z.2
    have h2 := Ideal.radical_mono hle ha
    rw [Ideal.radical_idem] at h2
    obtain ⟨m, b, hb⟩ := h2
    exact ⟨m, b, Subtype.ext hb⟩
  by_cases h0 : a = 0
  · subst h0
    have : Subsingleton (Localization.Away (0 : A)) :=
      IsLocalization.subsingleton (M := Submonoid.powers (0 : A)) ⟨1, pow_one 0⟩
    have : Subsingleton (Localization.Away (f 0)) :=
      IsLocalization.subsingleton (M := Submonoid.powers (f 0)) ⟨1, by simp⟩
    exact ⟨fun x y _ => Subsingleton.elim x y, fun y => ⟨0, Subsingleton.elim _ _⟩⟩
  refine ⟨?_, ?_⟩
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨⟨b, _, k, rfl⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers a) x
    simp only [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_mk'] at hx
    rw [IsLocalization.mk'_eq_zero_iff] at hx
    obtain ⟨⟨t, ⟨j, rfl⟩⟩, ht⟩ := hx
    rw [IsLocalization.mk'_eq_zero_iff]
    refine ⟨⟨a ^ j, j, rfl⟩, hf ?_⟩
    simpa [map_mul, map_pow] using ht
  · intro w
    obtain ⟨⟨z, _, n, rfl⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (f a)) w
    obtain ⟨m, b, hb⟩ := key z
    refine ⟨IsLocalization.mk' (Localization.Away a) b (⟨a ^ (m + n), m + n, rfl⟩ : Submonoid.powers a), ?_⟩
    simp only [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_mk']
    rw [IsLocalization.mk'_eq_iff_eq]
    congr 1
    simp only [map_pow, pow_add] at hb ⊢
    rw [← hb, map_mul, map_pow, map_pow]; ring

theorem le_radical {A : Type} [CommRing A] (P : ∀ (L : Type) [Field L], (A →+* L) → Prop) (J J0 : Ideal A)
    (hJ : ∀ (L : Type) [Field L] (y : A →+* L), P L y ↔ ∃ a ∈ J, y a ≠ 0)
    (hJ0 : ∀ (L : Type) [Field L] (y : A →+* L), P L y ↔ ∃ a ∈ J0, y a ≠ 0) : J ≤ J0.radical := by
  intro a ha
  rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
  rintro Q ⟨hQ, hQp⟩
  by_contra hn
  have := hQp
  let y : A →+* FractionRing (A ⧸ Q) := (algebraMap (A ⧸ Q) _).comp (Ideal.Quotient.mk Q)
  have hy : ∀ t, y t = 0 ↔ t ∈ Q := fun t => by
    simp only [y, RingHom.comp_apply]
    rw [IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨a0, h0, h0'⟩ := (hJ0 _ y).1 ((hJ _ y).2 ⟨a, ha, fun h => hn ((hy a).1 h)⟩)
  exact h0' ((hy a0).2 (hQ h0))

theorem residue_lift {O T : Type} [CommRing O] [IsLocalRing O] [Finite (IsLocalRing.ResidueField O)]
    [CommRing T] [IsLocalRing T] (Y : T →+* O) (ι : O →+* T) (a : T) :
    ∃ o : O, a - ι o ∈ IsLocalRing.maximalIdeal T := by
  let ψ : O →+* IsLocalRing.ResidueField O := (IsLocalRing.residue O).comp (Y.comp ι)
  have hk : RingHom.ker ψ = IsLocalRing.maximalIdeal O := by
    have : (RingHom.ker ψ).IsMaximal := by
      have e := RingHom.quotientKerEquivRange ψ
      have : Finite ψ.range := Subtype.finite
      have : Finite (O ⧸ RingHom.ker ψ) := Finite.of_equiv _ e.symm.toEquiv
      have : IsDomain (O ⧸ RingHom.ker ψ) := (Ideal.Quotient.isDomain_iff_prime _).2 (RingHom.ker_isPrime ψ)
      exact Ideal.Quotient.maximal_of_isField _ (Finite.isDomain_to_isField _)
    exact IsLocalRing.eq_maximalIdeal this
  let ψb : IsLocalRing.ResidueField O →+* IsLocalRing.ResidueField O :=
    Ideal.Quotient.lift _ ψ (fun x hx => by rwa [← RingHom.mem_ker, hk])
  have hsurj : Function.Surjective ψb := Finite.surjective_of_injective ψb.injective
  obtain ⟨r, hr⟩ := hsurj (IsLocalRing.residue O (Y a))
  obtain ⟨o, rfl⟩ := IsLocalRing.residue_surjective r
  refine ⟨o, ?_⟩
  by_contra hn
  have hu : IsUnit (a - ι o) := by
    by_contra hu
    exact hn ((IsLocalRing.mem_maximalIdeal _).2 hu)
  have hu' := hu.map Y
  have hψ : ψb (IsLocalRing.residue O o) = IsLocalRing.residue O (Y (ι o)) := rfl
  have : Y (a - ι o) ∈ IsLocalRing.maximalIdeal O := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, map_sub, ← hr, hψ, sub_self]
  exact (IsLocalRing.mem_maximalIdeal _).1 this hu'

end ArtinGaloisProofs.f2_21k
