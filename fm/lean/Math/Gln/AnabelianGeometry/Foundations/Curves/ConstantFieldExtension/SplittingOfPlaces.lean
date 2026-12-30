import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.UnitRootCharacters.Part06
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.Degree
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.Galois
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.RestrictionOfConstants
import Gln.AnabelianGeometry.Foundations.Curves.FunctionSubfields.GaloisFundamentalIdentity
import Gln.AnabelianGeometry.Foundations.Curves.DivisorOfNorm.ResidueFieldsAbove
import Gln.AnabelianGeometry.Foundations.Curves.DivisorOfNorm.ResidueFieldCard
import Gln.AnabelianGeometry.Foundations.FunctionFields.DivisorNorm.DiscreteValuationRing
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.DecompositionBound
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedExtensions.RamificationIndexOne

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open PadicSections.B PadicSections.H IsDedekindDomain

theorem eq_one_and_eq_gcd_of_mul_gcd_le (m d n e f : ℕ) (hm : 1 ≤ m) (he : 1 ≤ e) (hc : n * (e * f) = m)
    (hdv : m ∣ d * f) (hb : e * f * Nat.gcd m d ≤ m) :
    e = 1 ∧ n = Nat.gcd m d ∧ f * Nat.gcd m d = m := by
  set g := Nat.gcd m d
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hf : 0 < f := by
    rcases Nat.eq_zero_or_pos f with h | h
    · subst h; simp at hc; omega
    · exact h
  have hcop : Nat.Coprime (m / g) (d / g) := Nat.coprime_div_gcd_div_gcd hgpos
  have hdv' : m / g ∣ d / g * f := by
    obtain ⟨c, hc'⟩ := hdv
    refine ⟨c, ?_⟩
    have h1 : m = m / g * g := (Nat.div_mul_cancel (Nat.gcd_dvd_left m d)).symm
    have h2 : d = d / g * g := (Nat.div_mul_cancel (Nat.gcd_dvd_right m d)).symm
    have : d / g * f * g = m / g * c * g := by
      calc d / g * f * g = d / g * g * f := by ring
        _ = d * f := by rw [← h2]
        _ = m * c := hc'
        _ = m / g * g * c := by rw [← h1]
        _ = m / g * c * g := by ring
    exact Nat.eq_of_mul_eq_mul_right hgpos this
  have hmf : m / g ∣ f := hcop.dvd_of_dvd_mul_left hdv'
  have hle : m / g ≤ f := Nat.le_of_dvd hf hmf
  have hmg : m / g * g = m := Nat.div_mul_cancel (Nat.gcd_dvd_left m d)
  have hef : e * f ≤ m / g := by
    by_contra hcon
    push Not at hcon
    have : (m / g + 1) * g ≤ e * f * g := Nat.mul_le_mul_right _ hcon
    nlinarith
  have he1 : e = 1 := by
    by_contra hne
    have : 2 * f ≤ e * f := Nat.mul_le_mul_right _ (by omega)
    omega
  subst he1
  have hfe : f = m / g := by omega
  refine ⟨rfl, ?_, by rw [hfe, hmg]⟩
  rw [one_mul, hfe] at hc
  have hpos : 0 < m / g := by omega
  apply Nat.eq_of_mul_eq_mul_right hpos
  rw [hc, mul_comm, hmg]

theorem constantExtension_card_places_above_eq_gcd (ka K ka' K' : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K]
    [Field ka'] [Field K'] [Algebra ka' K'] [Algebra ka ka'] [Algebra K K'] (m : ℕ) bl
    (hK : B.IsFunField ka K) (hC : Cx1 ka K ka' K' m bl) (hm : 1 ≤ m) (x : B.HPlace ka K) :
    {y | bl y = x}.ncard = Nat.gcd m x.deg ∧ ∀ y, bl y = x →
      y.deg * Nat.gcd m x.deg = x.deg ∧ ∀ t, B.IsUnif x t → B.IsUnif y (algebraMap K K' t) := by
  obtain ⟨hfr, hfd, hdeg⟩ := constantExtension_finrank_eq ka K ka' K' m bl hK hC hm
  haveI := hfd
  haveI := constantExtension_isGalois ka K ka' K' m bl hK hC hm
  obtain ⟨hcard, -, hc, hcl, hbl⟩ := hC
  have hq : 2 ≤ Nat.card ka := Finite.one_lt_card
  haveI : Finite ka' := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ (by omega))
  haveI : FiniteDimensional ka ka' := Module.Finite.of_finite
  letI : Algebra ka K' := ((algebraMap K K').comp (algebraMap ka K)).toAlgebra
  haveI : IsScalarTower ka K K' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsScalarTower ka ka' K' := IsScalarTower.of_algebraMap_eq (fun a => hc a)
  letI : Algebra x.1 K' := ((algebraMap K K').comp (algebraMap x.1 K)).toAlgebra
  haveI : IsScalarTower x.1 K K' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsDiscreteValuationRing x.1 := place_isDiscreteValuationRing₂ hK x
  obtain ⟨⟨Q0, hQ0⟩, -, e, f, he, hE, hF, hcount⟩ := places_above_galois_exists_finite_ramification (K := ka) (F' := K) (F := K') x
  have hbd := constantExtension_decomposition_bound x hK m hm hcard hcl Q0 hQ0
  rw [hE Q0 hQ0, hF Q0 hQ0] at hbd
  have hres : ∀ y, LNormA_res (F' := K) (placeRestrictConstants (ka := ka) y) = bl y := fun y =>
    Subtype.ext (hbl y).symm
  have himg : placeRestrictConstants (ka := ka) '' {y | bl y = x} =
      {Q : B.HPlace ka K' | LNormA_res (F' := K) Q = x} := by
    ext Q
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (hres y).trans hy
    · intro hQ
      obtain ⟨y, rfl⟩ := placeRestrictConstants_surj (ka := ka) (ka' := ka') (K' := K') Q
      exact ⟨y, (hres y).symm.trans hQ, rfl⟩
  have hS : {y | bl y = x}.ncard = {Q : B.HPlace ka K' | LNormA_res (F' := K) Q = x}.ncard := by
    rw [← himg, Set.ncard_image_of_injective _ placeRestrictConstants_inj]
  have hn : {y | bl y = x}.ncard * (e * f) = m := by rw [hS, hcount, hfr]
  suffices hdeg : ∀ y, bl y = x → m * y.deg = x.deg * f by
    have hne : {y | bl y = x}.Nonempty := by
      apply Set.nonempty_of_ncard_ne_zero
      intro h0; rw [h0, zero_mul] at hn; omega
    obtain ⟨y0, hy0⟩ := hne
    have hdv : m ∣ x.deg * f := ⟨y0.deg, (hdeg y0 hy0).symm⟩
    obtain ⟨he1, hng, hfg⟩ := eq_one_and_eq_gcd_of_mul_gcd_le m x.deg _ e f hm he hn hdv hbd
    refine ⟨hng, fun y hy => ⟨?_, fun t ht => ?_⟩⟩
    · have h1 := hdeg y hy
      have hpos : 0 < f := by
        rcases Nat.eq_zero_or_pos f with h | h
        · rw [h, zero_mul] at hfg; omega
        · exact h
      apply Nat.eq_of_mul_eq_mul_right hpos
      calc y.deg * Nat.gcd m x.deg * f = (f * Nat.gcd m x.deg) * y.deg := by ring
        _ = m * y.deg := by rw [hfg]
        _ = x.deg * f := h1
    · have hQ : LNormA_res (F' := K) (placeRestrictConstants (ka := ka) y) = x := (hres y).trans hy
      have hr1 : (HeightOnePrimeOfPlaceAbove₂ x (placeRestrictConstants (ka := ka) y) hQ).asIdeal.ramificationIdx x.1 = 1 := by
        rw [← he1]; exact hE _ hQ
      exact (isUnif_iff_ramificationIdx_eq_one x (placeRestrictConstants (ka := ka) y) hQ ht).2 hr1
  intro y hy
  have hQ : LNormA_res (F' := K) (placeRestrictConstants (ka := ka) y) = x := (hres y).trans hy
  have hfQ := hF (placeRestrictConstants (ka := ka) y) hQ
  have hp := card_quotient_eq_card_pow_inertiaDeg x (HeightOnePrimeOfPlaceAbove₂ x (placeRestrictConstants (ka := ka) y) hQ)
  have hcq := card_residueField_place_above x (placeRestrictConstants (ka := ka) y) hQ
  have hfe : (HeightOnePrimeOfPlaceAbove₂ x (placeRestrictConstants (ka := ka) y) hQ).asIdeal.inertiaDeg x.1 = f := hfQ
  rw [hfe, hcq] at hp
  have hup := placeRestrictConstants_deg (ka := ka) hcard y
  by_cases hfin : Finite (IsLocalRing.ResidueField y.1)
  · have h1 := card_pow_deg_eq_card_residueField (k := ka) (placeRestrictConstants (ka := ka) y) hfin
    have hfx : Finite (IsLocalRing.ResidueField x.1) := by
      apply Nat.finite_of_card_ne_zero
      intro h0
      have : Nat.card (IsLocalRing.ResidueField y.1) = 0 := by
        change Nat.card (IsLocalRing.ResidueField (placeRestrictConstants (ka := ka) y).1) = 0
        rw [hp]; change Nat.card (IsLocalRing.ResidueField x.1) ^ f = 0; rw [h0]
        rcases Nat.eq_zero_or_pos f with hf0 | hf0
        · exfalso
          subst hf0
          simp only [mul_zero] at hcount
          omega
        · exact zero_pow (by omega)
      exact (Nat.card_pos (α := IsLocalRing.ResidueField y.1)).ne' this
    have h2 := card_pow_deg_eq_card_residueField (k := ka) x hfx
    apply Nat.pow_right_injective hq
    show Nat.card ka ^ (m * y.deg) = Nat.card ka ^ (x.deg * f)
    rw [← hup, h1, pow_mul, h2]
    exact hp
  · have h2 := place_deg_eq_zero_of_infinite_residueField (k := ka') y hfin
    rw [h2, mul_zero]
    have hinf : Nat.card (IsLocalRing.ResidueField y.1) = 0 := by
      haveI : Infinite (IsLocalRing.ResidueField y.1) := not_finite_iff_infinite.1 hfin
      exact Nat.card_eq_zero_of_infinite
    rcases Nat.eq_zero_or_pos f with hf0 | hf0
    · rw [hf0, mul_zero]
    · have : Nat.card (IsLocalRing.ResidueField x.1) = 0 := by
        have h3 : Nat.card (IsLocalRing.ResidueField x.1) ^ f = 0 := by
          have := hp.symm.trans (show _ = Nat.card (IsLocalRing.ResidueField y.1) from rfl)
          rw [hinf] at this; exact this
        exact (pow_eq_zero_iff (by omega)).1 h3
      have hxi : ¬ Finite (IsLocalRing.ResidueField x.1) := by
        intro hfx
        exact (Nat.card_pos (α := IsLocalRing.ResidueField x.1)).ne' this
      rw [place_deg_eq_zero_of_infinite_residueField (k := ka) x hxi, zero_mul]

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
