import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.NormReciprocity.PrincipalDivisors
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.NormReciprocity.UnipotentPower

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

theorem isUnit_NG_of_span_pow_eq_bot {ka K k : Type} [Field ka] [Field K] [Algebra ka K] [Field k] [Algebra ka k]
    (T : UnitRootTestData ka K k) {R : Type} [CommRing R] [Algebra k R] (γ : Fin T.m → R) (d : ℕ)
    (hd : Ideal.span (Set.range γ) ^ (d + 1) = ⊥) (x : B.HPlace ka K) : IsUnit (T.NormOnePlusAtPlace γ x) := by
  have h := NG_sub_one_mem_span T γ x
  have hn : IsNilpotent (T.NormOnePlusAtPlace γ x - 1) := ⟨d + 1, by
    have := Ideal.pow_mem_pow h (d + 1)
    rwa [hd, Ideal.mem_bot] at this⟩
  have := hn.isUnit_one_add
  rwa [add_sub_cancel] at this

def placeNormUnit {ka K k : Type} [Field ka] [Field K] [Algebra ka K] [Field k] [Algebra ka k]
    (T : UnitRootTestData ka K k) {R : Type} [CommRing R] [Algebra k R] (γ : Fin T.m → R) (d : ℕ)
    (hd : Ideal.span (Set.range γ) ^ (d + 1) = ⊥) (x : B.HPlace ka K) : Rˣ :=
  (isUnit_NG_of_span_pow_eq_bot T γ d hd x).unit

theorem charP_of_card_eq_prime_pow₂ {ka k : Type} [Field ka] [Finite ka] [Field k] [Algebra ka k] (p f : ℕ) (hp : p.Prime)
    (hc : Nat.card ka = p ^ f) : CharP k p := by
  have : Fintype ka := Fintype.ofFinite ka
  obtain ⟨n, hq, hn⟩ := FiniteField.card ka (ringChar ka)
  have hf : f ≠ 0 := by
    rintro rfl
    rw [pow_zero, Nat.card_eq_fintype_card] at hc
    exact absurd hc (Fintype.one_lt_card (α := ka)).ne'
  rw [Nat.card_eq_fintype_card, hn] at hc
  obtain ⟨f', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hf
  obtain ⟨n', hn'⟩ := Nat.exists_eq_succ_of_ne_zero (PNat.ne_zero n)
  rw [hn'] at hc
  have hpq := (Nat.Prime.pow_inj hq hp hc).1
  have : CharP ka p := hpq ▸ ringChar.charP ka
  exact charP_of_injective_algebraMap (algebraMap ka k).injective p

def WRp : Prop := ∀ p b : ℕ, p.Prime → ForAllFiniteConstantFields p fun ka K k _ _ _ _ _ _ => ∀ (T : UnitRootTestData ka K k) (R : Type) [CommRing R]
  [Algebra k R] (γ : Fin T.m → R) (d μ : ℕ) (hd : Ideal.span (Set.range γ) ^ (d + 1) = ⊥), T.IsBoundedTestData p b → T.s * d < μ →
  ∀ (a : K) (D : B.HDiv ka K), a ≠ 0 → B.IsDivOf ka K a D → Og T.a₀ (a - 1) μ →
    D.prod (fun x n => placeNormUnit T γ d hd x ^ n) = 1

theorem weilReciprocity_of_principal (H : WRp) : ReciprocityOnePlus := by
  intro p b hp ka K k _ _ _ _ _ _ _ _ f hf T R _ _ γ d μ hT hd hμ
  have hF := hT.1
  have hpi := hT.2.2.1
  have hk := charP_of_card_eq_prime_pow₂ (ka := ka) (k := k) p f hp hf
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨Y, hY1, hY2⟩ := exists_ideleCharacter_of_principal_reciprocity hF T.pi hpi T.a₀ μ (by omega) (placeNormUnit T γ d hd) (p ^ (d + 1))
    (fun x => by
      ext
      rw [Units.val_pow_eq_pow_val, Units.val_one]
      exact pow_char_pow_eq_one_of_sub_one_mem (k := k) p (Ideal.span (Set.range γ)) d (d + 1) hd (Nat.lt_pow_self hp.one_lt).le _
        (NG_sub_one_mem_span T γ x))
    (fun a D ha hD hog => H p b hp ka K k f hf T R γ d μ hd hT hμ a D ha hD hog)
  exact ⟨Y, hY1, fun x hx => by rw [hY2 x hx]; rfl⟩

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
