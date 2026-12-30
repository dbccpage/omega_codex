import Mathlib

noncomputable section

open NumberField

namespace PadicSections
namespace G
namespace Nf0Res

variable {F : Type} [Field F] [NumberField F]

def rmap (V : ValuationSubring F) (hV : ∀ x : 𝓞 F, (x : F) ∈ V) : 𝓞 F →+* IsLocalRing.ResidueField V :=
  (IsLocalRing.residue V).comp
    { toFun := fun x => ⟨x, hV x⟩
      map_one' := by ext; simp
      map_mul' := fun x y => by ext; simp
      map_zero' := by ext; simp
      map_add' := fun x y => by ext; simp }

omit [NumberField F] in
theorem rmap_apply (V : ValuationSubring F) (hV : ∀ x : 𝓞 F, (x : F) ∈ V) (x : 𝓞 F) :
    rmap V hV x = IsLocalRing.residue V ⟨x, hV x⟩ := rfl

omit [NumberField F] in
theorem rmap_eq_zero (V : ValuationSubring F) (hV : ∀ x : 𝓞 F, (x : F) ∈ V) (x : 𝓞 F) :
    rmap V hV x = 0 ↔ V.valuation (x : F) < 1 := by
  rw [rmap_apply, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]

theorem ker_rmap (V : ValuationSubring F) (hV : ∀ x : 𝓞 F, (x : F) ∈ V) (p : Ideal (𝓞 F))
    [hp : p.IsMaximal] (hpV : ∀ x ∈ p, V.valuation (x : F) < 1) : RingHom.ker (rmap V hV) = p := by
  symm
  apply hp.eq_of_le (RingHom.ker_ne_top _)
  intro x hx
  rw [RingHom.mem_ker, rmap_eq_zero]
  exact hpV x hx

end Nf0Res
end G
end PadicSections

namespace PadicSections
namespace G
namespace Nf0Res

variable {F : Type} [Field F] [NumberField F]

theorem rmap_ne_zero (V : ValuationSubring F) (hV : ∀ x : 𝓞 F, (x : F) ∈ V) (p : Ideal (𝓞 F))
    [p.IsMaximal] (hpV : ∀ x ∈ p, V.valuation (x : F) < 1) (x : 𝓞 F) (hx : x ∉ p) :
    rmap V hV x ≠ 0 := by
  intro h
  apply hx
  rw [← ker_rmap V hV p hpV, RingHom.mem_ker]
  exact h

theorem rmap_inv (V : ValuationSubring F) (hV : ∀ x : 𝓞 F, (x : F) ∈ V) (p : Ideal (𝓞 F))
    [hp : p.IsMaximal] (hpV : ∀ x ∈ p, V.valuation (x : F) < 1) (x : 𝓞 F) (hx : x ∉ p) :
    ∃ y : 𝓞 F, rmap V hV x * rmap V hV y = 1 := by
  obtain ⟨y, i, hi, hxy⟩ := hp.exists_inv hx
  refine ⟨y, ?_⟩
  have h0 : rmap V hV i = 0 := by
    rw [← RingHom.mem_ker, ker_rmap V hV p hpV]; exact hi
  rw [← map_mul, show x * y = y * x from mul_comm _ _, ← add_zero (rmap V hV (y * x)), ← h0,
    ← map_add, hxy, map_one]

theorem rmap_surj (V : ValuationSubring F) (hV : ∀ x : 𝓞 F, (x : F) ∈ V) (p : Ideal (𝓞 F))
    [hp : p.IsMaximal] (hpV : ∀ x ∈ p, V.valuation (x : F) < 1) :
    Function.Surjective (rmap V hV) := by
  intro z
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective z
  have hp0 : p ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hp (RingOfIntegers.not_isField F)
  let v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) := ⟨p, hp.isPrime, hp0⟩
  obtain ⟨n, d, h⟩ := v.exists_primeCompl_mul_eq_or_mul_eq (K := F) (a : F)
  have key : ∀ n d : 𝓞 F, d ∉ p → (a : F) * (d : F) = (n : F) →
      ∃ y, rmap V hV y = IsLocalRing.residue V a := by
    intro n d hd e
    obtain ⟨d', hd'⟩ := rmap_inv V hV p hpV d hd
    refine ⟨n * d', ?_⟩
    have e2 : IsLocalRing.residue V a * rmap V hV d = rmap V hV n := by
      rw [rmap_apply, rmap_apply, ← map_mul]
      congr 1
      exact Subtype.ext e
    rw [map_mul, ← e2, mul_assoc, hd', mul_one]
  rcases h with h | h
  · exact key n d d.2 h
  · have hn : n ∉ p := by
      intro hn
      have h1 : V.valuation ((a : F) * (n : F)) < 1 := by
        rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 a.2)) (hpV n hn)
      rw [h] at h1
      apply d.2
      show (d : 𝓞 F) ∈ p
      rw [← ker_rmap V hV p hpV, RingHom.mem_ker, rmap_eq_zero]
      exact h1
    exact key d n hn h

theorem card_res (V : ValuationSubring F) (hV : ∀ x : 𝓞 F, (x : F) ∈ V) (p : Ideal (𝓞 F))
    [p.IsMaximal] (hpV : ∀ x ∈ p, V.valuation (x : F) < 1) :
    Nat.card (IsLocalRing.ResidueField V) = Ideal.absNorm p := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have e := (Ideal.quotEquivOfEq (ker_rmap V hV p hpV).symm).trans
    (RingHom.quotientKerEquivOfSurjective (rmap_surj V hV p hpV))
  exact (Nat.card_congr e.toEquiv).symm

end Nf0Res
end G
end PadicSections
