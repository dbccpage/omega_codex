import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.KummerChebotarev.SubfieldCount
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceLevels.FrobeniusConjugation

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusPlaceResidue

open HE

section Res

variable {A : Type} [Field A] (W : ValuationSubring A)

theorem res_eq {a b : A} (ha : a ∈ W) (hb : b ∈ W) :
    IsLocalRing.residue W ⟨a, ha⟩ = IsLocalRing.residue W ⟨b, hb⟩ ↔ W.valuation (a - b) < 1 := by
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, W.valuation_lt_one_iff]
  rfl

theorem res_mul {a b : A} (ha : a ∈ W) (hb : b ∈ W) :
    IsLocalRing.residue W ⟨a * b, W.mul_mem _ _ ha hb⟩ =
      IsLocalRing.residue W ⟨a, ha⟩ * IsLocalRing.residue W ⟨b, hb⟩ := by
  rw [← map_mul]; rfl

theorem res_pow {a : A} (ha : a ∈ W) (n : ℕ) :
    IsLocalRing.residue W ⟨a ^ n, W.pow_mem ha n⟩ = IsLocalRing.residue W ⟨a, ha⟩ ^ n := by
  rw [← map_pow]; rfl

theorem res_one : IsLocalRing.residue W ⟨1, W.one_mem⟩ = 1 := map_one _

theorem res_ne_zero {a : A} (ha : a ∈ W) (h : W.valuation a = 1) :
    IsLocalRing.residue W ⟨a, ha⟩ ≠ 0 := by
  rw [Ne, IsLocalRing.residue_eq_zero_iff, W.valuation_lt_one_iff]
  show ¬ W.valuation a < 1
  rw [h]; exact lt_irrefl _

theorem mem_of_val {a : A} (h : W.valuation a = 1) : a ∈ W :=
  (W.valuation_le_one_iff a).mp h.le

theorem val_one_of_pow {x : W.ValueGroup} {n : ℕ} (hn : n ≠ 0) (h : x ^ n = 1) : x = 1 := by
  rcases lt_trichotomy x 1 with hx | hx | hx
  · exact absurd h (ne_of_lt (pow_lt_one₀ zero_le hx hn))
  · exact hx
  · exact absurd h (ne_of_gt (one_lt_pow₀ hx hn))

end Res

variable {p : ℕ} [Fact p.Prime]

theorem root_kSet {l b : ℕ} (hl : l.Prime) (hpl : p ≠ l) {z : HE.Cl (RatFunc (ZMod p))}
    (hz : z ^ (l ^ b) = 1) : z ∈ HE.kSet (K := RatFunc (ZMod p)) p := by
  have hN : 0 < l ^ b := pow_pos hl.pos b
  have hcop : Nat.Coprime p (l ^ b) :=
    ((Nat.coprime_primes (Fact.out) hl).mpr hpl).pow_right b
  refine ⟨Nat.totient (l ^ b), Nat.totient_pos.mpr hN, ?_⟩
  have hmod : p ^ Nat.totient (l ^ b) % (l ^ b) = 1 % (l ^ b) := Nat.ModEq.pow_totient hcop
  have key : ∀ n : ℕ, z ^ n = z ^ (n % (l ^ b)) := by
    intro n
    conv_lhs => rw [← Nat.div_add_mod n (l ^ b), pow_add, pow_mul, hz, one_pow, one_mul]
  rw [key, hmod, ← key, pow_one]

theorem valuation_of_mem_constants (W : ValuationSubring (HE.Cl (RatFunc (ZMod p)))) {x : HE.Cl (RatFunc (ZMod p))}
    (hx : x ∈ HE.kSet (K := RatFunc (ZMod p)) p) (h0 : x ≠ 0) : W.valuation x = 1 := by
  have a1 := (W.valuation_le_one_iff x).mpr (FrobeniusOnConstants.mem_valuationSubring_of_mem_kSet p W hx)
  have a2 := (W.valuation_le_one_iff x⁻¹).mpr (FrobeniusOnConstants.mem_valuationSubring_of_mem_kSet p W (FrobeniusOnConstants.inv_mem_kSet p hx))
  rw [map_inv₀] at a2
  have hv0 : W.valuation x ≠ 0 := (Valuation.ne_zero_iff _).mpr h0
  exact le_antisymm a1 ((inv_le_one₀ (zero_lt_iff.mpr hv0)).mp a2)

theorem keq (W : ValuationSubring (HE.Cl (RatFunc (ZMod p)))) {x y : HE.Cl (RatFunc (ZMod p))}
    (hx : x ∈ HE.kSet (K := RatFunc (ZMod p)) p) (hy : y ∈ HE.kSet (K := RatFunc (ZMod p)) p)
    (h : W.valuation (x - y) < 1) : x = y := by
  have hd := FrobeniusOnConstants.sub_mem_kSet₃ p hx hy
  rw [FrobeniusOnConstants.val_lt_one_iff] at h
  rcases h with h | h
  · exact sub_eq_zero.mp h
  · exact absurd (FrobeniusOnConstants.mem_valuationSubring_of_mem_kSet p W (FrobeniusOnConstants.inv_mem_kSet p hd)) h

end FrobeniusPlaceResidue
end G
end PadicSections

namespace PadicSections
namespace G
open HE FrobeniusPlaceResidue

theorem frobenius_place_kummer_residue : FrobeniusPlaceKummerResidue := by
  intro p l _ hl hpl K _ ι W σ q b hF ω hω hσω g y c hσg hσc hyc hσy hck hc0
  rintro ⟨hgu, c', hc'k, hgc', k, hk, hck'⟩
  have hN0 : l ^ b ≠ 0 := pow_ne_zero _ hl.ne_zero
  have vlt : ∀ a : K, (W.comap ι).valuation a < 1 ↔ W.valuation (ι a) < 1 := by
    intro a
    rw [FrobeniusOnConstants.val_lt_one_iff, FrobeniusOnConstants.val_lt_one_iff, ValuationSubring.mem_comap, map_inv₀,
      map_eq_zero_iff ι ι.injective]
  have hF' : ∀ a : K, ι a ∈ W → W.valuation (ι (σ a) - ι a ^ q) < 1 := by
    intro a ha
    have := (vlt _).mp (hF a ha)
    rwa [map_sub, map_pow] at this
  have hq : q ≠ 0 := by
    rintro rfl
    have := hF' 0 (by rw [map_zero]; exact W.zero_mem)
    simp at this
  have hRoot : ∀ z : K, z ^ (l ^ b) = 1 →
      ι z ∈ HE.kSet (K := RatFunc (ZMod p)) p := fun z hz =>
    root_kSet hl hpl (by rw [← map_pow, hz, map_one])
  have hωq : ω ^ q = ω := by
    have h1 := hF' ω (FrobeniusOnConstants.mem_valuationSubring_of_mem_kSet p W (hRoot ω hω.pow_eq_one))
    rw [hσω] at h1
    have h2 : ι ω ^ q ∈ HE.kSet (K := RatFunc (ZMod p)) p := by
      rw [← map_pow]
      exact hRoot _ (by rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow])
    have := keq W (hRoot ω hω.pow_eq_one) h2 h1
    exact ι.injective (by rw [map_pow]; exact this.symm)
  have hω0 : ω ≠ 0 := hω.ne_zero hN0
  have hNq : l ^ b ∣ q - 1 := by
    apply hω.dvd_of_pow_eq_one
    have : ω ^ (q - 1) * ω = 1 * ω := by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hq), hωq, one_mul]
    exact mul_right_cancel₀ hω0 this
  obtain ⟨m, hm⟩ := hNq
  have hιc1 : W.valuation (ι c) = 1 := valuation_of_mem_constants W hck hc0
  have hc0' : c ≠ 0 := fun h => hc0 (by rw [h, map_zero])
  have hg0 : g ≠ 0 := by rintro rfl; simp at hgu
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow hN0, zero_mul] at hyc
    exact hg0 hyc.symm
  have hyu : W.valuation (ι y) = 1 := by
    have h1 : W.valuation (ι y) ^ (l ^ b) = 1 := by
      have := congrArg (fun x => W.valuation (ι x)) hyc
      simp only [map_mul, map_pow, hιc1, mul_one, hgu] at this
      exact this
    exact val_one_of_pow W hN0 h1
  have hyW : ι y ∈ W := mem_of_val W hyu
  have hcW : ι c ∈ W := FrobeniusOnConstants.mem_valuationSubring_of_mem_kSet p W hck
  have hgW : ι g ∈ W := mem_of_val W hgu
  have hc'W : c' ∈ W := FrobeniusOnConstants.mem_valuationSubring_of_mem_kSet p W hc'k
  set ζ : K := σ y / y with hζ
  have hσyζ : σ y = ζ * y := by rw [hζ, div_mul_cancel₀ _ hy0]
  have hζN : ζ ^ (l ^ b) = 1 := by
    have e1 : σ (y ^ (l ^ b)) * c = y ^ (l ^ b) * c := by
      conv_lhs => rw [← hσc]
      rw [← map_mul, hyc, hσg]
    have e2 : σ (y ^ (l ^ b)) = y ^ (l ^ b) := mul_right_cancel₀ hc0' e1
    rw [map_pow, hσyζ, mul_pow] at e2
    have hyN : y ^ (l ^ b) ≠ 0 := pow_ne_zero _ hy0
    calc ζ ^ (l ^ b) = ζ ^ (l ^ b) * y ^ (l ^ b) / y ^ (l ^ b) := by field_simp
      _ = 1 := by rw [e2, div_self hyN]
  have hζk : ι ζ ∈ HE.kSet (K := RatFunc (ZMod p)) p := hRoot ζ hζN
  have hζW : ι ζ ∈ W := FrobeniusOnConstants.mem_valuationSubring_of_mem_kSet p W hζk
  have hζ1 : ζ ≠ 1 := by
    intro h1
    apply hσy
    rw [hσyζ, h1, one_mul]
  have hfy := hF' y hyW
  rw [hσyζ, map_mul] at hfy
  have eZ := (res_eq W (W.mul_mem _ _ hζW hyW) (W.pow_mem hyW q)).mpr hfy
  rw [res_mul W hζW hyW, res_pow W hyW] at eZ
  have hY0 := res_ne_zero W hyW hyu
  set Y := IsLocalRing.residue W ⟨ι y, hyW⟩
  set Z := IsLocalRing.residue W ⟨ι ζ, hζW⟩
  have hZY : Z = Y ^ (l ^ b * m) := by
    rw [← hm]
    have : Z * Y = Y ^ (q - 1) * Y := by
      rw [eZ, ← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hq)]
    exact mul_right_cancel₀ hY0 this
  have hyc' : ι y ^ (l ^ b) * ι c = ι g := by rw [← map_pow, ← map_mul, hyc]
  have eG : Y ^ (l ^ b) * IsLocalRing.residue W ⟨ι c, hcW⟩ = IsLocalRing.residue W ⟨ι g, hgW⟩ := by
    rw [← res_pow, ← res_mul]
    congr 2
  have eG' := (res_eq W hgW hc'W).mpr hgc'
  have hιc0 : ι c ≠ 0 := hc0
  have hkk : c' ^ k = ι c ^ k := by
    rw [div_pow] at hck'
    exact (div_eq_one_iff_eq (pow_ne_zero _ hιc0)).mp hck'
  have eGk : IsLocalRing.residue W ⟨c', hc'W⟩ ^ k = IsLocalRing.residue W ⟨ι c, hcW⟩ ^ k := by
    rw [← res_pow, ← res_pow]
    congr 2
  have hC0 := res_ne_zero W hcW hιc1
  have hYk : (Y ^ (l ^ b)) ^ k = 1 := by
    have : (Y ^ (l ^ b)) ^ k * IsLocalRing.residue W ⟨ι c, hcW⟩ ^ k =
        1 * IsLocalRing.residue W ⟨ι c, hcW⟩ ^ k := by
      rw [← mul_pow, eG, eG', eGk, one_mul]
    exact mul_right_cancel₀ (pow_ne_zero _ hC0) this
  have hZk : Z ^ k = 1 := by
    rw [hZY, pow_mul, ← pow_mul, mul_comm m k, pow_mul, hYk, one_pow]
  have hZN : Z ^ (l ^ b) = 1 := by
    rw [← res_pow]
    have : IsLocalRing.residue W ⟨ι ζ ^ (l ^ b), W.pow_mem hζW _⟩ =
        IsLocalRing.residue W ⟨1, W.one_mem⟩ := by
      congr 2
      rw [← map_pow, hζN, map_one]
    rw [this, res_one]
  have hcop : Nat.Coprime k (l ^ b) := Nat.Coprime.pow_right b hk
  have hZ1 : Z = 1 := by
    have := (pow_gcd_eq_one).mpr ⟨hZk, hZN⟩
    rwa [hcop.gcd_eq_one, pow_one] at this
  have hv : W.valuation (ι ζ - 1) < 1 := by
    rw [← res_eq W hζW W.one_mem, res_one]
    exact hZ1
  have h1k : (1 : HE.Cl (RatFunc (ZMod p))) ∈ HE.kSet (K := RatFunc (ZMod p)) p :=
    ⟨1, le_rfl, one_pow _⟩
  have := keq W hζk h1k hv
  exact hζ1 (ι.injective (by rw [this, map_one]))

end G
end PadicSections
