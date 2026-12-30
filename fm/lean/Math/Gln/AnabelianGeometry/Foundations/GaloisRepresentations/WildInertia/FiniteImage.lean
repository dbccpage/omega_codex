import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.WildInertia.Statement
import Gln.AnabelianGeometry.Foundations.Parts.Part01
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.WildInertia.Subgroup
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.WildInertia.Pigeonhole
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.WildInertia.Neighbourhood
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.WildInertia.Binomial

noncomputable section

namespace PadicSections
namespace G

attribute [local instance] PadicIntAlgebra

open scoped Topology

theorem wildInertia_finite_image : WildInertiaFiniteImage := by
  classical
  intro l p _ hp hlp F _ _ _ E _ _ _ _ _ V hcont hint w hw
  have := IsModuleTopology.topologicalAddGroup ℚ_[l] E
  by_contra hinf
  set W := {g | IsWildInertia g w} with hWdef
  set S : Set (Matrix (Fin 2) (Fin 2) E) := (fun g => (V g : Matrix (Fin 2) (Fin 2) E)) '' W
  have hSinf : S.Infinite := by
    intro hfin
    apply hinf
    refine Set.Finite.of_finite_image ?_ (Units.val_injective.injOn)
    rw [Set.image_image]
    exact hfin
  obtain ⟨A, ⟨g, hg, rfl⟩, B, ⟨g', hg', rfl⟩, hne, hAB⟩ :=
    exists_ne_congr_mod_of_infinite l E S (by rintro _ ⟨g, -, rfl⟩ i j; exact hint g i j) hSinf
  have hl : (l : E) ≠ 0 := by
    have : (l : E) = algebraMap ℚ_[l] E (l : ℚ_[l]) := (map_natCast _ _).symm
    rw [this]
    exact (map_ne_zero _).2 (by exact_mod_cast (Fact.out : l.Prime).ne_zero)
  set g0 := g⁻¹ * g'
  have hg0 : IsWildInertia g0 w := wildInertia_inv_mul w g g' hg hg'
  set H : Matrix (Fin 2) (Fin 2) E := (V g0 : Matrix (Fin 2) (Fin 2) E) with hHdef
  have hH : H = (V g⁻¹ : Matrix (Fin 2) (Fin 2) E) * (V g' : Matrix (Fin 2) (Fin 2) E) := by
    rw [hHdef, map_mul, Units.val_mul]
  have hinv : (V g⁻¹ : Matrix (Fin 2) (Fin 2) E) * (V g : Matrix (Fin 2) (Fin 2) E) = 1 := by
    rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
  have hH1 : H - 1 = (V g⁻¹ : Matrix (Fin 2) (Fin 2) E) *
      ((V g' : Matrix (Fin 2) (Fin 2) E) - (V g : Matrix (Fin 2) (Fin 2) E)) := by
    rw [Matrix.mul_sub, ← hinv, ← hH]
  have hHne : H ≠ 1 := by
    intro h1
    apply hne
    have : (V g : Matrix (Fin 2) (Fin 2) E) = V g' := by
      have := congrArg (fun M => (V g : Matrix (Fin 2) (Fin 2) E) * M) hH1
      rw [h1, sub_self, Matrix.mul_zero, ← Matrix.mul_assoc, ← Units.val_mul, ← map_mul,
        mul_inv_cancel, map_one, Units.val_one, Matrix.one_mul] at this
      exact (sub_eq_zero.1 this.symm).symm
    exact this
  let D : ℕ → Prop := fun k => ∀ a b, IsPadicIntIntegral l ((H - 1) a b / (l : E) ^ k)
  have hD1 : D 1 := by
    intro a b
    rw [hH1, pow_one, Matrix.mul_apply, Finset.sum_div, isPadicIntIntegral_iff_isIntegral]
    refine IsIntegral.sum _ fun k _ => ?_
    rw [mul_div_assoc]
    refine ((isPadicIntIntegral_iff_isIntegral l _).1 (hint g⁻¹ a k)).mul ?_
    have := (isPadicIntIntegral_iff_isIntegral l _).1 (hAB k b)
    have e : ((V g' : Matrix (Fin 2) (Fin 2) E) - (V g : Matrix (Fin 2) (Fin 2) E)) k b / l =
        -(((V g : Matrix (Fin 2) (Fin 2) E) k b - (V g' : Matrix (Fin 2) (Fin 2) E) k b) / l) := by
      rw [Matrix.sub_apply]; ring
    rw [e]
    exact this.neg
  have hD0 : D 0 := by
    intro a b
    rw [pow_zero, div_one, Matrix.sub_apply, isPadicIntIntegral_iff_isIntegral]
    refine ((isPadicIntIntegral_iff_isIntegral l _).1 (hint g0 a b)).sub ?_
    rw [Matrix.one_apply]
    split_ifs
    · exact isIntegral_one
    · exact isIntegral_zero
  have hex : ∃ k, ¬ D k := by
    obtain ⟨a, b, hab⟩ : ∃ a b, (H - 1) a b ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hHne (sub_eq_zero.1 (Matrix.ext hc))
    obtain ⟨k, hk⟩ := exists_not_isPadicIntIntegral_div_pow l _ hab
    exact ⟨k, fun hD => hk (hD a b)⟩
  set m := Nat.find hex with hm
  have hmD : ¬ D m := Nat.find_spec hex
  have hm2 : 2 ≤ m := by
    by_contra hlt
    interval_cases h : m
    · exact hmD hD0
    · exact hmD hD1
  set j := m - 1 with hj
  have hjD : D j := not_not.1 (Nat.find_min hex (show j < m by omega))
  have hj1 : j + 1 = m := by omega
  set X : Matrix (Fin 2) (Fin 2) E := (((l : E) ^ j)⁻¹) • (H - 1) with hX
  have hXi : ∀ a b, IsPadicIntIntegral l (X a b) := by
    intro a b
    have := hjD a b
    rwa [hX, Matrix.smul_apply, smul_eq_mul, ← div_eq_inv_mul]
  have hHX : H = 1 + (l : E) ^ j • X := by
    rw [hX, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hl), one_smul, add_sub_cancel]
  set U : Set (HE.GK (RatFunc F)) := {σ | ∀ a b,
    IsPadicIntIntegral l (((V σ : Matrix (Fin 2) (Fin 2) E) a b - (1 : Matrix (Fin 2) (Fin 2) E) a b) /
      (l : E) ^ (j + 1))} with hU
  have hUn : U ∈ 𝓝 (1 : HE.GK (RatFunc F)) := by
    rw [hU]
    refine Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b => ?_
    have hf : Continuous fun σ : HE.GK (RatFunc F) =>
        (V σ : Matrix (Fin 2) (Fin 2) E) a b - (1 : Matrix (Fin 2) (Fin 2) E) a b :=
      (hcont a b).sub continuous_const
    have hf1 : (V 1 : Matrix (Fin 2) (Fin 2) E) a b - (1 : Matrix (Fin 2) (Fin 2) E) a b = 0 := by
      rw [map_one, Units.val_one, sub_self]
    have hN : {x : E | IsPadicIntIntegral l (x / (l : E) ^ (j + 1))} ∈
        𝓝 ((V 1 : Matrix (Fin 2) (Fin 2) E) a b - (1 : Matrix (Fin 2) (Fin 2) E) a b) := by
      rw [hf1]; exact divisible_by_pow_mem_nhds_zero l E (j + 1)
    exact hf.continuousAt.preimage_mem_nhds hN
  obtain ⟨n, hn⟩ := wildInertia_pow_prime_pow_mem_nhds p hp F w hw g0 hg0 U hUn
  have hcop : Nat.Coprime (p ^ n) l :=
    Nat.Coprime.pow_left n ((Nat.coprime_primes hp (Fact.out : l.Prime)).2 (Ne.symm hlp))
  have hpow : (V (g0 ^ (p ^ n)) : Matrix (Fin 2) (Fin 2) E) = (1 + (l : E) ^ j • X) ^ (p ^ n) := by
    rw [map_pow, Units.val_pow_eq_pow_val, ← hHdef, hHX]
  have hB := congr_zero_of_one_add_pow_congr_one l E X hXi j (by omega) (p ^ n) hcop (by
    intro a b
    have := hn a b
    rwa [hpow, ← Matrix.sub_apply] at this)
  apply hmD
  intro a b
  rw [← hj1]
  have e : (H - 1) a b / (l : E) ^ (j + 1) = X a b / l := by
    rw [hX, Matrix.smul_apply, smul_eq_mul, pow_succ]
    field_simp
  rw [e]
  exact hB a b

end G
end PadicSections
