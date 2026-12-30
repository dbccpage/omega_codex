import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCharacters.OrderDivisibility
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCharacters.InertiaGeneratorValues

noncomputable section

open Classical

namespace PadicSections
namespace G
namespace HR

open B

theorem toZMod_eq_toZModPow_one_val {l : ℕ} [Fact l.Prime] (x : ℤ_[l]) :
    PadicInt.toZMod x = (((PadicInt.toZModPow 1 x).val : ℕ) : ZMod l) := by
  set v := (PadicInt.toZModPow 1 x).val with hv
  have h1 : PadicInt.toZModPow 1 (x - (v : ℤ_[l])) = 0 := by
    rw [map_sub, map_natCast, hv, ZMod.natCast_zmod_val, sub_self]
  have h2 : x - (v : ℤ_[l]) ∈ IsLocalRing.maximalIdeal ℤ_[l] := by
    rw [PadicInt.maximalIdeal_eq_span_p, ← pow_one (l : ℤ_[l]), ← PadicInt.ker_toZModPow]
    exact h1
  rw [← PadicInt.ker_toZMod] at h2
  have h3 := RingHom.mem_ker.1 h2
  rw [map_sub, map_natCast, sub_eq_zero] at h3
  exact h3

theorem zpow_pow_comm_field {T : Type} [Field T] (x : T) (d : ℤ) (l : ℕ) : (x ^ d) ^ l = (x ^ l) ^ d := by
  rw [← zpow_natCast, ← zpow_natCast x l, ← zpow_mul, ← zpow_mul, mul_comm]

theorem prod_zpow_eq_zpow_sum₆ {T ι : Type} [Field T] (ζ : T) (hζ : ζ ≠ 0) (s : Finset ι) (e : ι → ℤ) :
    ∏ i ∈ s, ζ ^ e i = ζ ^ (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih => rw [Finset.prod_insert has, Finset.sum_insert has, zpow_add₀ hζ, ih]

variable {k' : Type} [Field k'] [IsAlgClosed k']

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem exists_eq_combination_kummerCharacter {l n : ℕ} [Fact l.Prime] (hl0 : (l : k') ≠ 0) (a : Fin n → Option k')
    (ha : PtNorm a) (z : ℕ → k') (hz : twRoots k' l z) (c : {i : Fin n // i.1 ≠ 2} → k')
    (hc : ∀ i, a i.1 = some (c i)) (hcinj : Function.Injective c)
    (r : {i : Fin n // i.1 ≠ 2} → ℕ → MarkedLineTower l a) (hr0 : ∀ i m, r i m ≠ 0)
    (hrs : ∀ i m, r i (m + 1) ^ l = r i m) (hr00 : ∀ i, r i 0 = tM l a - cM l a (c i))
    (ch : {i : Fin n // i.1 ≠ 2} → MarkedLineGaloisGroup l a →* Multiplicative ℤ_[l])
    (hrel : ∀ i (σ : MarkedLineGaloisGroup l a) m, σ (r i m) =
      cM l a (z m ^ (PadicInt.toZModPow m (Multiplicative.toAdd (ch i σ))).val) * r i m)
    (χ : MarkedLineGaloisGroup l a →* Multiplicative (ZMod l)) (hχ : IsOpen (χ.ker : Set (MarkedLineGaloisGroup l a))) :
    ∃ v : {i : Fin n // i.1 ≠ 2} → ZMod l, ∀ σ,
      Multiplicative.toAdd (χ σ) = ∑ i, v i * PadicInt.toZMod (Multiplicative.toAdd (ch i σ)) := by
  have hl : l.Prime := Fact.out
  have hb := towerBase_ratFunc (k' := k') l hl hl0
  let _ := layerConstantAlgebra (⊤ : Subgroup (MarkedLineGaloisGroup l a))
  let eqv : Multiplicative (ZMod l) ≃* Multiplicative (ZMod (l ^ 1)) :=
    AddEquiv.toMultiplicative (ZMod.ringEquivCongr (pow_one l).symm).toAddEquiv
  let χ' : (⊤ : Subgroup (MarkedLineGaloisGroup l a)) →* Multiplicative (ZMod (l ^ 1)) :=
    eqv.toMonoidHom.comp (χ.comp (⊤ : Subgroup (MarkedLineGaloisGroup l a)).subtype)
  have hker : (χ'.ker : Set (⊤ : Subgroup (MarkedLineGaloisGroup l a))) =
      Subtype.val ⁻¹' (χ.ker : Set (MarkedLineGaloisGroup l a)) := by
    ext g
    simp [χ', MonoidHom.mem_ker]
  have hχ' : IsOpen (χ'.ker : Set (⊤ : Subgroup (MarkedLineGaloisGroup l a))) := by
    rw [hker]; exact hχ.preimage continuous_subtype_val
  obtain ⟨f, hfU, hrelf⟩ := (towerKummerTheory_holds k' (RatFunc k') (AlgebraicClosure (RatFunc k')) l
    (ptS a) hb z hz ⊤ (by simp) 1).2.1 χ' hχ'
  obtain ⟨g0, hg0, hfg, hdiv⟩ := dvd_order_finite_place_of_bottom_layer a ha c hc f hfU
  obtain ⟨d, Q, hgQ⟩ := RatFuncOrderFactorization.fact l hl.pos c hcinj g0 hg0 hdiv
  have hQ0 : Q ≠ 0 := by
    rintro rfl; apply hg0; rw [hgQ, zero_pow hl.ne_zero, mul_zero]
  set ζ : MarkedLineTower l a := algebraMap (RatFunc k') (MarkedLineTower l a) (algebraMap k' (RatFunc k') (z 1)) with hζ
  have hζp : IsPrimitiveRoot ζ (l ^ 1) := (hz 1).1.map_of_injective
    (f := (algebraMap (RatFunc k') (MarkedLineTower l a)).comp (algebraMap k' _)) (RingHom.injective _)
  have hζ0 : ζ ≠ 0 := hζp.ne_zero (pow_ne_zero _ hl.ne_zero)
  set y : MarkedLineTower l a := (∏ i, r i 1 ^ (d i)) * algebraMap (RatFunc k') (MarkedLineTower l a) Q with hy
  have hy0 : y ≠ 0 := mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hr0 i 1))
    ((_root_.map_ne_zero _).2 hQ0)
  have hyl : y ^ (l ^ 1) = ((f : towerLayerField (⊤ : Subgroup (MarkedLineGaloisGroup l a))) : MarkedLineTower l a) := by
    rw [hfg, hgQ, pow_one, hy, mul_pow, ← Finset.prod_pow, map_mul, map_pow, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [zpow_pow_comm_field, hrs i 0, hr00 i, map_zpow₀, tM_sub_cM_eq_algebraMap_X_sub, RatFunc.algebraMap_eq_C]
  refine ⟨fun i => (d i : ZMod l), fun σ => ?_⟩
  have h1 := hrelf ⟨σ, Subgroup.mem_top σ⟩ y hyl
  have h2 : σ y = ζ ^ (∑ i, ((PadicInt.toZModPow 1 (Multiplicative.toAdd (ch i σ))).val : ℤ) * d i)
      * y := by
    have e1 : ∀ i, σ (r i 1 ^ (d i)) = ζ ^ (((PadicInt.toZModPow 1
        (Multiplicative.toAdd (ch i σ))).val : ℤ) * d i) * r i 1 ^ (d i) := by
      intro i
      rw [map_zpow₀, hrel i σ 1, mul_zpow, zpow_mul, zpow_natCast]
      simp only [cM, map_pow, hζ]
    rw [hy, map_mul, map_prod, AlgEquiv.commutes, Finset.prod_congr rfl fun i _ => e1 i,
      Finset.prod_mul_distrib, prod_zpow_eq_zpow_sum₆ ζ hζ0]
    ring
  have h3 : ζ ^ (((Multiplicative.toAdd (χ' ⟨σ, Subgroup.mem_top σ⟩)).val : ℕ) : ℤ) =
      ζ ^ (∑ i, ((PadicInt.toZModPow 1 (Multiplicative.toAdd (ch i σ))).val : ℤ) * d i) := by
    rw [zpow_natCast]
    apply mul_right_cancel₀ hy0
    rw [← h2]
    exact h1.symm
  have h4 : ζ ^ ((((Multiplicative.toAdd (χ' ⟨σ, Subgroup.mem_top σ⟩)).val : ℕ) : ℤ) -
      ∑ i, ((PadicInt.toZModPow 1 (Multiplicative.toAdd (ch i σ))).val : ℤ) * d i) = 1 := by
    rw [zpow_sub₀ hζ0, h3, div_self (zpow_ne_zero _ hζ0)]
  rw [hζp.zpow_eq_one_iff_dvd] at h4
  obtain ⟨q, hq⟩ := h4
  have h4' : (l : ℤ) ∣ (((Multiplicative.toAdd (χ' ⟨σ, Subgroup.mem_top σ⟩)).val : ℕ) : ℤ) -
      ∑ i, ((PadicInt.toZModPow 1 (Multiplicative.toAdd (ch i σ))).val : ℤ) * d i :=
    ⟨q, by rw [hq]; simp⟩
  have h5 : (((∑ i, ((PadicInt.toZModPow 1 (Multiplicative.toAdd (ch i σ))).val : ℤ) * d i) : ℤ) :
      ZMod l) = ((((Multiplicative.toAdd (χ' ⟨σ, Subgroup.mem_top σ⟩)).val : ℕ) : ℤ) : ZMod l) := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]; exact h4'
  have hA : (Multiplicative.toAdd (χ' ⟨σ, Subgroup.mem_top σ⟩)).val =
      (Multiplicative.toAdd (χ σ)).val := ZMod.ringEquivCongr_val _ _
  rw [hA, Int.cast_natCast, ZMod.natCast_zmod_val] at h5
  rw [← h5]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [toZMod_eq_toZModPow_one_val, mul_comm]
