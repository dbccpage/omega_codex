import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.ArtinSchreierCurve.DimensionShift
import Gln.AnabelianGeometry.Foundations.FunctionFields.ArtinSchreierCurve.MonomialCount

namespace PadicSections
namespace H

open PadicSections.B

variable {q : ℕ} {k : Type} [Field k] [IsDomain (ArtinSchreierRing q k)]

theorem le_of_zpow_le_zpow_of_lt_one₆ {G : Type} [LinearOrderedCommGroupWithZero G] {w : G} (hw0 : w ≠ 0)
    (hw : w < 1) {a b : ℤ} (h : w ^ a ≤ w ^ b) : b ≤ a := by
  have hu : 1 < w⁻¹ := (one_lt_inv₀ (zero_lt_iff.2 hw0)).2 hw
  have key : ∀ z : ℤ, w ^ z = w⁻¹ ^ (-z) := fun z => by rw [inv_zpow', neg_neg]
  rw [key a, key b] at h
  have := (zpow_le_zpow_iff_right₀ hu).1 h
  omega

theorem artinSchreier_riemann_inequality [Fact q.Prime] [IsAlgClosed k] [CharP k q] (hq2 : q ≠ 2)
    (hF : IsFunField k (ArtinSchreierFunctionField q k)) {g : ℤ} (hg : IsGenus k (ArtinSchreierFunctionField q k) g)
    (D : HDiv k (ArtinSchreierFunctionField q k)) :
    HDiv.deg D + 1 - ((q / 2 : ℕ) : ℤ) ≤ Module.finrank k (LSp D) := by
  classical
  have hp : q.Prime := Fact.out
  have hq : 2 ≤ q := hp.two_le
  have hodd : Odd q := hp.odd_of_ne_two hq2
  have hq' : q = 2 * (q / 2) + 1 := by have := Nat.odd_iff.mp hodd; omega
  obtain ⟨-, hunif, hdiv, -, -, hdeg1, -⟩ := PadicSections.V.CBaseT_base k (ArtinSchreierFunctionField q k) hF
  have hs := smooth_X_pow_char_sub_X (k := k) hq2
  obtain ⟨S, hS⟩ : ∃ S : Finset (HPlace k (ArtinSchreierFunctionField q k)),
      S = D.support.filter (fun V => V ≠ ArtinSchreierPlaceAtInfinity hq) := ⟨_, rfl⟩
  have hmemS : ∀ V, V ∈ S ↔ V ∈ D.support ∧ V ≠ ArtinSchreierPlaceAtInfinity hq := fun V => by
    rw [hS, Finset.mem_filter]
  have hSfin : ∀ V ∈ S, ArtinSchreierBaseCoord q k ∈ V.1 := fun V hV =>
    baseCoord_mem_of_ne_placeAtInfinity hq hodd V ((hmemS V).1 hV).2
  have hc : ∀ V ∈ S, ∃ c : k, V.1.valuation (ArtinSchreierBaseCoord q k - algebraMap k _ c) < 1 :=
    fun V hV => PadicSections.K.RiemannRochSubspace₂.resid V (hdeg1 V) _ (hSfin V hV)
  choose c hc using hc
  let c' : HPlace k (ArtinSchreierFunctionField q k) → k := fun V => if h : V ∈ S then c V h else 0
  have hc' : ∀ V ∈ S, V.1.valuation (ArtinSchreierBaseCoord q k - algebraMap k _ (c' V)) < 1 := by
    intro V hV
    simp only [c', dif_pos hV]
    exact hc V hV
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ∑ V ∈ D.support, (D V).natAbs := ⟨_, rfl⟩
  have hDN : ∀ V, D V ≤ N := by
    intro V
    by_cases hV : V ∈ D.support
    · have h1 : (D V).natAbs ≤ N := hN ▸ Finset.single_le_sum (f := fun V => (D V).natAbs)
        (fun _ _ => Nat.zero_le _) hV
      omega
    · rw [Finsupp.notMem_support_iff.1 hV]; omega
  let f : ArtinSchreierFunctionField q k := ∏ V ∈ S, (ArtinSchreierBaseCoord q k - algebraMap k _ (c' V)) ^ N
  have hf0 : f ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun V _ => pow_ne_zero _ (sub_ne_zero.2 fun h => ?_)
    exact artinSchreierBaseCoord_not_isIntegral q k hq (h ▸ isIntegral_algebraMap)
  obtain ⟨Df, hDf⟩ := hdiv f hf0
  have hDf0 := PadicSections.K.hyperellipticPrincipalDegreeZero_holds k (ArtinSchreierFunctionField q k) _ (q / 2) (ArtinSchreierPlaneCurve hq) hs f Df hf0 hDf
  have hfmem : ∀ V : HPlace k (ArtinSchreierFunctionField q k), ArtinSchreierBaseCoord q k ∈ V.1 → f ∈ V.1 := fun V hV =>
    prod_mem fun W _ => pow_mem (sub_mem hV (V.2.1 _)) _
  have hpos : ∀ V, V ≠ ArtinSchreierPlaceAtInfinity hq → 0 ≤ Df V := by
    intro V hV
    obtain ⟨t, ht⟩ := hunif V
    have h1 := (V.1.valuation_le_one_iff _).2 (hfmem V (baseCoord_mem_of_ne_placeAtInfinity hq hodd V hV))
    rw [hDf V t ht, ← zpow_zero (V.1.valuation t)] at h1
    exact le_of_zpow_le_zpow_of_lt_one₆ (degreeOnePlaces_unif_ne V ht) ht.1 h1
  have norms_le_uniformBound : ∀ V ∈ S, (N : ℤ) ≤ Df V := by
    intro V hV
    obtain ⟨t, ht⟩ := hunif V
    have hta := hSfin V hV
    have h1 : V.1.valuation f ≤ V.1.valuation (ArtinSchreierBaseCoord q k - algebraMap k _ (c' V)) ^ N := by
      simp only [f]
      rw [map_prod, ← Finset.mul_prod_erase _ _ hV]
      calc _ ≤ V.1.valuation ((ArtinSchreierBaseCoord q k - algebraMap k _ (c' V)) ^ N) * 1 :=
            mul_le_mul_of_nonneg_left (Finset.prod_le_one' fun W _ =>
              (V.1.valuation_le_one_iff _).2 (pow_mem (sub_mem hta (V.2.1 _)) _)) zero_le
        _ = _ := by rw [mul_one, map_pow V.1.valuation]
    have h2 : V.1.valuation (ArtinSchreierBaseCoord q k - algebraMap k _ (c' V)) ≤ V.1.valuation t :=
      ht.2 _ (hc' V hV)
    have h3 := h1.trans (pow_le_pow_left₀ zero_le h2 N)
    rw [hDf V t ht, ← zpow_natCast] at h3
    exact le_of_zpow_le_zpow_of_lt_one₆ (degreeOnePlaces_unif_ne V ht) ht.1 h3
  have hD'le : ∀ V, V ≠ ArtinSchreierPlaceAtInfinity hq → (D - Df) V ≤ 0 := by
    intro V hV
    rw [Finsupp.sub_apply]
    by_cases hVD : V ∈ D.support
    · have := norms_le_uniformBound V ((hmemS V).2 ⟨hVD, hV⟩)
      have := hDN V
      omega
    · rw [Finsupp.notMem_support_iff.1 hVD]
      have := hpos V hV
      omega
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ((D - Df) (ArtinSchreierPlaceAtInfinity hq)).toNat := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 2 * q * (m + 1) := ⟨_, rfl⟩
  have hmn : m ≤ n := by
    rw [hn]
    calc m ≤ 1 * (m + 1) := by omega
      _ ≤ 2 * q * (m + 1) := Nat.mul_le_mul_right _ (by omega)
  have hmP := Int.self_le_toNat ((D - Df) (ArtinSchreierPlaceAtInfinity hq))
  have hA : 0 ≤ Finsupp.single (ArtinSchreierPlaceAtInfinity (k := k) hq) (n : ℤ) - (D - Df) := by
    rw [Finsupp.le_def]
    intro V
    rw [Finsupp.sub_apply]
    by_cases hV : V = ArtinSchreierPlaceAtInfinity hq
    · subst hV
      rw [Finsupp.single_eq_same]
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      omega
    · have h1 := hD'le V hV
      have h2 : (Finsupp.single (ArtinSchreierPlaceAtInfinity (k := k) hq) (n : ℤ)) V = 0 := by simp [hV]
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      omega
  have hmono := degreeOnePlaces_mono_bound hg hdeg1 _ hA (D - Df)
  rw [add_sub_cancel, degreeOnePlaces_deg_sub, degreeOnePlaces_deg_sub, degreeOnePlaces_deg_single hdeg1, hDf0]
    at hmono
  have hshift := degreeOnePlaces_shift hg f hf0 Df hDf D
  have := (hg.1 (Finsupp.single (ArtinSchreierPlaceAtInfinity (k := k) hq) (n : ℤ))).1
  have hl := lower_l (k := k) hq hodd n
  rw [card_pairs_weight_le q (q / 2) m n hq' hn] at hl
  omega

end H
end PadicSections
