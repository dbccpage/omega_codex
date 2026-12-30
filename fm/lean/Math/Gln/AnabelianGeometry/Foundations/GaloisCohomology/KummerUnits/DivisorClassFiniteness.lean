import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerUnits.Statement
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.Main
import Gln.AnabelianGeometry.Foundations.Curves.DivisorFiniteness.PlacesOfGivenDegree
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerPlaces.ValuationExtension
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.Main

noncomputable section

namespace PadicSections
namespace G
namespace SUnitKummerRepresentation

open FunctionFieldLFunctionRoots

theorem clConst {ka' K : Type} [Field ka'] [Finite ka'] [Field K] [Algebra ka' K]
    (v : ValuationSubring K) (c : ka') : algebraMap ka' K c ∈ v := by
  obtain ⟨O, hO⟩ := ptAvgVal_ext (F := K) (E := HE.Cl K) v
  have h := algebraMap_finite_mem_below (ka := ka') O c
  have hb : HE.below O = v := hO
  rwa [hb] at h

theorem clZpowInj {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {q : Γ} (h0 : q ≠ 0) (h1 : q < 1)
    {m n : ℤ} (h : q ^ m = q ^ n) : m = n :=
  (zpow_right_strictAnti₀ (zero_lt_iff.2 h0) h1).injective h

theorem clDegSingle {ka' K : Type} [Field ka'] [Field K] [Algebra ka' K] (V : B.HPlace ka' K) :
    B.degHom ka' K (Finsupp.single V 1) = (V.deg : ℤ) := by
  show B.HDiv.deg (Finsupp.single V 1) = _
  unfold B.HDiv.deg
  rw [Finsupp.sum_single_index (by simp), one_mul]

theorem classStatement₂_holds : ClassStatement₂ := by
  intro p hp ka' K _ _ _ _ _ hK S hS
  classical
  obtain ⟨hU, -, -, -, hDiv, -, hPdeg, -, -⟩ := base_holds ka' K hK
  obtain ⟨-, hRep, -⟩ := functionFieldDivisorFiniteness_holds ka' K hK
  by_cases hne : Nonempty (B.HPlace ka' K)
  swap
  · refine ⟨S, hS, le_rfl, fun M _ f _ _ => ⟨1, one_ne_zero, fun v hv _ => ?_⟩⟩
    exact absurd ⟨⟨v, clConst v, hv⟩⟩ hne
  obtain ⟨x0⟩ := hne
  set d0 : ℤ := (x0.deg : ℤ) with hd0
  have hd0p : 0 < d0 := by
    have := (hPdeg x0).1
    omega
  choose R hR using hRep
  let T : Finset (B.HPlace ka' K) := (Finset.Ico 0 d0).biUnion (fun n => (R n).biUnion (fun D' => D'.support))
  let S' : Set (ValuationSubring K) := S ∪ {x0.1} ∪ (fun V : B.HPlace ka' K => V.1) '' (T : Set _)
  refine ⟨S', (hS.union (Set.finite_singleton _)).union (T.finite_toSet.image _),
    fun v hv => Or.inl (Or.inl hv), ?_⟩
  intro M hM f hf0 hord
  obtain ⟨Df, hDf⟩ := hDiv f hf0
  have hdvd : ∀ V : B.HPlace ka' K, V.1 ∉ S → (M : ℤ) ∣ Df V := by
    intro V hVS
    obtain ⟨c, hc0, hc⟩ := hord V.1 V.2.2 hVS
    obtain ⟨Dc, hDc⟩ := hDiv c hc0
    obtain ⟨t, ht⟩ := hU V
    have e : V.1.valuation t ^ Df V = V.1.valuation t ^ (Dc V * M) := by
      rw [← hDf V t ht, hc, hDc V t ht, zpow_mul, zpow_natCast]
    exact ⟨Dc V, by rw [clZpowInj (B.Voc_unif_ne_zero V ht) ht.1 e, mul_comm]⟩
  let E : B.HDiv ka' K := Df.filter (fun V => V.1 ∉ S')
  let D0 : B.HDiv ka' K := E.mapRange (fun n => n / (M : ℤ)) (by simp)
  have hD0 : ∀ V : B.HPlace ka' K, V.1 ∉ S' → D0 V = Df V / M := by
    intro V hV
    simp only [D0, E, Finsupp.mapRange_apply]
    rw [Finsupp.filter_apply, if_pos hV]
  set n := B.degHom ka' K D0
  set q := n / d0
  set j := n % d0
  have hj0 : 0 ≤ j := Int.emod_nonneg _ hd0p.ne'
  have hj1 : j < d0 := Int.emod_lt_of_pos _ hd0p
  let Dj : B.HDiv ka' K := D0 - q • Finsupp.single x0 1
  have hDj : Dj.deg = j := by
    show B.degHom ka' K Dj = j
    simp only [Dj, map_sub, map_zsmul, clDegSingle, smul_eq_mul]
    rw [← hd0]
    have := Int.mul_ediv_add_emod n d0
    simp only [j, q]
    linarith [mul_comm d0 (n / d0)]
  obtain ⟨D', hD'R, hD'P⟩ := hR j Dj hDj
  obtain ⟨a, ha0, hDa⟩ := hD'P
  refine ⟨a, ha0, fun v hvt hvS' => ?_⟩
  let V : B.HPlace ka' K := ⟨v, clConst v, hvt⟩
  have hVS : V.1 ∉ S := fun h => hvS' (Or.inl (Or.inl h))
  have hx0 : x0 ≠ V := by
    intro h; exact hvS' (Or.inl (Or.inr (Set.mem_singleton_iff.2 (by rw [h]))))
  have hD'V : D' V = 0 := by
    by_contra hne
    refine hvS' (Or.inr ⟨V, ?_, rfl⟩)
    simp only [T, Finset.coe_biUnion, Finset.coe_Ico, Set.mem_iUnion, Finset.mem_coe]
    exact ⟨j, ⟨hj0, hj1⟩, D', hD'R, Finsupp.mem_support_iff.2 hne⟩
  obtain ⟨t, ht⟩ := hU V
  have htne := B.Voc_unif_ne_zero V ht
  have haV : V.1.valuation a = V.1.valuation t ^ (Df V / M) := by
    rw [hDa V t ht]
    congr 1
    simp only [Dj, Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.single_apply, if_neg hx0,
      smul_zero, sub_zero, hD'V]
    exact hD0 V hvS'
  obtain ⟨s, hs⟩ := hdvd V hVS
  have hsq : Df V / M = s := by
    rw [hs]; exact Int.mul_ediv_cancel_left _ (by exact_mod_cast hM.ne')
  show V.1.valuation (f / a ^ M) = 1
  rw [map_div₀, map_pow, hDf V t ht, haV, hsq, hs, ← zpow_natCast, ← zpow_mul, mul_comm,
    div_self (zpow_ne_zero _ htne)]

end SUnitKummerRepresentation
end G
end PadicSections
