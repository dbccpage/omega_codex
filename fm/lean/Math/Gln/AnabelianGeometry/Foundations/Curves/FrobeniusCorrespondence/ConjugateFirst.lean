import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusCorrespondence.AnyLevel
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusCorrespondence.ClosedPairs
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusCorrespondence.ConjugateSecond
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusCorrespondence.LevelGroup

noncomputable section

namespace PadicSections
namespace G
namespace HE

variable {K : Type} [Field K]

theorem below_act₂ (c : GK K) (u : ValuationSubring (Cl K)) : below (act c u) = below u := by
  ext a
  unfold below act
  simp only [ValuationSubring.mem_comap]
  change c.symm (algebraMap K (Cl K) a) ∈ u ↔ _
  rw [AlgEquiv.commutes]

theorem conj_fst_mem_partnerGeneratingSet {p l : ℕ} [Fact p.Prime] (D : Datum K) (hR : DensityEvaluationRootConditions p l D)
    (e1 : D.Om → RatFuncZModClosure p) (t : D.Om) (H : Subgroup (GK K)) (k0 : Set D.Om) (i0 : ℕ)
    (ht0 : t ∈ D.R i0) (hk0 : ∀ z ∈ k0, z ∈ D.R i0) (c : GK K) (hc : c ∈ H)
    (hfix : c • t = t ∧ ∀ z ∈ k0, c • z = z)
    (Sf : ℕ → Set (ValuationSubring K))
    (hSg : ∀ i, ∀ u ∈ D.PL, below u ∉ Sf i → GoodEvaluation.Good p D i u)
    (S : Set (ValuationSubring K)) (hS0 : ∀ i ≤ i0, Sf i ⊆ S) (q : GK K × RatFuncZModGaloisGroup p)
    (hq : q ∈ partnerGeneratingSet p D e1 t H k0 S) :
    (c * q.1 * c⁻¹, q.2) ∈ partnerGeneratingSet p D e1 t H k0 S := by
  obtain ⟨h1, h2, u, hu, hS, n, hF, i, hti, hki, W, hW, cv, hcv, hv, j, hj, hjr, hje, hjc⟩ := hq
  have hG0 : GoodEvaluation.Good p D i0 u := hSg i0 u hu (fun h => hS (hS0 i0 le_rfl h))
  have hag : ∀ z ∈ D.R i, z ∈ D.R i0 → D.ev i u z = D.ev i0 u z := by
    intro z hz hz0
    rcases le_total i i0 with hle | hle
    · exact ((hSg i u hu (fun h => hS (hS0 i hle h))).2.2.2.1 i0 hle z hz).symm
    · exact hG0.2.2.2.1 i hle z hz0
  have heq : ∀ z ∈ D.R i, z ∈ D.R i0 → c • z = z →
      c (D.ev i u z) = D.ev i0 (act c u) z := by
    intro z hz hz0 hcz
    rw [hag z hz hz0, ← hG0.2.2.2.2 c z hz0, hcz]
  have hinv2 : ∀ y : Cl K, c (c⁻¹ y) = y := fun y => by simp [AlgEquiv.aut_inv]
  refine ⟨H.mul_mem (H.mul_mem hc h1) (H.inv_mem hc), h2, act c u, hR.1.2.1 c u hu,
    by rw [below_act₂]; exact hS, n, isFrobeniusAt_conj_act p hF c, i0, ht0, hk0, W, hW, cv, hcv, hv,
    fun y => c (j y), ?_, ?_, ?_, ?_⟩
  · refine ⟨fun y hy => absoluteGalois_apply_mem_kSet p c (hj.mapsTo hy), ?_, ?_⟩
    · intro y hy y' hy' h
      exact hj.injOn hy hy' (c.injective h)
    · intro w hw
      obtain ⟨y, hy, hjy⟩ := hj.surjOn (absoluteGalois_apply_mem_kSet p c⁻¹ hw)
      exact ⟨y, hy, by simp only; rw [hjy, hinv2]⟩
  · intro y hy y' hy'
    obtain ⟨ha, hm⟩ := hjr y hy y' hy'
    exact ⟨by simp only; rw [ha, map_add], by simp only; rw [hm, map_mul]⟩
  · intro z hz
    simp only
    rw [hje z hz]
    exact heq z (hki z hz) (hk0 z hz) (hfix.2 z hz)
  · simp only
    rw [hjc]
    exact heq t hti ht0 hfix.1

theorem partnerConjLeftStableAtLevel_holds : PartnerConjLeftStableAtLevel := by
  intro p l _ hl hpl ka K _ _ _ _ _ hK D hR io ch hKo m t ht htc e1 he1 H k0 hL hi g x hgx c hc
  obtain ⟨i0, ht0, hk0⟩ := hi
  have hfix := levelGroup_fixes_generator_and_constants hl hpl (ka := ka) D hR hKo ht hL c hc
  choose Sf hSf hSg using fun i => GoodEvaluation.aa hR.2.2.1 i
  have hS0 : (⋃ i ∈ Finset.range (i0 + 1), Sf i).Finite :=
    (Finset.range (i0 + 1)).finite_toSet.biUnion fun i _ => hSf i
  exact map_mem_partnerPairLimitSet_of_continuous p D e1 t H k0 (fun q => (c * q.1 * c⁻¹, q.2))
    (((continuous_const.mul continuous_fst).mul continuous_const).prodMk continuous_snd)
    _ hS0 (fun S _ hS q hq => conj_fst_mem_partnerGeneratingSet D hR e1 t H k0 i0 ht0 hk0 c hc hfix Sf hSg S
      (fun i hi => (Set.subset_iUnion₂ (s := fun i (_ : i ∈ Finset.range (i0 + 1)) => Sf i) i
        (Finset.mem_range.2 (by omega))).trans hS) q hq) (g, x) hgx

end HE
end G
end PadicSections

end
