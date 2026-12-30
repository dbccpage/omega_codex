import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.GrothendieckConjecture

noncomputable section

namespace PadicSections
namespace G

open GenusZeroSpecialisation HR

namespace RationalPointsReduction

variable {K : Type} [Field K]

theorem redPt_some (u : ValuationSubring (HE.Cl K)) (c : HE.Cl K) (h : c ∈ u) :
    redPt u (some c) = some (res u c h) := by
  simp only [redPt, dif_pos h]; rfl

theorem res_ne (u : ValuationSubring (HE.Cl K)) (x y : HE.Cl K) (hx : x ∈ u) (hy : y ∈ u)
    (hne : x ≠ y) (hinv : (x - y)⁻¹ ∈ u) : res u x hx ≠ res u y hy := by
  intro h
  have hd : x - y ∈ u := u.sub_mem hx hy
  have h0 : IsLocalRing.residue u ⟨x - y, hd⟩ = 0 := by
    have : (⟨x - y, hd⟩ : u) = ⟨x, hx⟩ - ⟨y, hy⟩ := rfl
    rw [this, map_sub, sub_eq_zero]; exact h
  rw [IsLocalRing.residue_eq_zero_iff] at h0
  have hu : IsUnit (⟨x - y, hd⟩ : u) := by
    refine isUnit_iff_exists_inv.mpr ⟨⟨(x - y)⁻¹, hinv⟩, ?_⟩
    apply Subtype.ext
    show (x - y) * (x - y)⁻¹ = 1
    exact mul_inv_cancel₀ (sub_ne_zero.mpr hne)
  exact ((IsLocalRing.mem_maximalIdeal _).mp h0) hu

theorem rat_of (h1 : GaloisFixedIsRational) [NumberField K] {n : ℕ} (a : Fin n → Option (HE.Cl K))
    (hf : GenusZeroSpecialisation.Fixed a) : ∃ b : Fin n → Option K, ∀ j, a j = (b j).map (algebraMap K (HE.Cl K)) := by
  have : ∀ j, ∃ c : Option K, a j = c.map (algebraMap K (HE.Cl K)) := by
    intro j
    cases hj : a j with
    | none => exact ⟨none, rfl⟩
    | some x =>
      obtain ⟨c, hc⟩ := h1 K x (fun g => by
        have := hf g j; rw [hj] at this; simpa using this)
      exact ⟨some c, by simp [hc]⟩
  choose b hb using this
  exact ⟨b, hb⟩

end RationalPointsReduction

theorem tuplesEqOfReductionsMatch_of (h1 : GaloisFixedIsRational) (h2 : ExistsPlaceResiduesFixed) : TuplesEqOfReductionsMatch := by
  intro l n hl K _ _ a a' ha ha' hf hf' hM
  obtain ⟨b, hb⟩ := RationalPointsReduction.rat_of h1 a hf
  obtain ⟨b', hb'⟩ := RationalPointsReduction.rat_of h1 a' hf'
  classical
  let T : Finset K := Finset.univ.biUnion (fun j => (b j).toFinset ∪ (b' j).toFinset)
  let U : Finset K := ((T ×ˢ T).filter (fun q => q.1 ≠ q.2)).image (fun q => q.1 - q.2)
  have hU : ∀ c ∈ U, c ≠ 0 := by
    intro c hc
    simp only [U, Finset.mem_image, Finset.mem_filter] at hc
    obtain ⟨q, ⟨-, hq⟩, rfl⟩ := hc
    exact sub_ne_zero.mpr hq
  obtain ⟨p, u, hu, hp, hpl, hch, halg, hT, hUu, hfix⟩ := h2 l K T U hU
  have memT : ∀ j c, b j = some c → c ∈ T := by
    intro j c h
    simp only [T, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
    exact ⟨j, Or.inl (by simp [h])⟩
  have memT' : ∀ j c, b' j = some c → c ∈ T := by
    intro j c h
    simp only [T, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
    exact ⟨j, Or.inr (by simp [h])⟩
  have sep : ∀ c d, c ∈ T → d ∈ T → c ≠ d → ∀ hc hd,
      res u (algebraMap K (HE.Cl K) c) hc ≠ res u (algebraMap K (HE.Cl K) d) hd := by
    intro c d hc hd hne hc' hd'
    have hcd : c - d ∈ U := by
      simp only [U, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
      exact ⟨(c, d), ⟨⟨hc, hd⟩, hne⟩, rfl⟩
    have := (hUu _ hcd).2
    rw [map_sub] at this
    exact RationalPointsReduction.res_ne u _ _ hc' hd' (fun h => hne ((algebraMap K (HE.Cl K)).injective h)) this
  have good : ∀ (x : Fin n → Option (HE.Cl K)) (y : Fin n → Option K), PtNorm x →
      (∀ j, x j = (y j).map (algebraMap K (HE.Cl K))) → (∀ j c, y j = some c → c ∈ T) →
      Good p l u x := by
    intro x y hx hxy hyT
    refine ⟨hu, hp, hpl, hch, halg, ?_⟩
    intro j k hjk
    apply hx.1
    simp only [abar] at hjk
    rw [hxy j, hxy k] at hjk ⊢
    cases hj : y j with
    | none =>
      cases hk : y k with
      | none => rfl
      | some d => simp [hj, hk, redPt, hT d (hyT k d hk)] at hjk
    | some c =>
      cases hk : y k with
      | none => simp [hj, hk, redPt, hT c (hyT j c hj)] at hjk
      | some d =>
        simp only [hj, hk, Option.map_some] at hjk
        rw [RationalPointsReduction.redPt_some u _ (hT c (hyT j c hj)),
          RationalPointsReduction.redPt_some u _ (hT d (hyT k d hk))] at hjk
        by_contra hne
        have hcd : c ≠ d := fun h => hne (by rw [h])
        exact sep c d (hyT j c hj) (hyT k d hk) hcd _ _ (Option.some_injective _ hjk)
  by_contra hne
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  obtain ⟨σ, hσ⟩ := hM p u (good a b ha hb memT) (good a' b' ha' hb' memT') i
  simp only [abar] at hσ
  rw [hb i, hb' i] at hσ hi
  cases hj : b i with
  | none =>
    cases hk : b' i with
    | none => simp [hj, hk] at hi
    | some d => simp [hj, hk, redPt, hT d (memT' i d hk)] at hσ
  | some c =>
    cases hk : b' i with
    | none => simp [hj, hk, redPt, hT c (memT i c hj)] at hσ
    | some d =>
      simp only [hj, hk, Option.map_some] at hσ hi
      rw [RationalPointsReduction.redPt_some u _ (hT c (memT i c hj)),
        RationalPointsReduction.redPt_some u _ (hT d (memT' i d hk))] at hσ
      simp only [Option.map_some] at hσ
      rw [hfix c (hT c (memT i c hj)) σ] at hσ
      have hcd : d ≠ c := fun h => hi (by rw [h])
      exact sep d c (memT' i d hk) (memT i c hj) hcd _ _ (Option.some_injective _ hσ)

end G
end PadicSections
