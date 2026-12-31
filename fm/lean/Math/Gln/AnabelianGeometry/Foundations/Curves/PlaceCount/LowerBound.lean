import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PlaceCount.ResidueDegrees

noncomputable section

namespace PadicSections
namespace G
namespace PlaceCountLowerBound

open B HR GeometricTowerFields

theorem rootBound (P : Polynomial ℤ) (g : ℕ) (hdeg : P.natDegree = 2 * g) (Q : ℝ)
    (hR : ∀ α ∈ (P.map (Int.castRingHom ℂ)).roots, ‖α‖ ^ 2 = Q) (j : ℕ) :
    ‖((P.map (Int.castRingHom ℂ)).roots.map (· ^ j)).sum‖ ≤ 2 * g * Real.sqrt Q ^ j := by
  refine (norm_multiset_sum_le _).trans ?_
  rw [Multiset.map_map]
  have hcard : Multiset.card (P.map (Int.castRingHom ℂ)).roots ≤ 2 * g := by
    refine (Polynomial.card_roots' _).trans ?_
    rw [← hdeg]; exact Polynomial.natDegree_map_le
  have hα : ∀ α ∈ (P.map (Int.castRingHom ℂ)).roots,
      (Norm.norm ∘ fun x : ℂ => x ^ j) α = Real.sqrt Q ^ j := by
    intro α hα
    simp only [Function.comp, norm_pow]
    rw [← hR α hα, Real.sqrt_sq (norm_nonneg α)]
  rw [Multiset.map_congr rfl hα, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast hcard


theorem weilPlaceCountLowerBound_holds : CrossedMapsToPoints.WeilPlaceCountLowerBound := by
  intro p hp ka K _ _ _ _ _ hK S' hS' u0 d0 hu0
  classical
  letI := Fintype.ofFinite ka
  obtain ⟨r, -, hr⟩ := FiniteField.card ka p
  have hq : Nat.card ka = p ^ (r : ℕ) := by rw [Nat.card_eq_fintype_card, hr]
  have hrd0 : (r : ℕ) ∣ d0 := PlaceDegreeResidueField.dvd_deg hp ka (HE.below u0) d0 r hu0 hq
  obtain ⟨g, P, hdeg, hR, hcnt⟩ := FrobeniusFixedPlaceCount.cnt hp ka hK
  obtain ⟨hne, exists_place_above₆⟩ := PlaceFiberCount.placeFibreCardEqDegree_holds p hp ka K hK
  set T : Set (HPlace (kk p K) (LL p K)) := {x | piK p K x ∈ S'} with hT
  have hTf : T.Finite := by
    have hsub : T ⊆ ⋃ s ∈ S', {x | piK p K x = s} := fun x hx => Set.mem_biUnion hx rfl
    refine (hS'.biUnion fun s _ => ?_).subset hsub
    by_cases hs : s = ⊤
    · refine Set.finite_empty.subset fun x hx => ?_
      exact hne x (hx.trans hs)
    · exact (exists_place_above₆ s hs).1
  refine ⟨(4 * g + 2 * T.ncard + 2) ^ 2, fun D hD hdD => ?_⟩
  obtain ⟨j, rfl⟩ := dvd_trans hrd0 hdD
  have hr1 : 1 ≤ (r : ℕ) := r.2
  have hj : 1 ≤ j := by
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h; simp at hD
    · exact h
  set F : Set (HPlace (kk p K) (LL p K)) :=
    {x | EigenvalueRatioUnit.placeDegreeLog (Nat.card ka) (piK p K x) ∣ j} with hFd
  obtain ⟨hFf, hFc⟩ := hcnt j hj
  set G := F \ T with hGd
  have hGf : G.Finite := hFf.subset Set.sdiff_subset
  refine ⟨hGf.toFinset.image (PlaceDegreeResidueField.phi hp ka), ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (PlaceDegreeResidueField.phi_inj hp ka), ← Set.ncard_eq_toFinset_card _ hGf]
    have hFG : (F.ncard : ℝ) ≤ G.ncard + T.ncard := by
      have h1 : F ⊆ G ∪ T := fun x hx => by
        by_cases h : x ∈ T
        · exact Or.inr h
        · exact Or.inl ⟨hx, h⟩
      have h2 := Set.ncard_le_ncard h1 (hGf.union hTf)
      have h3 := Set.ncard_union_le G T
      exact_mod_cast h2.trans h3
    have hc' : (Nat.card ka : ℂ) ^ j + 1 = (((Nat.card ka : ℝ) ^ j + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hc'] at hFc
    have hre := congrArg Complex.re hFc
    rw [Complex.sub_re, Complex.ofReal_re, Complex.natCast_re] at hre
    have hsum := rootBound P g hdeg _ hR j
    have hle := Complex.re_le_norm (((P.map (Int.castRingHom ℂ)).roots.map (· ^ j)).sum)
    have hF1 : (Nat.card ka : ℝ) ^ j + 1 - 2 * g * Real.sqrt (Nat.card ka) ^ j ≤ F.ncard := by
      linarith
    set z := Real.sqrt (Nat.card ka) ^ j with hz
    have hz0 : 0 ≤ z := by positivity
    have hqj : (Nat.card ka : ℝ) ^ j = (p : ℝ) ^ ((r : ℕ) * j) := by rw [hq]; push_cast; rw [pow_mul]
    have hz2 : z ^ 2 = (p : ℝ) ^ ((r : ℕ) * j) := by
      rw [hz, ← pow_mul, mul_comm j 2, pow_mul, Real.sq_sqrt (by positivity), hqj]
    have hDp : (((r : ℕ) * j : ℕ) : ℝ) < (p : ℝ) ^ ((r : ℕ) * j) := by
      exact_mod_cast Nat.lt_pow_self hp.one_lt
    have h1 : (((4 * g + 2 * T.ncard + 2) ^ 2 : ℕ) : ℝ) ≤ (((r : ℕ) * j : ℕ) : ℝ) := by
      exact_mod_cast hD
    have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
    have hT0 : (0 : ℝ) ≤ T.ncard := Nat.cast_nonneg _
    push_cast at h1 hDp
    have hM : (4 * g + 2 * T.ncard + 2 : ℝ) ≤ z := by nlinarith
    rw [hqj] at hF1
    rw [← hz2] at hF1 ⊢
    nlinarith [mul_le_mul_of_nonneg_left hM hz0]
  · intro v hv
    rw [Finset.mem_image] at hv
    obtain ⟨x, hx, rfl⟩ := hv
    rw [Set.Finite.mem_toFinset] at hx
    obtain ⟨hxF, hxT⟩ := hx
    refine ⟨PlaceDegreeResidueField.phi_ne_top hp ka x, fun u hu => ?_⟩
    have hb := PlaceDegreeResidueField.phi_below hp ka x u hu
    refine ⟨by rw [hb]; exact hxT, ?_⟩
    let V : HPlace ka K := ⟨piK p K x, fun c => FrobeniusPlaceStabilizer.algebraMap_const_mem_place_below ka x c, hne x⟩
    have hd1 : 1 ≤ V.deg := FunctionFieldLFunctionRoots.place_deg_pos_of_isFunField hp hK V
    have hdF : EigenvalueRatioUnit.placeDegreeLog (Nat.card ka) (piK p K x) = V.deg := PlaceFiberCount.residueDegree_eq_place_deg ka K V hd1
    refine ⟨(r : ℕ) * V.deg, ?_, ?_⟩
    · have key : ∀ s : ValuationSubring K, s = piK p K x →
          Nat.card (IsLocalRing.ResidueField s) = p ^ ((r : ℕ) * V.deg) := by
        rintro s rfl
        exact (PlaceDegreeResidueField.resCard hp ka hK V).trans (by rw [hq, ← pow_mul])
      exact key _ hb
    · have hxF' : V.deg ∣ j := hdF ▸ hxF
      exact Nat.mul_dvd_mul_left _ hxF'

end PlaceCountLowerBound
end G
end PadicSections
