import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.LocalArtinMap.UniquenessStatements

set_option autoImplicit false

noncomputable section

open scoped NumberField
open Topology

namespace ArtinAllFieldsLemmas.LocalArtinMapUniqueness

variable {K : Type} [NormedField K] [IsUltrametricDist K]

theorem norm_eq_one_of_near {ε : ℝ} (hε : ε ≤ 1) {u : Kˣ} (hu : ‖(u : K) - 1‖ < ε) : ‖(u : K)‖ = 1 := by
  have h : ‖(u : K) - 1‖ ≠ ‖(1 : K)‖ := by
    rw [norm_one]; exact ne_of_lt (lt_of_lt_of_le hu hε)
  have h2 := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h
  rw [sub_add_cancel, norm_one] at h2
  rw [h2, max_eq_right (le_of_lt (lt_of_lt_of_le hu hε))]

variable (K) in
def nearOne (ε : ℝ) (hε0 : 0 < ε) (hε : ε ≤ 1) : Subgroup Kˣ where
  carrier := {u | ‖(u : K) - 1‖ < ε}
  one_mem' := by simpa using hε0
  mul_mem' := by
    intro u v hu hv
    simp only [Set.mem_ofPred_eq, Units.val_mul] at *
    have e : (u : K) * v - 1 = (u : K) * ((v : K) - 1) + ((u : K) - 1) := by ring
    rw [e]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ hu)
    rwa [norm_mul, norm_eq_one_of_near hε hu, one_mul]
  inv_mem' := by
    intro u hu
    simp only [Set.mem_ofPred_eq] at *
    have e : ((u⁻¹ : Kˣ) : K) - 1 = ((u⁻¹ : Kˣ) : K) * (1 - (u : K)) := by
      rw [mul_sub, mul_one, Units.inv_mul]
    rw [e, norm_mul, norm_sub_rev, Units.val_inv_eq_inv_val, norm_inv, norm_eq_one_of_near hε hu,
      inv_one, one_mul]
    exact hu

theorem isOpen_nearOne (ε : ℝ) (hε0 : 0 < ε) (hε : ε ≤ 1) :
    IsOpen (nearOne K ε hε0 hε : Set Kˣ) := by
  have h : (nearOne K ε hε0 hε : Set Kˣ) = (Units.val : Kˣ → K) ⁻¹' Metric.ball 1 ε := by
    ext u
    simp only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, SetLike.mem_coe]
    exact Iff.rfl
  rw [h]
  exact Metric.isOpen_ball.preimage Units.continuous_val

omit [IsUltrametricDist K] in
theorem finiteIndex_of_gt [ProperSpace K] {U : Subgroup Kˣ} (hU : IsOpen (U : Set Kˣ)) {y : Kˣ} (hy : y ∈ U)
    (h1 : 1 < ‖(y : K)‖) : U.FiniteIndex := by
  let C : Set Kˣ := {u | 1 ≤ ‖(u : K)‖ ∧ ‖(u : K)‖ ≤ ‖(y : K)‖}
  have hC : IsCompact C := by
    rw [(Units.isEmbedding_val₀ (G₀ := K)).isInducing.isCompact_iff]
    have he : (Units.val : Kˣ → K) '' C = {z : K | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ ‖(y : K)‖} := by
      ext z
      refine ⟨?_, fun hz => ?_⟩
      · rintro ⟨u, hu, rfl⟩
        exact hu
      · have hz0 : z ≠ 0 := by
          intro h
          have := hz.1
          simp [h] at this
          linarith
        exact ⟨Units.mk0 z hz0, hz, rfl⟩
    rw [he]
    refine (isCompact_closedBall (0 : K) ‖(y : K)‖).of_isClosed_subset ?_ ?_
    · exact (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
    · intro z hz
      simpa using hz.2
  have hs : (Set.univ : Set (Kˣ ⧸ U)) = QuotientGroup.mk '' C := by
    refine (Set.eq_univ_of_forall ?_).symm
    intro q
    induction q using QuotientGroup.induction_on with
    | H g =>
      obtain ⟨n, hn1, hn2⟩ := exists_mem_Ico_zpow (norm_pos_iff.2 g.ne_zero) h1
      have hy0 : 0 < ‖(y : K)‖ := lt_trans zero_lt_one h1
      refine ⟨g * (y ^ n)⁻¹, ?_, ?_⟩
      · have hval : ‖((g * (y ^ n)⁻¹ : Kˣ) : K)‖ = ‖(g : K)‖ / ‖(y : K)‖ ^ n := by
          rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val, norm_mul, norm_inv, norm_zpow,
            div_eq_mul_inv]
        show 1 ≤ _ ∧ _
        rw [hval, le_div_iff₀ (zpow_pos hy0 n), one_mul, div_le_iff₀ (zpow_pos hy0 n)]
        refine ⟨hn1, ?_⟩
        rw [zpow_add_one₀ hy0.ne'] at hn2
        linarith [mul_comm (‖(y : K)‖) (‖(y : K)‖ ^ n)]
      · rw [QuotientGroup.eq]
        have : (g * (y ^ n)⁻¹)⁻¹ * g = y ^ n := by group
        rw [this]
        exact U.zpow_mem hy n
  have : DiscreteTopology (Kˣ ⧸ U) := QuotientGroup.discreteTopology hU
  have : CompactSpace (Kˣ ⧸ U) := ⟨by rw [hs]; exact hC.image QuotientGroup.continuous_mk⟩
  have : Finite (Kˣ ⧸ U) := finite_of_compact_of_discrete
  exact Subgroup.finiteIndex_of_finite_quotient

omit [IsUltrametricDist K] in
theorem finiteIndex_of_ne [ProperSpace K] {U : Subgroup Kˣ} (hU : IsOpen (U : Set Kˣ)) {y : Kˣ} (hy : y ∈ U)
    (h1 : ‖(y : K)‖ ≠ 1) : U.FiniteIndex := by
  rcases lt_or_gt_of_ne h1 with h | h
  · refine finiteIndex_of_gt hU (U.inv_mem hy) ?_
    rw [Units.val_inv_eq_inv_val, norm_inv]
    exact one_lt_inv₀ (norm_pos_iff.2 y.ne_zero) |>.2 h
  · exact finiteIndex_of_gt hU hy h

theorem eq_of_mem_all [ProperSpace K] {y y' : Kˣ} (h1 : ‖(y : K)‖ ≠ 1) (hn : ‖(y' : K)‖ = ‖(y : K)‖)
    (h : ∀ U : Subgroup Kˣ, IsOpen (U : Set Kˣ) → U.FiniteIndex → y ∈ U → y' ∈ U) : y' = y := by
  by_contra hne
  have hz : ((y' * y⁻¹ : Kˣ) : K) - 1 ≠ 0 := by
    intro h0
    apply hne
    rw [sub_eq_zero, Units.val_eq_one] at h0
    exact mul_inv_eq_one.1 h0
  have hε0 : 0 < min 1 ‖((y' * y⁻¹ : Kˣ) : K) - 1‖ := lt_min zero_lt_one (norm_pos_iff.2 hz)
  let B : Subgroup Kˣ := nearOne K _ hε0 (min_le_left _ _)
  have hU : IsOpen ((B ⊔ Subgroup.zpowers y : Subgroup Kˣ) : Set Kˣ) :=
    Subgroup.isOpen_mono le_sup_left (isOpen_nearOne _ hε0 (min_le_left _ _))
  have hyU : y ∈ B ⊔ Subgroup.zpowers y := Subgroup.mem_sup_right (Subgroup.mem_zpowers y)
  obtain ⟨b, hb, c, hc, hbc⟩ := Subgroup.mem_sup.1 (h _ hU (finiteIndex_of_ne hU hyU h1) hyU)
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hc
  have hb1 : ‖(b : K)‖ = 1 := norm_eq_one_of_near (min_le_left _ _) hb
  have hn' : ‖(y : K)‖ ^ n = ‖(y : K)‖ ^ (1 : ℤ) := by
    rw [zpow_one]
    refine Eq.trans ?_ hn
    rw [← hbc, Units.val_mul, norm_mul, hb1, one_mul, Units.val_zpow_eq_zpow_val, norm_zpow]
  have n1 : n = 1 := zpow_right_injective₀ (norm_pos_iff.2 y.ne_zero) h1 hn'
  rw [n1, zpow_one] at hbc
  have hbz : b = y' * y⁻¹ := eq_mul_inv_of_mul_eq hbc
  rw [hbz] at hb
  exact lt_irrefl _ (lt_of_lt_of_le (show ‖((y' * y⁻¹ : Kˣ) : K) - 1‖ < min 1 ‖((y' * y⁻¹ : Kˣ) : K) - 1‖ from hb)
    (min_le_right _ _))

theorem exists_norm_ne_one (x : LocalCorrespondence.LF) : ∃ y : x.Kˣ, ‖(y : x.K)‖ ≠ 1 := by
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm x.K
  have hc0 : c ≠ 0 := norm_pos_iff.1 (lt_trans zero_lt_one hc)
  exact ⟨Units.mk0 c hc0, ne_of_gt hc⟩

theorem main (x : LocalCorrespondence.LF) (a a' : x.W →* x.Kˣ) (he : ArtinAllFieldsProofs.SatoTateObjects.LocExAt x) (ha : ArtinAllFieldsProofs.SatoTateObjects.IsArtinMapAt x a)
    (ha' : ArtinAllFieldsProofs.SatoTateObjects.IsArtinMapAt x a') : a = a' := by
  have hmem : ∀ (w : x.W) (U : Subgroup x.Kˣ), IsOpen (U : Set x.Kˣ) → U.FiniteIndex → a w ∈ U → a' w ∈ U := by
    intro w U hU hf hw
    obtain ⟨L, iF, iA, hL⟩ := he U hU hf
    rw [hL] at hw ⊢
    exact (ha'.2.2 L w).1 ((ha.2.2 L w).2 hw)
  have step : ∀ w : x.W, ‖(a w : x.K)‖ ≠ 1 → a' w = a w := fun w h1 =>
    eq_of_mem_all h1 (by rw [ha'.2.1, ha.2.1]) (hmem w)
  obtain ⟨y, hy⟩ := exists_norm_ne_one x
  obtain ⟨w₀, rfl⟩ := ha.1 y
  refine MonoidHom.ext fun w => ?_
  by_cases h1 : ‖(a w : x.K)‖ = 1
  · have h2 : a' (w * w₀) = a (w * w₀) := step _ (by rw [map_mul, Units.val_mul, norm_mul, h1, one_mul]; exact hy)
    rw [map_mul, map_mul, step w₀ hy] at h2
    exact (mul_right_cancel h2).symm
  · exact (step w h1).symm

end ArtinAllFieldsLemmas.LocalArtinMapUniqueness

theorem ArtinAllFieldsProofs.SatoTateObjects.artinMapUnique_holds : ArtinAllFieldsProofs.SatoTateObjects.ArtinMapUnique := by
  unfold ArtinAllFieldsProofs.SatoTateObjects.ArtinMapUnique
  exact ArtinAllFieldsLemmas.LocalArtinMapUniqueness.main
