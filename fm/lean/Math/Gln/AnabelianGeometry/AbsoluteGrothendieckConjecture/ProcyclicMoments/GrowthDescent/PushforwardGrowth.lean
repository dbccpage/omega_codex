import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.GrowthDescent.LatticePushforward
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.SupportOnEigenvectors.CosetVanishing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.OrbitSums.OrbitSum

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.GrowthDescent
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.SecondMomentDistributions.LatticeOrbitSums
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section Group
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]

theorem norm_mul_dist_le_of_coset_bound (Q : Dist p F) (K : Subgroup F)
    (hK : IsOpen (K : Set F)) (g : LocallyConstant F ℂ_[p]) (hg : ∀ x, ∀ k ∈ K, g (x * k) = g x)
    (hg1 : ∀ x, ‖g x‖ ≤ 1) (c : ℂ_[p]) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ z, g z ≠ 0 → ∀ f : LocallyConstant F ℂ_[p], IsInd p f {x | z⁻¹ * x ∈ K} →
      ‖c * Q f‖ ≤ B) : ‖c * Q g‖ ≤ B := by
  classical
  have : Finite (F ⧸ K) := Subgroup.quotient_finite_of_isOpen K hK
  have := Fintype.ofFinite (F ⧸ K)
  have hKc : IsClopen (K : Set F) := ⟨K.isClosed_of_isOpen hK, hK⟩
  have hcl : ∀ a : F, IsClopen {x | a⁻¹ * x ∈ K} := fun a =>
    hKc.preimage (continuous_const.mul continuous_id)
  let ind : F ⧸ K → LocallyConstant F ℂ_[p] := fun q =>
    LocallyConstant.charFn ℂ_[p] (hcl (Quotient.out q))
  have hind : ∀ q x, ind q x = if (QuotientGroup.mk x : F ⧸ K) = q then 1 else 0 := by
    intro q x
    simp only [ind, LocallyConstant.coe_charFn, Set.indicator_apply, Set.mem_setOf_eq,
      Pi.one_apply]
    congr 1
    apply propext
    rw [← QuotientGroup.eq, QuotientGroup.out_eq']
    exact eq_comm
  have hdec : g = ∑ q, g (Quotient.out q) • ind q := by
    apply LocallyConstant.coe_injective
    have := map_sum (LocallyConstant.coeFnAddMonoidHom (X := F) (Y := ℂ_[p]))
      (fun q => g (Quotient.out q) • ind q) Finset.univ
    have h3 : (⇑(∑ q, g (Quotient.out q) • ind q) : F → ℂ_[p]) =
        ∑ q, ⇑(g (Quotient.out q) • ind q) := this
    rw [h3]
    funext x
    simp only [Finset.sum_apply]
    symm
    refine (Fintype.sum_eq_single (QuotientGroup.mk x : F ⧸ K) fun q hq => ?_).trans ?_
    · rw [LocallyConstant.coe_smul, Pi.smul_apply, hind, if_neg (Ne.symm hq), smul_zero]
    · rw [LocallyConstant.coe_smul, Pi.smul_apply, hind, if_pos rfl, smul_eq_mul, mul_one]
      have h1 : (QuotientGroup.mk (Quotient.out (QuotientGroup.mk x : F ⧸ K)) : F ⧸ K) =
          QuotientGroup.mk x := QuotientGroup.out_eq' _
      rw [QuotientGroup.eq] at h1
      have h2 := hg x _ (K.inv_mem h1)
      rw [show x * ((Quotient.out (QuotientGroup.mk x : F ⧸ K))⁻¹ * x)⁻¹ =
        Quotient.out (QuotientGroup.mk x : F ⧸ K) by group] at h2
      exact h2
  rw [hdec, map_sum, Finset.mul_sum]
  apply orb_norm_sum_le p _ _ _ hB
  intro q _
  rw [map_smul, smul_eq_mul, show c * (g (Quotient.out q) * Q (ind q)) =
    g (Quotient.out q) * (c * Q (ind q)) by ring, norm_mul]
  by_cases hq : g (Quotient.out q) = 0
  · rw [hq, norm_zero, zero_mul]; exact hB
  · refine (mul_le_of_le_one_left (norm_nonneg _) (hg1 _)).trans (h _ hq (ind q) (fun x => ?_))
    simp only [ind, LocallyConstant.coe_charFn, Set.indicator_apply]
    constructor
    · intro hx; rw [if_pos hx]; rfl
    · intro hx; rw [if_neg hx]

theorem cell_subset_cell_of_le {ι : Type} {k n : ℕ} (h : k ≤ n) (a : Lat p ι) : cell p n a ⊆ cell p k a := by
  intro x hx i
  refine (hx i).trans ?_
  apply zpow_le_zpow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  simpa using h

theorem ordOn_latticePushforward_of_isNotEigenvector {φ : MulAut F} {Q : Dist p F} {i : ℕ} (hPP : PP p φ Q i) (W : Subgroup F)
    (hW : IsOpen (W : Set F)) (hAb : HasAbelianisationCoordinates p W) {h' : ℕ} (J : F → Lat p (Fin h'))
    (hJ : ContinuousOn J W) (hhom : ∀ x ∈ W, ∀ y ∈ W, J (x * y) = J x + J y)
    (S : Set (Lat p (Fin h'))) (hS : IsClosed S) (k : ℕ) (hSk : ∀ a ∈ S, cell p k a ⊆ S)
    (hgood : ∀ y ∈ W, J y ∈ S → y ∉ NN p 1 W ∧ IsNotEigenvector p φ W y) :
    OrdOn p (latticePushforward p Q W hW J hJ) S i := by
  classical
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hloc : ∀ y : F, y ∈ W ∧ J y ∈ S → HasGrowthOrderAt p Q i W y := fun y hy =>
    hPP W y hW hy.1 (hgood y hy.1 hy.2).1 (hgood y hy.1 hy.2).2
  choose! n0 C0 hC0 using hloc
  set K0 : Set F := (W : Set F) ∩ J ⁻¹' S with hK0
  have hWc : IsClosed (W : Set F) := W.isClosed_of_isOpen hW
  have hK0c : IsCompact K0 := (hJ.preimage_isClosed_of_isClosed hWc hS).isCompact
  have hNNo : ∀ n, IsOpen (NN p n W) := fun n => by
    obtain ⟨K, hK1, hK2⟩ := exists_isOpen_subgroup_eq_levelSubgroup p hW hAb n
    rw [← hK1]; exact hK2
  have hcov : K0 ⊆ ⋃ y : K0, {x | (y : F)⁻¹ * x ∈ NN p (n0 y) W} := fun x hx =>
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, by
      show x⁻¹ * x ∈ NN p (n0 x) W
      rw [inv_mul_cancel]
      exact ⟨W.one_mem, fun lam hlam => by rw [isHom_map_one₂ p hlam, norm_zero]; positivity⟩⟩
  obtain ⟨t, ht⟩ := hK0c.elim_finite_subcover
    (fun y : K0 => {x | (y : F)⁻¹ * x ∈ NN p (n0 y) W})
    (fun y => (hNNo _).preimage (continuous_const.mul continuous_id)) hcov
  set Cs : ℝ := ∑ y ∈ t, max (C0 y) 0 with hCs
  have hCs0 : 0 ≤ Cs := Finset.sum_nonneg fun y _ => le_max_right _ _
  have hJi : ∀ j, IsHom p W (fun x => J x j) := fun j =>
    ⟨(continuous_apply j).comp_continuousOn hJ, fun x hx y hy => by
      show J (x * y) j = J x j + J y j
      rw [hhom x hx y hy]; rfl⟩
  refine ⟨Cs, max k (t.sup fun y => n0 y), fun n hn a ha f hf => ?_⟩
  obtain ⟨K, hK1, hKo⟩ := exists_isOpen_subgroup_eq_levelSubgroup p hW hAb n
  have hKW : ∀ κ ∈ K, κ ∈ W := fun κ hκ => by
    have : κ ∈ (K : Set F) := hκ
    rw [hK1] at this; exact this.1
  have hKsmall : ∀ κ ∈ K, ∀ j, ‖J κ j‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := fun κ hκ j => by
    have : κ ∈ (K : Set F) := hκ
    rw [hK1] at this; exact this.2 _ (hJi j)
  have hcellK : ∀ x ∈ W, ∀ κ ∈ K, (J (x * κ) ∈ cell p n a ↔ J x ∈ cell p n a) := by
    intro x hx κ hκ
    rw [hhom x hx κ (hKW κ hκ)]
    constructor
    · intro h j
      have h1 := h j
      rw [Pi.add_apply] at h1
      have : J x j - a j = (J x j + J κ j - a j) + -(J κ j) := by ring
      rw [this]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le h1 (by rw [norm_neg]; exact hKsmall κ hκ j))
    · intro h j
      have : J x j + J κ j - a j = (J x j - a j) + J κ j := by ring
      show ‖(J x + J κ) j - a j‖ ≤ _
      rw [Pi.add_apply, this]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h j) (hKsmall κ hκ j))
  rw [latticePushforward_apply]
  apply norm_mul_dist_le_of_coset_bound p Q K hKo (pullbackExtendZero p W hW J hJ f) _ _ _ _ (by positivity)
  · intro z hz f' hf'
    have hzW : z ∈ W := by
      by_contra hzW; rw [pullbackExtendZero_apply, if_neg hzW] at hz; exact hz rfl
    have hzc : J z ∈ cell p n a := by
      by_contra hzc
      rw [pullbackExtendZero_apply, if_pos hzW, (hf (J z)).2 hzc] at hz; exact hz rfl
    have hzS : J z ∈ S := hSk a ha (cell_subset_cell_of_le p (le_max_left _ _ |>.trans hn) a hzc)
    obtain ⟨y, hy, hyz⟩ := Set.mem_iUnion₂.mp (ht ⟨hzW, hzS⟩)
    have hle : n0 y ≤ n := (le_max_of_le_right
      (Finset.le_sup (f := fun y : K0 => n0 y) hy)).trans hn
    have hset : {x | z⁻¹ * x ∈ K} = {x | z⁻¹ * x ∈ NN p n W} := by
      ext x; show z⁻¹ * x ∈ (K : Set F) ↔ z⁻¹ * x ∈ NN p n W; rw [hK1]
    rw [hset] at hf'
    refine (hC0 y y.2 n hle z hyz f' hf').trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (le_max_left _ _).trans (Finset.single_le_sum (f := fun y : K0 => max (C0 (y : F)) 0)
      (fun y _ => le_max_right _ _) hy)
  · intro x κ hκ
    by_cases hx : x ∈ W
    · have hxk : x * κ ∈ W := W.mul_mem hx (hKW κ hκ)
      rw [pullbackExtendZero_apply, pullbackExtendZero_apply, if_pos hxk, if_pos hx]
      by_cases hc : J x ∈ cell p n a
      · rw [(hf _).1 ((hcellK x hx κ hκ).mpr hc), (hf _).1 hc]
      · rw [(hf _).2 (fun h => hc ((hcellK x hx κ hκ).mp h)), (hf _).2 hc]
    · have hxk : x * κ ∉ W := fun h => hx (by
        have := W.mul_mem h (W.inv_mem (hKW κ hκ)); simpa using this)
      rw [pullbackExtendZero_apply, pullbackExtendZero_apply, if_neg hxk, if_neg hx]
  · intro x
    rw [pullbackExtendZero_apply]
    split_ifs
    · by_cases hc : J x ∈ cell p n a
      · rw [(hf _).1 hc, norm_one]
      · rw [(hf _).2 hc, norm_zero]; exact zero_le_one
    · rw [norm_zero]; exact zero_le_one

end Group
end
end AbsoluteGrothendieck.ScaledProcyclicMoments.GrowthDescent
