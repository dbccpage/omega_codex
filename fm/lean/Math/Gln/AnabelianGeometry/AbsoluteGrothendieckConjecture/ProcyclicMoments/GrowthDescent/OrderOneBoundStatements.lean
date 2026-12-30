import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.GrowthDescent.OrderOneVanishingShort
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.GrowthDescent.PushforwardGrowth

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.GrowthDescent
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.SecondMomentDistributions.LatticeOrbitSums Matrix
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def FreenessStep : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (V Vk : Subgroup F)
    (h : ℕ) (π : Fin h → F → ℤ_[p]) (Ω A : Matrix (Fin h) (Fin h) ℤ_[p])
    (l' : Fin h → Fin h → ℤ_[p]) (i₀ : Fin h) (k : ℕ) (z x g : F),
    IsOpen (V : Set F) → (∀ U : Subgroup F, IsOpen (U : Set F) → U ≤ V → HasAbelianisationCoordinates p U) →
    Chart p V h π → (Ω = 0 ∨ (3 ≤ h ∧ Ω.transpose = -Ω ∧ IsUnit Ω.det)) →
    (∀ c c' : Fin h → ℤ_[p], c ⬝ᵥ Ω.mulVec c' = 0 → ∀ n : ℕ, ∃ T : F → ZMod (p ^ n),
      IsLocallyConstant (fun y : V => T y) ∧ ∀ y ∈ V, ∀ y' ∈ V, T (y * y') = T y + T y' +
        PadicInt.toZModPow n ((∑ i, c i * π i y) * ∑ i, c' i * π i y')) →
    1 ≤ k → z ∈ V → IsUnit A.det →
    A i₀ ⬝ᵥ (fun i => π i z) = 1 → (∀ i, i ≠ i₀ → A i ⬝ᵥ (fun j => π j z) = 0) →
    (∀ i, i ≠ i₀ → l' i ⬝ᵥ (fun j => π j z) = 1 ∧ l' i ⬝ᵥ (Ω *ᵥ A i) = 0) →
    (∀ y, y ∈ Vk ↔ y ∈ V ∧ ∀ i, i ≠ i₀ → PadicInt.toZModPow k (A i ⬝ᵥ fun j => π j y) = 0) →
    x ∈ Vk → ‖A i₀ ⬝ᵥ (fun j => π j x) - 1‖ < 1 → g ∈ V →
    (∀ mu, IsHom p Vk mu → (p : ℤ_[p]) ∣ mu (g * x * g⁻¹) - mu x) → g ∈ Vk

section Group
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]

theorem ordOn_latticePushforward_of_hasGrowthOrderAt {Q : Dist p F} {i : ℕ} (W : Subgroup F)
    (hW : IsOpen (W : Set F)) (hAb : HasAbelianisationCoordinates p W) {h' : ℕ} (J : F → Lat p (Fin h'))
    (hJ : ContinuousOn J W) (hhom : ∀ x ∈ W, ∀ y ∈ W, J (x * y) = J x + J y)
    (S : Set (Lat p (Fin h'))) (hS : IsClosed S) (k : ℕ) (hSk : ∀ a ∈ S, cell p k a ⊆ S)
    (hloc : ∀ y : F, y ∈ W ∧ J y ∈ S → HasGrowthOrderAt p Q i W y) :
    OrdOn p (latticePushforward p Q W hW J hJ) S i := by
  classical
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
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

def LatticeOrderOneBound : Prop :=
  OrderOneCellMassBound p → ∀ (ι : Type) [Fintype ι] (μ : Dist p (Lat p ι)) (s : Lat p ι →ₗ[ℤ_[p]] ℤ_[p])
    (k j : ℕ), HasPadicIntFourier p μ → OrdOn p μ (FormCongruentOneSet p s k) j →
    ∀ x f, IsInd p f (FormCongruentOneSet p s k ∩ cell p 1 x) → ‖μ f‖ ≤ (p : ℝ) ^ (k + 2 * j)

def GroupOrbitBound : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (Q : Dist p F) (j : ℕ),
    (∀ V : Subgroup F, IsOpen (V : Set F) → HasAbelianisationCoordinates p V ∧ Heis p V ∧ HasCosetGrowthOrder p Q j V ∧ HasIntegralCharacterTransform p Q V) →
    (∀ g : F, Inv p Q fun x => g * x * g⁻¹) →
    ∀ (V : Subgroup F) (z : F), IsOpen (V : Set F) → z ∈ V → z ∉ NN p 1 V → ∀ k : ℕ, 1 ≤ k →
      ∃ (W : Subgroup F) (hW : IsOpen (W : Set F)) (h' : ℕ) (J : F → Lat p (Fin h'))
        (hJ : ContinuousOn J W) (s : Lat p (Fin h') →ₗ[ℤ_[p]] ℤ_[p]),
        (∀ x ∈ W, ∀ y ∈ W, J (x * y) = J x + J y) ∧
        ∀ B : ℝ, (∀ x g, IsInd p g (FormCongruentOneSet p s k ∩ cell p 1 x) → ‖latticePushforward p Q W hW J hJ g‖ ≤ B) →
          ∀ f, IsInd p f {x | z⁻¹ * x ∈ NN p k V} → ‖(V.index : ℂ_[p]) * Q f‖ ≤ B

theorem p1_of (hlatticeOrderOne : LatticeOrderOneBound p) (hgroupOrbitBound : GroupOrbitBound p) : P1_Cut p := by
  intro hO F _ _ _ _ _ _ Q j hV hconj V z hVo hz hprim k hk f hf
  obtain ⟨W, hW, h', J, hJ, s, hhom, hB⟩ := hgroupOrbitBound F Q j hV hconj V z hVo hz hprim k hk
  obtain ⟨hAbW, -, hBW, hIW⟩ := hV W hW
  apply hB _ _ f hf
  intro x g hg
  have hFTZ := pushD_hasPadicIntFourier p Q W hW J hJ hhom hIW
  have hOrd : OrdOn p (latticePushforward p Q W hW J hJ) Set.univ j := by
    refine ordOn_latticePushforward_of_hasGrowthOrderAt p W hW hAbW J hJ hhom Set.univ isClosed_univ 0
      (fun _ _ => Set.subset_univ _) (fun y hy => ?_)
    obtain ⟨c, hc⟩ := hBW
    refine ⟨0, (p : ℝ) ^ c, fun n _ z' hz' f' hf' => ?_⟩
    have hz'W : z' ∈ W := by
      have := W.mul_mem hy.1 hz'.1
      simpa using this
    refine (hc n z' hz'W f' hf').trans (le_of_eq ?_)
    rw [pow_add, mul_comm]
  have hOrdU : OrdOn p (latticePushforward p Q W hW J hJ) (FormCongruentOneSet p s k) j := by
    obtain ⟨C, n₁, hC⟩ := hOrd
    exact ⟨C, n₁, fun n hn a _ f' hf' => hC n hn a (Set.mem_univ a) f' hf'⟩
  exact hlatticeOrderOne hO (Fin h') _ s k j hFTZ hOrdU x g hg

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.GrowthDescent
