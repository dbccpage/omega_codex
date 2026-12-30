import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part03
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.ConfigurationSpaces.BraidPart03

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.T
open Filter Topology Set Classical

variable {I : Type} {n : ℕ}

def RankedPathClassPerm (I : Type) (u : PermutationsOfStrands n) : Equiv.Perm ((I ≃ Fin (n + 1)) × PathGroupoidUniversalGroup (PlaneConfiguration I)) where
  toFun w := (w.1.trans u, RankChangeClass w.1 (w.1.trans u) * w.2)
  invFun w := (w.1.trans u.symm, (RankChangeClass (w.1.trans u.symm) w.1)⁻¹ * w.2)
  left_inv w := by simp [Equiv.trans_assoc]
  right_inv w := by simp [Equiv.trans_assoc]

theorem rankedPathClassPerm_mul (convex_holds : Cvx) (v u : PermutationsOfStrands n) (h : Red v u) :
    RankedPathClassPerm I (v * u) = RankedPathClassPerm I v * RankedPathClassPerm I u := by
  refine Equiv.ext fun w => Prod.ext rfl ?_
  change RankChangeClass w.1 ((w.1.trans u).trans v) * w.2 =
    RankChangeClass (w.1.trans u) ((w.1.trans u).trans v) * (RankChangeClass w.1 (w.1.trans u) * w.2)
  rw [← mul_assoc, rankChangeClass_mul convex_holds _ _ _ fun i j l r => h _ _ l r]

theorem rk_trans_mo (e : I ≃ Fin (n + 1)) (a b : PlaneConfiguration I) : (rk e a).trans (mo e a b) = rk e b := by
  ext i; simp [mo]

def BraidBasePath (e : I ≃ Fin (n + 1)) (a : PlaneConfiguration I) : PathGroupoidUniversalGroup (PlaneConfiguration I) := SegmentClass (RankedConfiguration (rk e a) (rk e a)) a

theorem braid_action_rank_basePath (braidFirstLemma : BraidGroupFact2) (hRk : BraidGroupFact1) (convex_holds : Cvx) (ini_holds : Ini) (hHol : Hol)
    (ρ : Br n →* Equiv.Perm ((I ≃ Fin (n + 1)) × PathGroupoidUniversalGroup (PlaneConfiguration I))) (hρ : ∀ u, ρ (pos n u) = RankedPathClassPerm I u)
    (e : I ≃ Fin (n + 1)) {a b : PlaneConfiguration I} (γ : Path a b) :
    ρ (br e (discretePathClass γ)) (rk e a, (BraidBasePath e a)⁻¹) = (rk e b, (BraidBasePath e b)⁻¹ * discretePathClass γ) := by
  obtain ⟨⟨ψ, hψ⟩, h2⟩ := hHol _ _ _ (braidFirstLemma I n e).1 a b γ
  obtain ⟨κ, k0, k1, hκ⟩ := ini_holds _ a b γ
  have lc : IsLocallyConstant fun s => (ρ (ψ s))⁻¹ (rk e (γ s), (BraidBasePath e (γ s))⁻¹ * κ s) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t
    filter_upwards [hψ t, (hκ t).2 _ (orderedRegion_mem_nhds (hRk I _ e (γ t)).1)] with s hs ⟨δ, hδ, es⟩
    have hd : ∀ r, (δ r).1 ∈ OrderedRegion (rk e (γ t)) fun i j => ((γ t).1 i).re < ((γ t).1 j).re :=
      fun r => hδ (mem_range_self r)
    have l := segmentClass_mul_rankChangeClass convex_holds (hRk I _ e (γ t)).1 (hRk I _ e (γ s)).1 (δ.target ▸ hd 1)
    rw [hs, map_mul, mul_inv_rev, Equiv.Perm.mul_apply, braidOfConfPair, hρ]
    congr 1
    rw [Equiv.Perm.inv_eq_iff_eq]
    change _ = (_, _)
    simp only [rk_trans_mo]
    rw [es, discretePathClass_eq_segmentClass convex_holds δ hd, eq_inv_mul_of_mul_eq l]
    simp only [BraidBasePath, mul_assoc, mul_inv_cancel_left]
  have := lc.apply_eq_of_preconnectedSpace 0 1
  simp only [γ.source, γ.target, k0, k1, mul_one] at this
  rw [br, h2 ψ hψ, map_mul, map_inv, Equiv.Perm.mul_apply, this]
  simp

theorem segmentClass_mem_and_braid_eq_pos (braidSecondLemma : BrS) (hRk : BraidGroupFact1) (e : I ≃ Fin (n + 1)) {o o' : I ≃ Fin (n + 1)}
    {R : I → I → Prop} {x y : PlaneConfiguration I} (hx : x.1 ∈ OrderedRegion o R) (hy : y.1 ∈ OrderedRegion o R)
    (rx : IsRk x o) (ry : IsRk y o') :
    SegmentClass x y ∈ DiscretePathClasses x y ∧ br e (SegmentClass x y) = pos n (o.symm.trans o') := by
  obtain ⟨γ, hγ, eq⟩ := exists_path_orderedRegion_segmentClass hx hy
  refine ⟨⟨γ, eq⟩, ?_⟩
  rw [← eq, braidSecondLemma I n e x y γ, braidOfConfPair, mo, ← (hRk I _ e x).2 o rx, ← (hRk I _ e y).2 o' ry]
  intro s i j l r
  have := hγ s i j ((rx i j).2 l)
  by_cases c : R i j
  · exact (((lx_lt_iff_re_lt_or_im_lt _ _).1 (this.1 c)).resolve_left (r ▸ lt_irrefl _)).2
  · exact this.2 c

theorem positiveBraid_symm_trans_eq_one (hPos : Pos) (o : I ≃ Fin (n + 1)) : pos n (o.symm.trans o) = 1 := by
  have h := (hPos n).1.2 1 1 fun _ _ _ r => r
  rw [one_mul] at h
  rw [Equiv.symm_trans_self]
  exact mul_eq_left.1 h.symm

theorem exists_pathClass_braid_eq (braidSecondLemma : BrS) (hPos : Pos) (braidPermutation₂ : BraidPermutationStatement) (hRk : BraidGroupFact1) (e : I ≃ Fin (n + 1))
    (g : Br n) : ∀ o o' : I ≃ Fin (n + 1), o.trans (braidPermutation n g) = o' →
      ∃ x ∈ DiscretePathClasses (RankedConfiguration o o) (RankedConfiguration o' o'), br e x = g := by
  let S : Subgroup (Br n) :=
    { carrier := {g | ∀ o o' : I ≃ Fin (n + 1), o.trans (braidPermutation n g) = o' →
        ∃ x ∈ DiscretePathClasses (RankedConfiguration o o) (RankedConfiguration o' o'), br e x = g}
      one_mem' := fun o o' h => by
        have : o = o' := by rw [← h, map_one]; rfl
        subst this
        exact ⟨1, ⟨Path.refl _, discretePathClass_refl _⟩, map_one _⟩
      mul_mem' := fun {g h} hg hh o o' k => by
        obtain ⟨x, hx, ex⟩ := hh o _ rfl
        obtain ⟨y, hy, ey⟩ := hg (o.trans (braidPermutation n h)) o' (by rw [← k, map_mul]; rfl)
        exact ⟨y * x, mul_mem_discretePathClasses hy hx, by rw [map_mul, ex, ey]⟩
      inv_mem' := fun {g} hg o o' k => by
        obtain ⟨x, hx, ex⟩ := hg o' o (by rw [← k, map_inv]; ext i; simp)
        exact ⟨x⁻¹, inv_mem_discretePathClasses hx, by rw [map_inv, ex]⟩ }
  refine PresentedGroup.generated_by _ S (fun j o o' k => ?_) g
  obtain ⟨a1, a2⟩ := segmentClass_mem_and_braid_eq_pos braidSecondLemma hRk e (rankedConfiguration_mem_orderedRegion_false o o) (rankedConfiguration_mem_orderedRegion_false o o') (isRank_rankedConfiguration _ _) (isRank_rankedConfiguration _ _)
  obtain ⟨b1, b2⟩ := segmentClass_mem_and_braid_eq_pos braidSecondLemma hRk e (rankedConfiguration_mem_orderedRegion_true o' o) (rankedConfiguration_mem_orderedRegion_true o' o') (isRank_rankedConfiguration _ _)
    (isRank_rankedConfiguration _ _)
  refine ⟨_, mul_mem_discretePathClasses b1 a1, ?_⟩
  rw [map_mul, a2, b2, positiveBraid_symm_trans_eq_one hPos, one_mul, ← (hPos n).1.1 j, ← k, braidPermutation₂ n j]
  congr 1
  ext i; simp

theorem braid_discrete_of (braidFirstLemma : BraidGroupFact2) (braidSecondLemma : BrS) (hPosU : PosU) (hPos : Pos) (braidPermutation₂ : BraidPermutationStatement) (hRk : BraidGroupFact1) (convex_holds : Cvx) (ini_holds : Ini) (hHol : Hol) (hUBas : UBas) :
    BraidGroupFact3 := by
  intro I n e a b
  refine ⟨fun g hg => (braidFirstLemma I n e).2 a b g hg, ?_, fun g hg => ?_⟩
  · obtain ⟨ρ, hρ⟩ := hPosU n _ (RankedPathClassPerm I) (rankedPathClassPerm_mul convex_holds)
    rintro _ ⟨γ, rfl⟩ _ ⟨δ, rfl⟩ h
    have h1 := braid_action_rank_basePath braidFirstLemma hRk convex_holds ini_holds hHol ρ hρ e γ
    rw [h, braid_action_rank_basePath braidFirstLemma hRk convex_holds ini_holds hHol ρ hρ e δ] at h1
    exact (mul_left_cancel (Prod.ext_iff.1 h1).2).symm
  · have hg' : braidPermutation n g = mo e a b := hg
    obtain ⟨x, hx, ex⟩ := exists_pathClass_braid_eq braidSecondLemma hPos braidPermutation₂ hRk e g (rk e a) (rk e b) (hg' ▸ rk_trans_mo e a b)
    have t := fun c => segmentClass_mem_and_braid_eq_pos braidSecondLemma hRk e (rankedConfiguration_mem_orderedRegion_true (rk e c) (rk e c)) (mem_orderedRegion_of_isRank (hRk I _ e c).1)
      (isRank_rankedConfiguration _ _) (hRk I _ e c).1
    refine ⟨_, mul_mem_discretePathClasses (mul_mem_discretePathClasses (t b).1 hx) (inv_mem_discretePathClasses (t a).1), ?_⟩
    rw [map_mul, map_mul, map_inv, (t a).2, (t b).2, positiveBraid_symm_trans_eq_one hPos, positiveBraid_symm_trans_eq_one hPos, ex]
    simp

end PadicSections.GrothendieckTeichmullerTheory.T
