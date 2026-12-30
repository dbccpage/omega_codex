import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.OneRelator.Characters
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.IndexPInduction.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.PowerAutomorphism.FreeSystemExtension

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem on_gen {Φ' : Type} [Group Φ'] [TopologicalSpace Φ'] [IsTopologicalGroup Φ'] [CompactSpace Φ']
    [T2Space Φ'] [TotallyDisconnectedSpace Φ'] (hP : ProP p Φ') {d : ℕ} {x : Fin d → (⊤ : Subgroup Φ')}
    (hx : FreeSys p ⊤ d x) (W : Subgroup Φ') (hW : IsOpen (W : Set Φ')) (hxW : ∀ i, (x i : Φ') ∈ W) :
    W = ⊤ := by
  refine AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.IndexPInduction.openSubgroupIndexPInduction_holds (p := p) Φ' hP (fun U => (∀ i, (x i : Φ') ∈ U) → U = ⊤) (fun _ => rfl)
    ?_ W hW hxW
  rintro U U' _ hU ⟨hle, ch, hlc, hsur, hker⟩ hx'
  obtain rfl : U = ⊤ := hU fun i => hle (hx' i)
  have h := (hx (Multiplicative (ZMod p)) (isPGroup_multiplicative_zmod₅ p) fun _ => 1).unique (y₁ := ch) (y₂ := 1)
    ⟨hlc, fun i => (hker (x i)).1 (hx' i)⟩ ⟨IsLocallyConstant.const 1, fun _ => rfl⟩
  refine top_le_iff.1 fun z hz => (hker ⟨z, hz⟩).2 ?_
  rw [h]
  rfl

theorem on_sep {Φ : Type} [Group Φ] [TopologicalSpace Φ] [IsTopologicalGroup Φ] [CompactSpace Φ]
    [TotallyDisconnectedSpace Φ] (H : Subgroup Φ) (hH : IsClosed (H : Set Φ)) {b : Φ} (hb : b ∉ H) :
    ∃ W : Subgroup Φ, IsOpen (W : Set Φ) ∧ H ≤ W ∧ b ∉ W := by
  have hU : IsOpen ((fun w => b * w) ⁻¹' (H : Set Φ)ᶜ) :=
    hH.isOpen_compl.preimage (continuous_const.mul continuous_id)
  obtain ⟨N, hNo, hNn, hNU⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.PowerAutomorphism.exists_open_normal_subset_of_mem_nhds _ (hU.mem_nhds (x := 1) (by simpa using hb))
  refine ⟨H ⊔ N, Subgroup.isOpen_mono le_sup_right hNo, le_sup_left, fun h => ?_⟩
  have h' : b ∈ ((H ⊔ N : Subgroup Φ) : Set Φ) := h
  rw [Subgroup.mul_normal] at h'
  obtain ⟨y, hy, n, hn, e⟩ := h'
  apply hNU (N.inv_mem hn)
  show b * n⁻¹ ∈ H
  rw [← e]
  simpa using hy

theorem on_cof {Φ Φ' : Type} [Group Φ] [TopologicalSpace Φ] [IsTopologicalGroup Φ] [CompactSpace Φ]
    [T2Space Φ] [TotallyDisconnectedSpace Φ] [Group Φ'] [TopologicalSpace Φ'] [IsTopologicalGroup Φ']
    [CompactSpace Φ'] (R : Subgroup Φ) (U : ℕ → Subgroup Φ) (hT : IsCofinalOpenNormalTower R U) (θ : Φ' →* Φ)
    (hθ : Continuous θ) (O : Subgroup Φ') (hO : IsOpen (O : Set Φ')) (hRO : R.comap θ ≤ O) (j : ℕ) :
    ∃ k, j ≤ k ∧ (U k).comap θ ≤ O := by
  have hanti : Antitone U := antitone_nat_of_succ_le fun i => (hT.2.2.2.1 i).2.2.1
  have hcl : ∀ i, IsClosed (θ ⁻¹' (U i : Set Φ)) := fun i =>
    (Subgroup.isClosed_of_isOpen _ (hT.2.2.2.1 i).2.1).preimage hθ
  obtain ⟨i, hi⟩ := CompatibilityTheory.exists_subset_nhds_of_isCompact' (V := fun i : ℕ => θ ⁻¹' (U i : Set Φ))
    (fun i i' => ⟨max i i', fun _ h => hanti (le_max_left i i') h,
      fun _ h => hanti (le_max_right i i') h⟩)
    (fun i => (hcl i).isCompact) hcl (U := (O : Set Φ')) (fun z hz => by
      refine hO.mem_nhds (hRO ?_)
      by_contra hn
      obtain ⟨W, hWo, hRW, hW⟩ := on_sep R hT.2.1 (b := θ z) hn
      obtain ⟨i, hi⟩ := hT.2.2.2.2 W hWo hRW
      exact hW (hi (Set.mem_iInter.1 hz i)))
  exact ⟨max j i, le_max_left j i, fun z hz => hi (hanti (le_max_right j i) hz)⟩

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
