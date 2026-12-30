import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.OneRelator.CorestrictionInvariance
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.OneRelator.ClassFromInvariantHom
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.OneRelator.DualPoints
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.OneRelator.Frattini
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.FreeCover.FreeLift

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.DualityKoszulLatticeNorm
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem on_one : One_Cut p := by
  intro hH2 Φ _ _ _ _ _ _ R U b B j hP hFr hT hFam hFix hjB hnE
  have hUo : ∀ i, IsOpen (U i : Set Φ) := fun i => (hT.2.2.2.1 i).2.1
  have hRn : R.Normal := hT.1
  have hRc : IsClosed (R : Set Φ) := hT.2.1
  have hRU : ∀ i, R ≤ U i := fun i => (hT.2.2.2.1 i).2.2.2
  have hRB : R ≤ B := (hRU j).trans hjB
  have hBo : IsOpen (B : Set Φ) := Subgroup.isOpen_mono hjB (hUo j)
  obtain ⟨h, a, ha⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.schreierFreeProP_holds p Φ hP hFr B hBo
  obtain ⟨d, y, ψ, hyB, hψV, hψy, hV1⟩ := on_dual p R B (on_V_fin p R B ⟨h, a, ha⟩)
  obtain ⟨Φ', _, _, _, _, _, _, x, hPx, hx⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.ProPCompletion₂.freeProPGroupExists_holds p d
  obtain ⟨θ, hθc, hθx⟩ := exists_continuous_hom_lift_of_freeSystem p x hx Φ hP y
  have hθB : ∀ z, θ z ∈ B := by
    have hW := on_gen p hPx hx (B.comap θ) (hBo.preimage hθc) (fun i => by
      rw [Subgroup.mem_comap, hθx]; exact hyB i)
    intro z
    have hz : z ∈ B.comap θ := hW ▸ Subgroup.mem_top z
    exact hz
  have hon : ∀ w ∈ B, ∃ z, w * (θ z)⁻¹ ∈ R := by
    refine frattini_argument_of_characters p hP R B hRn hRc θ hθc fun f hf hf0 => hV1 f hf fun i => ?_
    rw [← hθx]; exact hf0 _
  have hfinU : Finite (B ⧸ (U j).subgroupOf B) := on_fin_sub (hUo j) B
  set β₀ : Φ → ZMod p := cor B (U j) (b j) with hβ₀
  have hInv : Inv R B β₀ := on_cor_inv hRn (hFam.1 j)
  have hR'n : (R.comap θ).Normal := Subgroup.Normal.comap hRn θ
  have hR'c : IsClosed ((R.comap θ : Subgroup Φ') : Set Φ') := hRc.preimage hθc
  have hex : ∃ r ∈ R.comap θ, β₀ (θ r) ≠ 0 := by
    by_contra hno
    push Not at hno
    apply hnE
    refine hH2 Φ Φ' (ZMod p) R B θ β₀ hRn hRc hRB hθc hθB hon hInv ⟨fun _ => 0, ⟨continuousOn_const,
      fun _ _ _ _ => by simp⟩, fun r hr => (hno r hr).symm⟩
  obtain ⟨r, hr, hne⟩ := hex
  obtain ⟨ε₁, ε₂, h1, h2⟩ := freeSystemCharactersExist_holds p Φ' d x hPx hx
  have hε : ∀ i, ∀ r ∈ R.comap θ, ε₁ i r = 0 := by
    intro i r hr
    have hψθ : ε₁ i = fun z => ψ i (θ z) := by
      refine funext fun z => locallyConstant_character_ext_of_free p hx (ε₁ i) (fun z => ψ i (θ z))
        ((h1 i).1.comp_continuous continuous_subtype_val) ?_ (fun g _ g' _ => (h1 i).2.1 g g') ?_ ?_ z
        (Subgroup.mem_top z)
      · exact (((on_mem_V p).1 (hψV i)).2.2.1.comp_continuous (hθc.subtype_mk hθB)).comp_continuous
          continuous_subtype_val
      · intro g _ g' _
        rw [map_mul]
        exact ((on_mem_V p).1 (hψV i)).1 _ (hθB g) _ (hθB g')
      · intro k
        rw [(h1 i).2.2 k, hθx, hψy]
    rw [hψθ]
    exact ((on_mem_V p).1 (hψV i)).2.1 _ hr
  have hL : ∀ (O : Subgroup Φ') [O.Normal], IsOpen (O : Set Φ') → R.comap θ ≤ O →
      HasPoincareDualityClassAtLevel p (R.comap θ) (fun z => β₀ (θ z)) O := by
    intro O _ hO hRO
    obtain ⟨k, hjk, hkO⟩ := on_cof R U hT θ hθc O hO hRO j
    have hVn : ((U k).comap θ).Normal := Subgroup.Normal.comap (hT.2.2.2.1 k).1 θ
    have hVo : IsOpen (((U k).comap θ : Subgroup Φ') : Set Φ') := (hUo k).preimage hθc
    have hVf : Finite (Φ' ⧸ (U k).comap θ) := Subgroup.quotient_finite_of_isOpen _ hVo
    refine on_level_mono p _ _ O hkO _ (on_level p (R.comap θ) ((U k).comap θ) hR'n
      (Subgroup.comap_mono (hRU k)) hVo (fun z => b k (θ z)) _ ?_ ?_ ?_ ?_)
    · intro r hr r' hr'
      simp only [map_mul]
      exact (hFam.1 k).1.2 _ hr _ hr'
    · intro v hv r hr
      simp only [map_mul, map_inv]
      exact (hFam.1 k).2 _ hv _ hr
    · intro g
      obtain ⟨χ, hχ, hχe⟩ := hFix k (θ g)
      refine ⟨fun z => χ (θ z), hχ.1.comp hθc.continuousOn (fun z hz => hz), ?_, ?_⟩
      · intro a ha a' ha'
        simp only [map_mul]
        exact hχ.2 _ ha _ ha'
      · intro r hr
        simp only [map_mul, map_inv]
        exact hχe _ hr
    · intro r hr
      rw [← on_cor_pull hRn (hRU k) θ hθB hon (fun u hu r hr => (hFam.1 k).2 u hu r hr) hr]
      exact on_fam_cor hT hFam hjB k hjk _ hr
  exact ⟨Φ', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    d, x, θ, r, hPx, hx, hθc, hθB, hon, hr, hne,
    (finiteLevelPoincareDuality_holds₂ p Φ' d x (R.comap θ) (fun z => β₀ (θ z)) ε₁ ε₂ hPx hx hR'n hR'c h1 hε h2 hL r hr hne).1,
    hL⟩

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
