import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.ClassNonvanishing.IndexPrimeStep
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.OneRelator.CorestrictionInvariance

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.UniformWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem cl_chain (hH2 : H2_Cut) (hOne : One_Cut p) {Φ : Type} [Group Φ] [TopologicalSpace Φ]
    [IsTopologicalGroup Φ] [CompactSpace Φ] [T2Space Φ] [TotallyDisconnectedSpace Φ]
    (R : Subgroup Φ) (U : ℕ → Subgroup Φ) (b : ℕ → Φ → ZMod p) (hP : ProP p Φ)
    (hF : IsFreeProP p (⊤ : Subgroup Φ)) (hT : IsCofinalOpenNormalTower R U) (hFam : Fam R U b) (hFix : Fix R U b) (j : ℕ)
    {B : Subgroup Φ} (hC : IndexPCharacterChain p (U j) ⊤ B) :
    U j ≤ B ∧ (¬ Ext R B (cor B (U j) (b j)) → ¬ Ext R ⊤ (cor ⊤ (U j) (b j))) := by
  induction hC with
  | refl h => exact ⟨h, id⟩
  | step B B' lam _ hs hk hle hmem ih =>
    obtain ⟨hZB, ih⟩ := ih
    have hZB' : U j ≤ B' := by
      intro y hy
      rw [hmem ⟨y, hZB hy⟩, hk ⟨y, hZB hy⟩ hy]
      simp
    exact ⟨hZB', fun h' => ih (cl_step p hH2 hOne R U b hP hF hT hFam hFix j B B' lam hZB hs hk hle
      hmem h')⟩

theorem cl_famTop {Φ : Type} [Group Φ] [TopologicalSpace Φ] [IsTopologicalGroup Φ] [CompactSpace Φ]
    (R : Subgroup Φ) (U : ℕ → Subgroup Φ) (b : ℕ → Φ → ZMod p) (hT : IsCofinalOpenNormalTower R U) (hFam : Fam R U b) :
    ∀ k : ℕ, ∀ r ∈ R, cor ⊤ (U k) (b k) r = b 0 r := by
  intro k r hr
  have := on_fam_cor hT hFam (B := ⊤) (j := 0) le_top k (Nat.zero_le k) r hr
  rw [this, cl_cor_tr hT.1 (hFam.1 0).2 (fun _ : Unit => (1 : Φ)) (fun _ => Subgroup.mem_top _)
    ⟨fun _ _ _ => rfl, fun q => ⟨(), ?_⟩⟩ hr]
  · simp
  · rw [← QuotientGroup.out_eq' q, cl_mk_eq]
    exact hT.2.2.1.ge (Subgroup.mem_top _)

theorem cl_cl : Cl_Cut p := by
  intro hH2 hOne Φ _ _ _ _ _ _ R U b hP hF hT hFam hFix hCh hex
  obtain ⟨i, hi⟩ := hex
  have h1 : ¬ Ext R (U i) (cor (U i) (U (i + 1)) (b (i + 1))) := fun h =>
    hi (cl_ext_congr (fun r hr => (hFam.2 i r hr).symm) h)
  have h2 := (cl_chain p hH2 hOne R U b hP hF hT hFam hFix (i + 1) (hCh i)).2 h1
  have h3 := hOne hH2 Φ R U b ⊤ (i + 1) hP hF hT hFam hFix le_top h2
  exact cl_one_congr p (fun r hr => cl_famTop p R U b hT hFam (i + 1) r hr) h3

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
