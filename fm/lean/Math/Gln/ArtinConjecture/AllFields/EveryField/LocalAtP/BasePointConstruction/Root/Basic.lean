import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Induction.ThirdDefs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Points.Solution
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Root.BasicCocycle
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Root.Unramified
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Root.BasicSeparation
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls}

theorem isPl_rootPt (s : Seeds D) (l : D.IsLevel A.set s.S)
    (h : ∀ v : D.K.Prime, v.place ∈ A.set → s.γ (frob v) ≠ 0 ∧ s.γ' (frob v) ≠ 0 ∧ s.γ₁ (frob v) ≠ 0) (a n : ℕ) :
    IsPlainSolution (disc n) D.F (RootPowerSeriesRing O n) s.S (rootPt O s l h a n) := by
  have H := (exists_cocycle_conj_local_eq (O := O) s l h).choose_spec.choose_spec.choose_spec
  unfold rootPt
  refine isPl_mkPt s.S _ _ _ _ 0 (fun x => chi_one s a n _ x) (root_e1 s _ (fun k₁ k₂ => (H k₁ k₂).1) a n _)
    (fun x _ mg _ mh => chi_mul s a n _ x mg mh) (fun x _ mg => chi_anti s a n _ x mg)
    (rootE_mul_cocycle s _ (fun k₁ k₂ => (H k₁ k₂).2.1) a n _) (root_cont s _ (fun k₁ k₂ => (H k₁ k₂).2.2.1) a n _)
    (isCont_rootChi s a n _) (root_tors s a n _) (root_unr' s _ (fun k₁ k₂ => (H k₁ k₂).2.2.2.1) (fun k₁ k₂ => (H k₁ k₂).2.2.2.2.1) a n _) ?_ ?_
    (root_comm s _ a n _ ?_ ?_ 0) (root_sep s a n _) ?_
  · intro v _ g x y hxy
    exact mkR_root_offDiag_eq s _ a n _ hxy (mem_inf_subgroups g.1) _ _ ((H _ _).2.2.2.2.2.1 v g) ((H _ _).2.2.2.2.2.2.1 v g)
  · intro v x
    have hM := ((exists_M (O := O) s h a n).choose_spec (RootBound₂ O s h a n) (M0_le_rootBound s h a n) v).choose_spec
    simp only [rootChi]
    rw [hM.2.2 x]
    simp only [map_add, map_one, map_sum, map_mul, map_pow, map_sub]
    rfl
  · intro k₁ k₂ w' hw hn
    obtain ⟨c, hc⟩ := (H k₁ k₂).2.2.2.2.2.2.2.1 w' hw hn
    exact ⟨algebraMap _ _ c, fun g => by rw [hc g, map_mul]⟩
  · intro k₁ k₂ w' hw hn
    obtain ⟨c, hc⟩ := (H k₁ k₂).2.2.2.2.2.2.2.2.1 w' hw hn
    exact ⟨algebraMap _ _ c, fun g => by rw [hc g, map_mul]⟩
  · intro v hv
    have hM := ((exists_M (O := O) s h a n).choose_spec (RootBound₂ O s h a n) (M0_le_rootBound s h a n) v).choose_spec
    have e : rootCharts O s h a n v = 0 := hM.2.1 hv
    show (fun i => (MvPowerSeries.C (rootCharts O s h a n v i) : RootPowerSeriesRing O n)) = 0
    funext i
    simp [e]

end ArtinAllFieldsProofs.GrowthAtP
