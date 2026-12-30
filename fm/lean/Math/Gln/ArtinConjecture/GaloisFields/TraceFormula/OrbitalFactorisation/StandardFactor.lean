import Gln.ArtinConjecture.GaloisFields.TraceFormula.OrbitalFactorisation.LocalIntegrals
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Matrix IsDedekindDomain
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.LocalOrbitalIntegrals
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicHeckeAnalysis.Fg ArtinGalois.AutomorphicHeckeAnalysis.SupportNonzeroScalar ArtinGalois.PW DworkFamily.St ArtinGalois.AW.Places ArtinGalois.AutomorphicHeckeAnalysis.L8
variable {k : Fld} [NumberField k] [IsCMField k]

def fstHom : RamanujanSelberg.Ad k →+ InfiniteAdeleRing k where
  toFun x := x.1
  map_zero' := rfl
  map_add' _ _ := rfl

def evHom (w : RamanujanSelberg.Pl k) : RamanujanSelberg.Ad k →+ w.adicCompletion k where
  toFun x := x.2 w
  map_zero' := rfl
  map_add' _ _ := rfl

theorem superdiagonalEntrySum_fst {N : ℕ} (x : QL.Tri N → RamanujanSelberg.Ad k) : (superdiagonalEntrySum x).1 = superdiagonalEntrySum fun a => (x a).1 :=
  (superdiagonalEntrySum_map fstHom x).symm

theorem superdiagonalEntrySum_snd {N : ℕ} (x : QL.Tri N → RamanujanSelberg.Ad k) (w : RamanujanSelberg.Pl k) : (superdiagonalEntrySum x).2 w = superdiagonalEntrySum fun a => (x a).2 w :=
  (superdiagonalEntrySum_map (evHom w) x).symm

theorem superdiagonalEntrySum_zero' {N : ℕ} {A : Type*} [AddCommMonoid A] : superdiagonalEntrySum (fun _ : QL.Tri N => (0 : A)) = 0 := by
  unfold superdiagonalEntrySum; simp

theorem superdiagonalEntrySum_int {N : ℕ} (w : RamanujanSelberg.Pl k) (y : QL.Tri N → w.adicCompletion k) (hy : ∀ a, ‖y a‖ ≤ 1) :
    ‖superdiagonalEntrySum y‖ ≤ 1 := by
  rw [int_iff]
  unfold superdiagonalEntrySum
  refine sum_mem fun i _ => sum_mem fun j _ => ?_
  split_ifs
  · exact (int_iff w _).mp (hy _)
  · exact zero_mem _

theorem standard_localFactor_eq_indicator (hS : IntegralSupportOfNeZero) (hC : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) {n : ℕ} (D : FiniteLocalData g n) (v : (places k).V)
    (hstd : StdAt g n D v) (h2 : ‖(2 : v.1.adicCompletion k)‖ = 1) (Sψ : Finset (RamanujanSelberg.Pl k))
    (hψ : ∀ x : RamanujanSelberg.Ad k, x.1 = 0 → (∀ w ∈ Sψ, x.2 w = 0) → (∀ w, ‖x.2 w‖ ≤ 1) → g.ψ x = 1)
    (hvS : v.1 ∉ Sψ ∧ conjOf v.1 ∉ Sψ)
    (x : QL.Tri (2 * n + 1) → RamanujanSelberg.Ad k) (hx : ∀ a, g.c (x a) = -x a) (hx1 : ∀ a, (x a).1 = 0)
    (hxw : ∀ a w, w ≠ v.1 → w ≠ conjOf v.1 → (x a).2 w = 0) :
    fv g n D v x = if ∀ a, IsIntegralAbovePlace v (x a) then 1 else 0 := by
  unfold fv
  by_cases hI : ∀ a, IsIntegralAbovePlace v (x a)
  · rw [if_pos hI, loc_one hC g D v hstd x hx fun a => (hI a).1, character_unipotentOfEntries]
    have hψ1 : g.ψ (superdiagonalEntrySum x) = 1 := by
      refine hψ _ ?_ ?_ ?_
      · rw [superdiagonalEntrySum_fst]; simp only [hx1]; exact superdiagonalEntrySum_zero'
      · intro w hw
        rw [superdiagonalEntrySum_snd]
        have hw1 : w ≠ v.1 := fun e => hvS.1 (e ▸ hw)
        have hw2 : w ≠ conjOf v.1 := fun e => hvS.2 (e ▸ hw)
        simp only [hxw _ w hw1 hw2]; exact superdiagonalEntrySum_zero'
      · intro w
        rw [superdiagonalEntrySum_snd]
        refine superdiagonalEntrySum_int w _ fun a => ?_
        by_cases hw1 : w = v.1
        · subst hw1; exact (hI a).1
        · by_cases hw2 : w = conjOf v.1
          · subst hw2; exact (hI a).2
          · rw [hxw a w hw1 hw2, norm_zero]; exact zero_le_one
    rw [hψ1]; simp
  · rw [if_neg hI]
    simp only [not_forall] at hI
    obtain ⟨a, ha⟩ := hI
    have hn : ¬ ‖(x a).2 v.1‖ ≤ 1 := fun h' => ha ⟨h', by rw [anti_norm hC g _ (hx a)]; exact h'⟩
    rw [loc_zero hS hC g D v hstd h2 x hx a hn, zero_mul]

theorem c_at (hC : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) (w w' : RamanujanSelberg.Pl k) (t : w.adicCompletion k) (h : w' ≠ conjOf w) :
    (g.c (singleTerm₂ w t)).2 w' = 0 := by
  rw [tau_spec hC g, singleAdele_snd_of_ne, map_zero]
  intro e; apply h; rw [← e, conjOf_conjOf₃ hC g]

theorem localIntegral_standard_eq_indicator (hS : IntegralSupportOfNeZero) (hC : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) {n : ℕ} (D : FiniteLocalData g n) (v : (places k).V)
    (hstd : StdAt g n D v) (h2 : ‖(2 : v.1.adicCompletion k)‖ = 1) (Sψ : Finset (RamanujanSelberg.Pl k))
    (hψ : ∀ x : RamanujanSelberg.Ad k, x.1 = 0 → (∀ w ∈ Sψ, x.2 w = 0) → (∀ w, ‖x.2 w‖ ≤ 1) → g.ψ x = 1)
    (hvS : v.1 ∉ Sψ ∧ conjOf v.1 ∉ Sψ) :
    LocalComponentIntegral g (QL.Tri (2 * n + 1)) v (fv g n D v) =
      LocalComponentIntegral g (QL.Tri (2 * n + 1)) v (fun x => if ∀ a, IsIntegralAbovePlace v (x a) then 1 else 0) := by
  unfold LocalComponentIntegral
  by_cases h : (places k).split v
  · rw [dif_pos h, dif_pos h]
    have hw : (g.Qs v h).w = v.1 := (g.hs v h).1
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    refine standard_localFactor_eq_indicator hS hC g D v hstd h2 Sψ hψ hvS _ (fun a => ?_) (fun a => ?_) (fun a w h1 h2' => ?_)
    · rw [map_sub, cc hC g, neg_sub]
    · rw [fst_sub', singleAdele_fst, inf_zero hC g _ (singleAdele_fst _ _), sub_zero]
    · rw [snd_sub']
      show (singleTerm₂ (g.Qs v h).w (y a)).2 w - (g.c (singleTerm₂ (g.Qs v h).w (y a))).2 w = 0
      rw [singleAdele_snd_of_ne _ (by rw [hw]; exact h1), c_at hC g _ _ _ (by rw [hw]; exact h2'), sub_zero]
  · rw [dif_neg h, dif_neg h]
    have hw : (g.Qi v h).w = v.1 := (g.hi v h).1
    have hcj : conjOf v.1 = v.1 := by by_contra hne; exact h hne
    have hcl := (conjLoc hC k g).2.2.2.1 v h
    refine integral_congr_ae (ae_of_all _ fun b => ?_)
    dsimp only
    refine standard_localFactor_eq_indicator hS hC g D v hstd h2 Sψ hψ hvS _ (fun a => ?_) (fun a => singleAdele_fst _ _) (fun a w h1 _ => ?_)
    · refine ad_ext ?_ ?_
      · rw [inf_zero hC g _ (singleAdele_fst _ _)]; show (0 : InfiniteAdeleRing k) = -0; rw [neg_zero]
      · apply RestrictedProduct.ext; intro w'
        show (g.c (singleTerm₂ (g.Qi v h).w _)).2 w' = -((singleTerm₂ (g.Qi v h).w _).2 w')
        by_cases hw' : w' = (g.Qi v h).w
        · subst hw'
          rw [hcl, singleAdele_snd_self, map_mul]
          have hδ : (g.Qi v h).σ (g.Qi v h).δv = -(g.Qi v h).δv := by
            unfold QL.δv; rw [(g.Qi v h).ext, g.G.δσ, map_neg]
          have hf : (g.Qi v h).σ ((g.Qi v h).e.f (b a)) = (g.Qi v h).e.f (b a) :=
            ((g.Qi v h).fix _).mpr ⟨b a, rfl⟩
          rw [hδ, hf, neg_mul]
        · have hne : w' ≠ conjOf (g.Qi v h).w := by rw [hw, hcj, ← hw]; exact hw'
          rw [c_at hC g _ _ _ hne, singleAdele_snd_of_ne _ hw', neg_zero]
    · exact singleAdele_snd_of_ne _ (by rw [hw]; exact h1)

end ArtinGaloisProofs.LocalOrbitalIntegrals
