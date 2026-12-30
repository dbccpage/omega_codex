import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ArtinGlobalization.VirtualDifferences
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_glob
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E
open LocalCorrespondence (lf WD)
open DworkFamily.St (Fld AbsGaloisRat)

theorem artin_add (hR : ArtinGalois.FamilyRanksAndTraces.Ranks) {F : Fld} [NumberField F] {m m' : ℕ} {ρ : AbsGaloisRat → GL (Fin m) ℂ}
    {ρ' : AbsGaloisRat → GL (Fin m') ℂ} {A A' η : Fam F} (hA : OfArtin F ρ A) (hA' : OfArtin F ρ' A') (hη : Add A A' η) :
    OfArtin F (blkRep ρ ρ') η := by
  have hn := (hR.2.1 F A A' η).2 hη
  obtain ⟨hA1, hA2, hA3, hA4⟩ := hA
  obtain ⟨hB1, hB2, hB3, hB4⟩ := hA'
  obtain ⟨h1, h2, h3⟩ := hη
  refine ⟨?_, fun v i hi => ⟨?_, fun w g hg => ?_⟩, fun w hw c j hc hjc hjw => ?_, fun w hw => ?_⟩
  · rw [hn, hA1, hB1]
  · exact ArtinGaloisProofs.CyclicStepCharacters.sum_N (h1 v) fun b => by cases b; exacts [(hB2 v i hi).1, (hA2 v i hi).1]
  · rw [sum_tr_bool hR (h1 v)]
    show (A.fin v).tr w + (A'.fin v).tr w = (M (ρ g).val (ρ' g).val).trace
    rw [M_trace, (hA2 v i hi).2 w g hg, (hB2 v i hi).2 w g hg]
  · rw [h2 w hw, hA3 w hw c j hc hjc hjw, hB3 w hw c j hc hjc hjw, ← Multiset.map_add]
    show _ = (M (ρ c).val (ρ' c).val).charpoly.roots.map _
    rw [M_roots]
  · rw [h3 w hw, hA4 w hw, hB4 w hw, Multiset.replicate_add]

theorem good_congr {F : Fld} [NumberField F] {v : RamanujanSelberg.Pl F} {t t' : (lf v).W → ℂ} (h : Good v t) (e : t = t') :
    Good v t' := e ▸ h

theorem good_add (hR : ArtinGalois.FamilyRanksAndTraces.Ranks) {F : Fld} [NumberField F] (hAdd : ∀ φ ψ : Fam F, ∃ η, Add φ ψ η) {v : RamanujanSelberg.Pl F}
    {t t' : (lf v).W → ℂ} (h : Good v t) (h' : Good v t') : Good v (t + t') := by
  obtain ⟨m1, m1', ρ1, ρ1', A1, A1', a1, a1', b1, b1', e1⟩ := h
  obtain ⟨m2, m2', ρ2, ρ2', A2, A2', a2, a2', b2, b2', e2⟩ := h'
  obtain ⟨η, hη⟩ := hAdd A1 A2
  obtain ⟨η', hη'⟩ := hAdd A1' A2'
  refine ⟨_, _, blkRep ρ1 ρ2, blkRep ρ1' ρ2', η, η', artinRep_blkRep a1 a2, artinRep_blkRep a1' a2', artin_add hR b1 b2 hη,
    artin_add hR b1' b2' hη', ?_⟩
  rw [sum_tr_bool hR (hη.1 v), sum_tr_bool hR (hη'.1 v)]
  funext w
  have x1 := congrFun e1 w
  have x2 := congrFun e2 w
  simp only [Pi.add_apply] at x1 x2 ⊢
  show _ = (A1.fin v).tr w + (A2.fin v).tr w
  show _ + ((A1'.fin v).tr w + (A2'.fin v).tr w) = _
  linear_combination x1 + x2

theorem good_zsmul (hR : ArtinGalois.FamilyRanksAndTraces.Ranks) {F : Fld} [NumberField F] (hAdd : ∀ φ ψ : Fam F, ∃ η, Add φ ψ η)
    {v : RamanujanSelberg.Pl F} {t : (lf v).W → ℂ} (h : Good v t) (z : ℤ) : Good v (fun w => (z : ℂ) * t w) := by
  induction z using Int.induction_on with
  | zero => exact good_congr (good_zero v) (by funext w; simp)
  | succ k ih => exact good_congr (good_add hR hAdd ih h) (by funext w; simp only [Pi.add_apply]; push_cast; ring)
  | pred k ih => exact good_congr (good_add hR hAdd ih (good_neg h)) (by funext w; simp only [Pi.add_apply, Pi.neg_apply]; push_cast; ring)

theorem good_sum (hR : ArtinGalois.FamilyRanksAndTraces.Ranks) {F : Fld} [NumberField F] (hAdd : ∀ φ ψ : Fam F, ∃ η, Add φ ψ η)
    {v : RamanujanSelberg.Pl F} : ∀ {k : ℕ} (c : Fin k → ℤ) (t : Fin k → (lf v).W → ℂ), (∀ i, Good v (t i)) →
      Good v (fun w => ∑ i, (c i : ℂ) * t i w)
  | 0, c, t, _ => good_congr (good_zero v) (by funext w; simp)
  | k + 1, c, t, h => good_congr (good_add hR hAdd (good_zsmul hR hAdd (h 0) (c 0))
      (good_sum hR hAdd (fun i => c i.succ) (fun i => t i.succ) fun i => h i.succ))
      (by funext w; simp only [Pi.add_apply]; rw [Fin.sum_univ_succ])

theorem tr_eq_det {n : ℕ} (hn : n = 1) (X : Matrix (Fin n) (Fin n) ℂ) : X.trace = X.det := by
  subst hn
  simp [Matrix.trace, Matrix.det_unique]

end ArtinGaloisProofs.e_glob
