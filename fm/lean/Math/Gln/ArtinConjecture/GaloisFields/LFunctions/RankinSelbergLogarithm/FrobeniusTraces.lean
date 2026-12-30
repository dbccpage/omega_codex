import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergLogarithm.SingleFormParameter
set_option autoImplicit false
noncomputable section
open Matrix Module LocalCorrespondence LocalCorrespondence.LF NumberField

namespace ArtinGaloisProofs.i2

theorem local_main' {x : LocalCorrespondence.LF} {n m m' l : ℕ} {V : WD x n} {G : WD x m} {G' : WD x m'} {T : WD x l}
    (h : m = m') (hV : V.Unr) (hG : G.Unr) (hsV : ArtinGalois.Par.SmallF V) (hsG : ArtinGalois.Par.SmallF G)
    (hd : (h ▸ G : WD x m').IsDual G') (ht : V.IsTensorProductWD G' T) (Φ : x.W) (hΦ : deg Φ = -1)
    (Pf Pg : ℕ → ℂ) (hPf : ∀ k, Pf k = (V.ρ Φ ^ k).trace) (hPg : ∀ k, Pg k = (G.ρ Φ ^ k).trace)
    (z : ℂ) (hz : 0 < z.re) :
    Summable (fun k : ℕ+ => Pf k / (Real.sqrt ((k : ℕ) * (x.q : ℝ) ^ (k : ℕ)) : ℂ) *
        (starRingEnd ℂ) (Pg k / (Real.sqrt ((k : ℕ) * (x.q : ℝ) ^ (k : ℕ)) : ℂ)) * (((x.q ^ (k : ℕ) : ℕ) : ℂ)) ^ (-z)) ∧
    Complex.exp (∑' k : ℕ+, Pf k / (Real.sqrt ((k : ℕ) * (x.q : ℝ) ^ (k : ℕ)) : ℂ) *
        (starRingEnd ℂ) (Pg k / (Real.sqrt ((k : ℕ) * (x.q : ℝ) ^ (k : ℕ)) : ℂ)) * (((x.q ^ (k : ℕ) : ℕ) : ℂ)) ^ (-z)) *
      T.WeilDeligneLFactorInv Φ (1 + z) = 1 := by
  subst h
  exact local_main hV hG hsV hsG hd ht Φ hΦ Pf Pg hPf hPg z hz

set_option maxHeartbeats 800000 in
theorem form_data (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) (hNP : ArtinGalois.BaseChangeIntermediate.NearPar) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec}
    (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] (f : RamanujanSelberg.Form k) (hf : ArtinGalois.Aut.Sph f.φ)
    (φ : ArtinGalois.Par.Fam k) (hφ : ArtinGalois.Par.OfForm r f φ) (w : RamanujanSelberg.Pl k) (hw : ArtinGalois.Aut.Unr w f.φ)
    (Φ0 : (lf w).W) (hΦ0 : deg Φ0 = -1) :
    (φ.fin w).Unr ∧ ArtinGalois.Par.SmallF (φ.fin w) ∧
      ∀ m : ℕ, ((ArtinGalois.PW.roots f w).map (· ^ m)).sum = ((φ.fin w).ρ Φ0 ^ m).trace := by
  obtain ⟨-, h2, h3, -⟩ := hNP a ε r hL k f φ hφ
  have hU : (φ.fin w).Unr := (h3 w).2 hw
  have hS : ArtinGalois.Par.Small φ :=
    hT.small a ε r hL k (ArtinGalois.Par.single f) φ ⟨fun _ => rfl, fun _ => hf⟩ (ofSum_single hφ)
  refine ⟨hU, hS.1 w, fun m => ?_⟩
  obtain ⟨b, d, hb⟩ := exists_eigenbasis_of_isSemisimple _ ((φ.fin w).ss Φ0)
  by_cases hs : ∃ a, RamanujanSelberg.Sat w f.φ a
  · have hr : ArtinGalois.PW.roots f w = hs.choose := by unfold ArtinGalois.PW.roots; rw [dif_pos hs]
    have hc := (h2 w _ hs.choose_spec).2 Φ0 hΦ0
    rw [hr, ← hc, sum_pow_roots _ b d hb]
  · obtain ⟨hn, hpar⟩ := (hT.compF a ε r hL k f hf).2.2 φ hφ
    have hex : ∃ (V : LocalCorrespondence.WD (LocalCorrespondence.lf w) f.n) (Φ : (LocalCorrespondence.lf w).W), LocalCorrespondence.LF.deg Φ = -1 ∧
        (∃ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r ∧ ArtinGalois.Aut.HasFiniteLocalParameter r w f.φ V) ∧
        ∀ x ∈ V.inertiaInvariantsKerMonodromy, (V.ρ Φ).mulVecLin x ∈ V.inertiaInvariantsKerMonodromy := by
      obtain ⟨V, hV⟩ := exists_cast hn (φ.fin w)
      exact ⟨V, Φ0, hΦ0, ⟨a, ε, r, hL, (hpar w V).2 hV⟩, fun y hy => ArtinGaloisProofs.SmallParameterLocalFactorBounds.mulVec_mem_invN V Φ0 y hy⟩
    have hr : ArtinGalois.PW.roots f w = (LinearMap.charpoly ((hex.choose.ρ hex.choose_spec.choose).mulVecLin.restrict
        hex.choose_spec.choose_spec.2.2)).roots := by
      unfold ArtinGalois.PW.roots; rw [dif_neg hs, dif_pos hex]
    obtain ⟨hdeg, ⟨a', ε', r', hL', σ, hloc, hiso⟩, -⟩ := hex.choose_spec.choose_spec
    have hrec : ∀ a ε r a' ε' r', LocalCorrespondence.IsLocalLanglandsData a ε r → LocalCorrespondence.IsLocalLanglandsData a' ε' r' → ∀ x n σ, (r x n σ).Iso (r' x n σ) := by
      exact hT.llc.2.2.2.2.2.1
    have hi : (r (LocalCorrespondence.lf w) f.n σ).Iso (r' (LocalCorrespondence.lf w) f.n σ) := hrec a ε r a' ε' r' hL hL' (LocalCorrespondence.lf w) f.n σ
    have hP : ArtinGalois.Aut.HasFiniteLocalParameter r w f.φ hex.choose := ⟨σ, hloc, iso_trans' hi hiso⟩
    rw [hr, roots_restrict hn _ (φ.fin w) ((hpar w _).1 hP) hU Φ0 _ hΦ0 hdeg, sum_pow_roots _ b d hb]

end ArtinGaloisProofs.i2
