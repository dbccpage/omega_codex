import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CentralCharacterLaws.SplitPlaceProduct
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section

theorem ArtinGalois.AutomorphicHeckeAnalysis.Cen2.globLaw_holds : ArtinGalois.AutomorphicHeckeAnalysis.Cen2.GlobLaw := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Cen2.GlobLaw
  intro _hT hMS k _ _ hBF Tw n e t f hN hmem ω hCC g z
  obtain ⟨g0, h0⟩ := Function.ne_iff.1 f.cusp.ne
  have hωe : ω = ⇑(ArtinGaloisProofs.CentralCharacterTotallyReal.om f.cusp h0) := funext fun z => by
    show ω z = f.φ (RamanujanSelberg.blockScalarDiagonal f.n z * g0) / f.φ g0
    rw [hCC z g0, mul_div_cancel_right₀ _ h0]
  subst hωe
  have hcont : Continuous (ArtinGaloisProofs.CentralCharacterTotallyReal.om f.cusp h0) := by
    show Continuous fun z : (RamanujanSelberg.Ad k)ˣ => f.φ (RamanujanSelberg.blockScalarDiagonal f.n z * g0) / f.φ g0
    exact (f.cusp.cont.comp ((ArtinGaloisProofs.F8B_cen.continuous_scalarGL (n := f.n)).mul continuous_const)).div_const _
  have hSs : ∀ w ∈ Tw.S, ArtinGalois.PW.conjOf w ≠ w := by
    intro w hw
    have hc : UnitaryTraceFormula.IsConjugatePlace w (ArtinGalois.PW.conjOf w) := by
      rw [ArtinGaloisProofs.g1true.conjOf_eq]
      exact ArtinGaloisProofs.g1true.isConjugatePlace_cv w
    rcases Finset.mem_union.1 hw with h | h
    · exact (Tw.splitD w h).1 _ hc
    · exact (Tw.splitF w h).1 _ hc
  have hunr : ∀ w, w ∉ Tw.S → ∀ x : (w.adicCompletion k)ˣ, Valued.v (x : w.adicCompletion k) = 1 →
      ArtinGaloisProofs.CentralCharacterTotallyReal.om f.cusp h0 (ArtinGaloisProofs.F8B_cen.loc w x) = 1 := by
    intro w hw x hx
    rw [ArtinGaloisProofs.CentralCharacterTotallyReal.centralCharacter_loc_eq_satake_prod_zpow f.cusp h0 (hmem.2.2.1 ⟨w, hw⟩) x 0 (hx.trans WithZero.exp_zero.symm), neg_zero,
      zpow_zero]
  have hin : ∀ w, w ∉ Tw.S → ArtinGalois.PW.conjOf w = w → ∀ x : (w.adicCompletion k)ˣ,
      ArtinGaloisProofs.CentralCharacterTotallyReal.om f.cusp h0 (ArtinGaloisProofs.F8B_cen.loc w x) = 1 := by
    intro w hw hs x
    have hsh := hMS k Tw n e hBF hN t ⟨f, hmem⟩ w hw
    obtain ⟨l, hl⟩ := hsh.2.2 hs
    have hsat : ArtinGalois.PW.satAt Tw t w = t ⟨w, hw⟩ := by
      unfold ArtinGalois.PW.satAt
      rw [dif_pos hw]
    have hlj : ∀ j, l j ≠ 0 := by
      intro j hj
      have hm : l j ∈ ArtinGalois.PW.satAt Tw t w := by
        rw [hl]
        exact Multiset.mem_add.2 (Or.inr (Multiset.mem_sum.2 ⟨j, Finset.mem_univ _, by simp⟩))
      have := hsh.1 _ hm
      rw [hj, norm_zero] at this
      exact zero_ne_one this
    have hprod : (t ⟨w, hw⟩).prod = 1 := by
      rw [← hsat, hl, Multiset.prod_add, Multiset.prod_singleton, one_mul, Multiset.prod_sum]
      refine Finset.prod_eq_one fun j _ => ?_
      rw [Multiset.insert_eq_cons, Multiset.prod_cons, Multiset.prod_singleton, mul_inv_cancel₀ (hlj j)]
    have hne : Valued.v (x : w.adicCompletion k) ≠ 0 := (Valuation.ne_zero_iff _).2 x.ne_zero
    rw [ArtinGaloisProofs.CentralCharacterTotallyReal.centralCharacter_loc_eq_satake_prod_zpow f.cusp h0 (hmem.2.2.1 ⟨w, hw⟩) x _ (WithZero.exp_log hne).symm, hprod, one_zpow]
  have hnorm : ∀ y : (RamanujanSelberg.Ad k)ˣ, ArtinGaloisProofs.CentralCharacterTotallyReal.om f.cusp h0 (y * Units.map g.c.toMonoidHom y) = 1 := by
    intro y
    have := ArtinGaloisProofs.CentralCharacterTotallyReal.cenfNorm ArtinGalois.BaseChangeLemmaOfInputs.tConj_holds k g.c g.hc f hmem.1.2.2 y g0
    show f.φ (RamanujanSelberg.blockScalarDiagonal f.n (y * Units.map g.c.toMonoidHom y) * g0) / f.φ g0 = 1
    rw [this, div_self h0]
  exact ArtinGaloisProofs.GlobalCentralLaw.law _ hcont g.c g.hc Tw.S hSs hunr hin hnorm z
