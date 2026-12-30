import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CrystallineBound.IntegralCocycles
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.AbstractCount.PadicRankBound
set_option autoImplicit false
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Data ArtinGalois.B8 ArtinGalois.BImp ArtinGalois.BNodes
noncomputable section

set_option maxHeartbeats 800000 in
theorem ArtinGalois.Sel.crisBound_holds : ArtinGalois.Sel.CrisBound := by
  intro p _ δ F E r₀ P b κ hAt fdE L hδ hom sm hb hκ cris ht
  have : FiniteDimensional ℚ F := hAt.1
  have := fdE
  obtain ⟨j, hj⟩ := (PadicHodge.trans p).ex P hAt.2.1 hAt.2.2
  obtain ⟨K, fdK, eK⟩ := (PadicHodge.trans p).fixed (PadicHodge.localGaloisComap j F P) (LarsenPink.isOpen_localGaloisSubgroup hj F)
  obtain ⟨Pm, Q, c, iP, PQ, fCR, rCR⟩ := ArtinGaloisProofs.CrystallineCocycleBound.setup F E r₀ P b κ hAt fdE L hb hκ cris ht j hj K fdK eK
  letI : Algebra (OE E) E := (LocalLiftingRing.A.oe E).toAlgebra
  have : IsFractionRing (OE E) E := LocalLiftingRing.A.frac E
  have : IsPrincipalIdealRing (OE E) := ArtinGaloisProofs.B3abs.isPrincipalIdealRing_OE E fdE
  let S : Set (G → Matrix (Fin p) (Fin p) (OE E)) :=
    {y | ∃ z, ArtinGalois.Sel.IsContinuousIntegralCocycle E δ r₀ (loc F P) z ∧ ArtinGalois.Sel.IsCrystallineCocycle E r₀ F P z ∧ y = ArtinGalois.Sel.cut (loc F P) z} ∪
    {y | ∃ x, y = ArtinGalois.Sel.cut (loc F P) (fun g => ArtinGalois.Sel.aO E δ r₀ g x - x)}
  have hmemH : ∀ h : K.fixingSubgroup, PadicHodge.res j h ∈ loc F P := fun h => by
    have : (h : PadicHodge.Γ p) ∈ PadicHodge.localGaloisComap j F P := eK ▸ h.2
    exact this
  have hW : ∀ y ∈ S, (fun h : K.fixingSubgroup => (y (PadicHodge.res j h)).map (algebraMap (OE E) E)) ∈
      PerfectRingCohomology.CrystallineLiftingDimension.CR K.fixingSubgroup (ArtinGaloisProofs.CrystallineCocycleBound.rT E j r₀ b κ) Pm := by
    rintro y (⟨z, -, hc, rfl⟩ | ⟨x, rfl⟩)
    · have := ArtinGaloisProofs.CrystallineCocycleBound.crys_mem F E r₀ P b κ hκ cris ht j hj K fdK eK iP PQ z hc
      convert this using 2 with h
      simp only [ArtinGalois.Sel.cut, if_pos (hmemH h)]
      rfl
    · have := ArtinGaloisProofs.CrystallineCocycleBound.conj_coboundary_mem_crystalline iP (x.map (toE E))
      convert this using 2 with h
      simp only [ArtinGalois.Sel.cut, if_pos (hmemH h)]
      rw [← ArtinGaloisProofs.CrystallineCocycleBound.cob_eq E δ j r₀ b κ h (hδ _ (hmemH h)) x]
      rfl
  have hsupp : ∀ y ∈ S, ∀ g, (∀ h : K.fixingSubgroup, PadicHodge.res j h ≠ g) → y g = 0 := by
    rintro y (⟨z, -, -, rfl⟩ | ⟨x, rfl⟩) g hg
    all_goals
      simp only [ArtinGalois.Sel.cut]
      rw [if_neg]
      intro hgl
      obtain ⟨h0, rfl⟩ : g ∈ (PadicHodge.res j).range := by rw [(PadicHodge.trans p).range P j hj]; exact hgl.1
      exact hg ⟨h0, by rw [eK]; exact hgl⟩ rfl
  obtain ⟨d, w, hd, hw, hS⟩ := ArtinGaloisProofs.CrystallineCocycleBound.lat (O := OE E) (E := E) (fun h : K.fixingSubgroup => PadicHodge.res j h) S
    (PerfectRingCohomology.CrystallineLiftingDimension.CR K.fixingSubgroup (ArtinGaloisProofs.CrystallineCocycleBound.rT E j r₀ b κ) Pm) hW hsupp
  have hQ : ∀ y ∈ Submodule.span (OE E) S, ArtinGaloisProofs.CrystallineCocycleBound.IsCutIntegralCocycle E δ r₀ (loc F P) y := fun y hy => by
    refine Submodule.span_induction (fun y hy => ?_) (ArtinGaloisProofs.CrystallineCocycleBound.QQ_zero_cochain E δ r₀ _)
      (fun _ _ _ _ h1 h2 => ArtinGaloisProofs.CrystallineCocycleBound.isCutIntegralCocycle_add E δ r₀ _ h1 h2) (fun c _ _ h => ArtinGaloisProofs.CrystallineCocycleBound.isCutIntegralCocycle_smul E δ r₀ _ c h) hy
    rcases hy with ⟨z, hz, -, rfl⟩ | ⟨x, rfl⟩
    · exact ArtinGaloisProofs.CrystallineCocycleBound.QQ_cut_of_isContinuousIntegralCocycle E δ r₀ _ hz
    · exact ArtinGaloisProofs.CrystallineCocycleBound.QQ_cut_coboundary E δ r₀ _ hδ hom sm x
  exact ⟨d, w, hd.trans rCR, fun i => hQ _ (hw i), fun x => hS (Or.inr ⟨x, rfl⟩),
    fun z hz hc => hS (Or.inl ⟨z, hz, hc, rfl⟩)⟩
