import Gln.ArtinConjecture.GaloisFields.Families.HidaSeparation.OccurrenceInDegree
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilies.Recognition
import Gln.ArtinConjecture.GaloisFields.Families.FamilyBaseChange.LevelIndependence
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise TensorProduct
noncomputable section
open ArtinGalois.Fam ArtinGalois.Fam.HidaExistenceSeparation ArtinGalois.Fam.PointSeparation
open DworkFamily.St (Ql)
set_option maxHeartbeats 800000

theorem ArtinGalois.Fam.PointSeparation.approximantUniqueInFibre_holds : ArtinGalois.Fam.PointSeparation.ApproximantUniqueInFibre := by
  unfold ArtinGalois.Fam.PointSeparation.ApproximantUniqueInFibre
  intro _ hH h13 _ _ B D c 𝔊 φ0 𝓕 b Z hZ Zn hC1 χ y Fs hA _ s hsep v hv
  have hS : WeightRingProperties := hH.2.2.1
  have hU : Up := hH.1
  obtain ⟨H, C, rfl, hC0, -⟩ := hU.spec B D c 𝔊 𝓕.ok.1 𝓕.can
  obtain ⟨f0, hf0, hf0u⟩ := (hS B D c).2.2.2.2.2.1 b
  have hfin : IsOfFinOrder χ.μ := hA.2.2.1
  obtain ⟨f, hfe, hlim⟩ := hA.2.2.2.2.1
  obtain ⟨d, hd⟩ := hC1
  by_contra hbad
  have hbad' := (Ultrafilter.eventually_not (f := Filter.hyperfilter ℕ)).2 hbad
  let Bad : ∀ n, ((Zn n).Z →+* Ql B.p) → Prop := fun n z =>
    z.comp (algebraMap (WeightIwasawaAlgebra D b.c') (Zn n).Z) = y.comp Z.bB ∧ z ((Zn n).ρ (prT D c n s)) = v n ∧
      ∃ yn, FormLiesOnHidaFamily (Zn n) (y.comp Z.bB) χ (Fs n) yn ∧ z ≠ yn.comp (algebraMap (Zn n).Z (Zn n).bar)
  have hbad2 : ∀ᶠ n in NatHyperfilter₂, ∃ z, Bad n z := by
    filter_upwards [hbad'] with n hn
    push Not at hn
    obtain ⟨z, h1, h2, yn, h3, h4⟩ := hn
    exact ⟨z, h1, h2, yn, h3, h4⟩
  let g : ∀ n, AbstractLevelHeckeAlgebra D c n →+* Ql B.p := fun n =>
    if h : ∃ z, Bad n z then (Classical.choose h).comp (Zn n).ρ else f n
  have hkey : ∀ᶠ n in NatHyperfilter₂, ∃ z, Bad n z ∧ g n = z.comp (Zn n).ρ := by
    filter_upwards [hbad2] with n hn
    exact ⟨Classical.choose hn, Classical.choose_spec hn, by simp only [g, dif_pos hn]⟩
  have hg_base : ∀ᶠ n in NatHyperfilter₂, (g n).comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n)) =
      (f n).comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n)) := by
    filter_upwards [hkey, hd, hfe] with n hk hHn hF
    obtain ⟨z, ⟨h1, -, yn, h3, -⟩, hg⟩ := hk
    have hf' : f n = yn.comp (Zn n).bT := ArtinGaloisProofs.FamilyLevelIndependence.eigensystem_unique_of_isForm hS hF.1 hF.2 h3.2
    rw [hg, hf']
    refine RingHom.ext fun a => ?_
    simp only [RingHom.comp_apply, Over.bT]
    rw [hHn.1.2.2.1 f0 hf0 a]
    have e1 := RingHom.congr_fun h1 (f0 (liftLevelToIwasawa D c a))
    have e2 := RingHom.congr_fun h3.1 (f0 (liftLevelToIwasawa D c a))
    simp only [RingHom.comp_apply, Over.bB] at e1 e2
    rw [e1, ← e2]
  have hg_ev : ∀ᶠ n in NatHyperfilter₂, EvS χ n ((g n).comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n))) ∧
      C.OccursInDegree D.β ((g n).comp (prT D c n)) := by
    filter_upwards [hkey, hd, hfe, hg_base] with n hk hHn hF hb
    obtain ⟨z, -, hg⟩ := hk
    refine ⟨?_, ?_⟩
    · rw [hb]; exact hF.2.1
    · rw [hg]; exact ArtinGaloisProofs.OccurrencePointExtension₂.occurs_of_hidaFamily_ring_point C hC0 hU.occurringPointsClosed₂ hU.f64 f0 hf0 (Zn n) hHn.1 z
  obtain ⟨y', hy'⟩ := h13 B D c H C hC0 χ g hfin hg_ev
  have hY' : y' = y.comp (Z.bT.comp 𝓕.π) := by
    apply hsep y'
    · show C.OccursInDegree D.β y'
      refine ArtinGaloisProofs.F8F_rec.occ_of_mem_closure C hU.occurringPointsClosed₂ hC0 D.β y'
        (κ := {n // C.OccursInDegree D.β ((g n).comp (prT D c n))}) (fun _ => Ql B.p)
        (fun a => (g a.1).comp (prT D c a.1)) (fun a => a.2) fun t ht => ?_
      refine tendsto_nhds_unique (hy' t) ?_
      refine Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [hg_ev] with n hn
      exact (ht ⟨n, hn.2⟩).symm
    · intro f1 hf1 u z0 hu
      have hfOneEqZeroth : f1 = f0 := hf0u f1 hf1
      subst hfOneEqZeroth
      refine (tendsto_nhds_unique (hy' (levelwiseAlgebraMap D c u)) ((hlim (levelwiseAlgebraMap D c u)).congr' ?_)).trans ?_
      · filter_upwards [hg_base] with n hn
        exact (RingHom.congr_fun hn (u n)).symm
      · show y (Z.bT (𝓕.π (levelwiseAlgebraMap D c u))) = _
        rw [𝓕.compat u z0 hu]
        show y (algebraMap Z.Z Z.bar (Z.ρ (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.A z0))) =
          y (algebraMap Z.Z Z.bar (algebraMap (WeightIwasawaAlgebra D b.c') Z.Z (f1 z0)))
        rw [hZ.1 f1 hf1 z0]
    · refine tendsto_nhds_unique (hy' s) (hv.congr' ?_)
      filter_upwards [hkey] with n hk
      obtain ⟨z, ⟨-, h2, -⟩, hg⟩ := hk
      show v n = g n (s n)
      rw [hg]
      exact h2.symm
  have hGood : C.Good (y.comp (Z.bT.comp 𝓕.π)) := hA.2.1
  have hOver : LiesOverCharacter χ (y.comp (Z.bT.comp 𝓕.π)) :=
    ⟨y.comp (Z.bT.comp (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.A)), hA.2.2.2.1, fun u x hu => by
      show y (Z.bT (𝓕.π (levelwiseAlgebraMap D c u))) = y (Z.bT (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.A x))
      rw [𝓕.compat u x hu]⟩
  have h73 := hU.f73 B D c H C hC0 χ _ hfin hOver (ArtinGaloisProofs.AnchorFamilyExistence.occurs_of_good hGood)
  have hfev : ∀ᶠ n in NatHyperfilter₂, EvS χ n ((f n).comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n))) ∧
      C.OccursInDegree D.β ((f n).comp (prT D c n)) := by
    filter_upwards [hfe] with n hn
    exact ⟨hn.2.1, (hC0.form n χ (Fs n) (f n) _ hfin hn.1 (ArtinGaloisProofs.F8F_rec.sph_of_form hn.1) hn.2 rfl).2.1⟩
  have hlim' : IsLim (y.comp (Z.bT.comp 𝓕.π)) g := by rw [← hY']; exact hy'
  have heq := h73.1 hGood.2.1.1 g f hg_ev hfev hlim' hlim
  obtain ⟨n, hn, hk, hF⟩ := (heq.and (hkey.and hfe)).exists
  obtain ⟨z, ⟨h1, -, yn, h3, h4⟩, hg⟩ := hk
  have hf' : f n = yn.comp (Zn n).bT := ArtinGaloisProofs.FamilyLevelIndependence.eigensystem_unique_of_isForm hS hF.1 hF.2 h3.2
  apply h4
  refine ArtinGaloisProofs.OccurrencePointExtension₂.pt_ext (Zn n) z _ ?_ ?_
  · rw [h1]
    exact h3.1.symm
  · rw [← hg, hn, hf']
    rfl
