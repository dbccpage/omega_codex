import Gln.ArtinConjecture.GaloisFields.Families.HidaNeighbourhood.Statements
import Gln.ArtinConjecture.GaloisFields.Families.HidaNeighbourhood.SimpleRootLimit
import Gln.ArtinConjecture.GaloisFields.Families.HidaUniqueness.AgreementAtLevel
import Gln.ArtinConjecture.GaloisFields.Families.GoodLocus.FiniteOrderCharacters
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false
open Filter Topology Polynomial
open scoped Classical
noncomputable section
open ArtinGalois.Fam
open DworkFamily.St (Ql)

theorem ArtinGalois.Fam.NearbyPoints.nearEx_holds : ArtinGalois.Fam.NearbyPoints.NearEx := by
  unfold ArtinGalois.Fam.NearbyPoints.NearEx
  intro _ hH hL _ _ B D c 𝔊 φ0 𝓕 b Z hZ Zn hC1 s P hPol χ' y' Fs' hA hder hsep
  obtain ⟨hUp, -, hS, -, -, hR, -⟩ := hH
  obtain ⟨H, C, hGC, hC0, -⟩ := hUp.spec B D c 𝔊 𝓕.ok.1 𝓕.can
  subst hGC
  obtain ⟨f, hf, -⟩ := (hS B D c).2.2.2.2.2.1 b
  obtain ⟨d, hd⟩ := hC1
  obtain ⟨-, hgood, hfin, hEv, ⟨g, hg, hglim⟩, -⟩ := id hA
  have hc : ∀ i, Tendsto (fun n => (y'.comp Z.bB) ((minpoly (WeightIwasawaAlgebra D b.c') ((Zn n).ρ (prT D c n s))).coeff i)) NatHyperfilter₂
      (𝓝 ((y'.comp Z.bB) (P.coeff i))) := fun i => ArtinGaloisProofs.F11_one.tendsto_approximable_point_of_ultralimit hS hZ hA (hPol.2.2.1 i)
  have hdeg : ∀ᶠ n in NatHyperfilter₂, (minpoly (WeightIwasawaAlgebra D b.c') ((Zn n).ρ (prT D c n s))).natDegree = P.natDegree :=
    hPol.2.2.2.mono fun n h => h.1.trans h.2.symm
  have hr : (P.map (y'.comp Z.bB)).IsRoot (y' (Z.bT (𝓕.π s))) := by
    have h := congrArg y' hPol.2.1
    rw [map_zero, hom_eval₂] at h
    rwa [IsRoot, eval_map]
  have hr' : ¬ (derivative (P.map (y'.comp Z.bB))).IsRoot (y' (Z.bT (𝓕.π s))) := by
    rw [derivative_map, IsRoot, eval_map, ← hom_eval₂]
    exact hder
  obtain ⟨β, hβ, hβl⟩ := ArtinGaloisProofs.NearbyRootPoints.roots_near Zn s P (y'.comp Z.bB) _ hPol.1 hc hdeg hr hr'
  have hpt : ∀ᶠ n in NatHyperfilter₂, ∃ w : (Zn n).bar →+* Ql B.p, w.comp (Zn n).bB = y'.comp Z.bB ∧
      w ((Zn n).bT (prT D c n s)) = β n := by
    filter_upwards [hβ, hPol.2.2.2] with n h1 h2
    exact ArtinGaloisProofs.NearbyRootPoints.pt_of_root hR (Zn n) (y'.comp Z.bB) (prT D c n s) h2.1 (β n) h1
  let yn : ∀ n, (Zn n).bar →+* Ql B.p := fun n =>
    if h : ∃ w : (Zn n).bar →+* Ql B.p, w.comp (Zn n).bB = y'.comp Z.bB ∧ w ((Zn n).bT (prT D c n s)) = β n
    then h.choose else (ArtinGaloisProofs.F11_one.bar_pt (Zn n) (y'.comp Z.bB)).choose
  have hyn : ∀ᶠ n in NatHyperfilter₂, (yn n).comp (Zn n).bB = y'.comp Z.bB ∧ yn n ((Zn n).bT (prT D c n s)) = β n := by
    filter_upwards [hpt] with n h
    simp only [yn, dif_pos h]
    exact h.choose_spec
  let fn : ∀ n, AbstractLevelHeckeAlgebra D c n →+* Ql B.p := fun n => (yn n).comp (Zn n).bT
  have hSeq : ∀ᶠ n in NatHyperfilter₂, ∀ a : LevelWeightDiamondAlgebra D c n, fn n (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) a) =
      g n (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) a) := by
    filter_upwards [hyn, hd, hg] with n h1 h2 h3
    intro a
    have hlev := ArtinGaloisProofs.f7_74.level_of_evS h2.1.1 h3.2.1
    have e1 := (((hS B D c).2.2.1 χ').2 n hlev).2 _ _ hEv h3.2.1 a
    have e2 := h2.1.2.2.1 f hf a
    have e3 := hZ.1 f hf (liftLevelToIwasawa D c a)
    have e4 := congrArg (fun φ => φ (f (liftLevelToIwasawa D c a))) h1.1
    simp only [RingHom.comp_apply] at e1 e4
    rw [e1]
    show yn n (algebraMap (Zn n).Z (Zn n).bar ((Zn n).ρ (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) a))) =
      y' (algebraMap Z.Z Z.bar (Z.ρ (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.A (liftLevelToIwasawa D c a))))
    rw [e2, e3]
    exact e4
  have hfev : ∀ᶠ n in NatHyperfilter₂, EvS χ' n ((fn n).comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n))) ∧
      C.OccursInDegree D.β ((fn n).comp (prT D c n)) := by
    filter_upwards [hSeq, hg, hd] with n h1 h2 h3
    refine ⟨?_, ArtinGaloisProofs.PointUniqueness.occurs_of_hidaFamily_point C hC0 hUp.occurringPointsClosed₂ hUp.f64 f hf (Zn n) h3.1 (yn n)⟩
    have e : (fn n).comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n)) = (g n).comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n)) :=
      RingHom.ext h1
    rw [e]
    exact h2.2.1
  obtain ⟨Y, hY⟩ := hL B D c H C hC0 χ' fn hfin hfev
  have hYocc : C.OccursInDegree D.β Y := by
    refine ArtinGaloisProofs.F8F_rec.occ_of_mem_closure C hUp.occurringPointsClosed₂ hC0 D.β Y (κ := {n // C.OccursInDegree D.β ((fn n).comp (prT D c n))})
      (fun _ => Ql B.p) (fun a => (fn a.1).comp (prT D c a.1)) (fun a => a.2) fun t ht => ?_
    refine tendsto_nhds_unique (hY t) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hfev] with n hn
    exact (ht ⟨n, hn.2⟩).symm
  have hYs : Y s = y' (Z.bT (𝓕.π s)) := by
    refine tendsto_nhds_unique (hY s) (hβl.congr' ?_)
    filter_upwards [hyn] with n h
    exact h.2.symm
  have hYB : ∀ f', b.IsTo f' → ∀ u z, IsLimS D c u z → Y (levelwiseAlgebraMap D c u) = y' (Z.bB (f' z)) := by
    intro f' hf' u z hu
    have e1 : Y (levelwiseAlgebraMap D c u) = (y'.comp (Z.bT.comp 𝓕.π)) (levelwiseAlgebraMap D c u) := by
      refine tendsto_nhds_unique (hY (levelwiseAlgebraMap D c u)) ((hglim (levelwiseAlgebraMap D c u)).congr' ?_)
      filter_upwards [hSeq] with n h
      exact (h (u n)).symm
    rw [e1]
    show y' (algebraMap Z.Z Z.bar (Z.ρ (𝓕.π (levelwiseAlgebraMap D c u)))) = y' (algebraMap Z.Z Z.bar (algebraMap _ Z.Z (f' z)))
    rw [𝓕.compat u z hu, hZ.1 f' hf' z]
  have hYeq : Y = y'.comp (Z.bT.comp 𝓕.π) := hsep Y hYocc hYB hYs
  rw [hYeq] at hY
  have hO : LiesOverCharacter χ' (y'.comp (Z.bT.comp 𝓕.π)) :=
    ⟨y'.comp (Z.bT.comp (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.A)), hEv, fun s x hsx => by
      show y' (Z.bT (𝓕.π (levelwiseAlgebraMap D c s))) = y' (Z.bT (algebraMap _ _ x))
      rw [𝓕.compat s x hsx]⟩
  have h73 := hUp.f73 B D c H C hC0 χ' _ hfin hO (ArtinGaloisProofs.AnchorFamilyExistence.occurs_of_good hgood)
  have hgocc : ∀ᶠ n in NatHyperfilter₂, EvS χ' n ((g n).comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n))) ∧
      C.OccursInDegree D.β ((g n).comp (prT D c n)) := by
    filter_upwards [hg] with n hn
    exact ⟨hn.2.1, (hC0.form n χ' (Fs' n) (g n) _ hfin hn.1 (ArtinGaloisProofs.F8F_rec.sph_of_form hn.1) hn.2 rfl).2.1⟩
  have heq := h73.1 hgood.2.1.1 fn g hfev hgocc hY hglim
  filter_upwards [heq, hyn, hg] with n h1 h2 h3
  refine ⟨yn n, h2.1, ?_⟩
  show EvF n χ' (Fs' n) (fn n)
  rw [h1]
  exact h3.2
