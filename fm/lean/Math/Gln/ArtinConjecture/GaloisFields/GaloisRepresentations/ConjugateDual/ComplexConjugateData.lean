import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ConjugateDual.ComplexConjugateForm
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a12_b41
open LocalCorrespondence (lf WD)

theorem multiset_sum_map_neg (s : Multiset ℂ) : (s.map Neg.neg).sum = -s.sum :=
  Multiset.induction_on s (by simp) fun a s ih => by simp [ih]; ring

section
variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k]

theorem sat_spec' {n : ℕ} {φ : RamanujanSelberg.G k n → ℂ} {v : RamanujanSelberg.Pl k} (h : ∃ a, RamanujanSelberg.Sat v φ a) : RamanujanSelberg.Sat v φ (ArtinGalois.Pair.sat φ v) := by
  unfold ArtinGalois.Pair.sat; rw [dif_pos h]; exact h.choose_spec

theorem small_of (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hr : LocalCorrespondence.IsLocalLanglandsData a ε r) {f : RamanujanSelberg.Form k}
    (hs : ArtinGalois.Aut.Sph f.φ) {φ : ArtinGalois.Par.Fam k} (hφ : ArtinGalois.Par.OfForm r f φ) : ArtinGalois.Par.Small φ := by
  refine hT.small a ε r hr k (ArtinGalois.Par.single f) φ ⟨fun _ => rfl, fun _ => hs⟩
    ⟨fun _ => φ, fun _ => hφ, fun v => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · refine ⟨by show φ.n = ∑ _i : Fin 1, φ.n; simp, fun _ => (1 : Matrix (Fin φ.n) (Fin φ.n) ℂ), ?_,
      fun _ => ⟨by simp, fun w => ?_⟩⟩
    · show ⨆ _i : Fin 1, LinearMap.range (Matrix.mulVecLin (1 : Matrix (Fin φ.n) (Fin φ.n) ℂ)) = ⊤
      simp
    · have : LocalCorrespondence.LF.nrm (0 : ℂ) w = 1 := by
        unfold LocalCorrespondence.LF.nrm; simp
      show (φ.fin v).ρ w * 1 = LocalCorrespondence.LF.nrm (((0 : ℝ) : ℂ)) w • (1 * (φ.fin v).ρ w)
      simp [this]
  · show φ.re w hw = ∑ _i : Fin 1, (φ.re w hw).map fun c => (c.1, c.2 + (0 : ℝ))
    simp
  · show φ.co w hw = ∑ _i : Fin 1, (φ.co w hw).map fun c => (c.1, c.2 + ((0 : ℝ) : ℂ))
    simp

theorem cDual (hu : DualRootsConjugateOfSmall) : ArtinGalois.AutomorphicHeckeAnalysis.ComplexConjugateFormExists := by
  intro hT hct hnp k _ _ h
  obtain ⟨f, hN⟩ := h
  have hs : ArtinGalois.Aut.Sph f.φ := hN.1
  let g : RamanujanSelberg.Form k := CyclicBaseChange.ConjugateCuspForm.cForm f
  have gs : ArtinGalois.Aut.Sph g.φ := hs.mono fun v ⟨a, ha⟩ => ⟨_, CyclicBaseChange.ConjugateCuspForm.sat_conj ha⟩
  have gsat : ∀ v, (∃ a, RamanujanSelberg.Sat v f.φ a) → ArtinGalois.Pair.sat g.φ v = (ArtinGalois.Pair.sat f.φ v).map conj := fun v hv =>
    ArtinGaloisProofs.WeakTransferDataEquality.sat_unique g.cusp.ne (sat_spec' (hv.elim fun _ ha => ⟨_, CyclicBaseChange.ConjugateCuspForm.sat_conj ha⟩))
      (CyclicBaseChange.ConjugateCuspForm.sat_conj (sat_spec' hv))
  have gae : ArtinGalois.Pair.EqAtAlmostAllPlaces (ArtinGalois.Pair.cuspFormDatum g) (star (ArtinGalois.Pair.cuspFormDatum f)) := hs.mono fun v hv m hm => by
    show ArtinGalois.Pair.ps (ArtinGalois.Pair.sat g.φ v) m = star (ArtinGalois.Pair.ps (ArtinGalois.Pair.sat f.φ v) m)
    rw [gsat v hv]
    simp [ArtinGalois.Pair.ps, Multiset.map_map, map_multiset_sum, map_pow, Complex.star_def]
  have gfam : ∀ {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec}, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ {φ : ArtinGalois.Par.Fam k}, ArtinGalois.Par.OfForm r f φ →
      ArtinGalois.Par.OfForm r g (dualFam φ) := fun {a ε r} hr {φ} hφ =>
    (hct a ε r hr k f g φ (dualFam φ) hφ gs).1 (dual_dualFam φ) gae
  have ginf : ∀ τ, ArtinGalois.AutomorphicAnalyticInputs.formInfinitesimalCharacter g τ = (ArtinGalois.AutomorphicAnalyticInputs.formInfinitesimalCharacter f τ).map Neg.neg := by
    intro τ
    obtain ⟨a, ε, r, hr⟩ := hT.llc.2.2.1
    obtain ⟨φ, hφ⟩ := fam_ex hT hr f hs
    have hw : (InfinitePlace.mk τ).IsComplex := IsTotallyComplex.isComplex _
    have e1 := (hT.conductorInfCharCompat₂ k f hs).2.2 a ε r hr φ hφ (InfinitePlace.mk τ) hw
    have e2 := (hT.conductorInfCharCompat₂ k g gs).2.2 a ε r hr _ (gfam hr hφ) (InfinitePlace.mk τ) hw
    simp only [dualFam, ArtinGalois.Par.dualComplex, Multiset.map_map] at e2
    rcases InfinitePlace.embedding_mk_eq τ with hτ | hτ
    · rw [hτ] at e1 e2
      rw [e2.1, e1.1, Multiset.map_map]
      exact Multiset.map_congr rfl fun c _ => by simp; ring
    · rw [hτ] at e1 e2
      simp only [ComplexEmbedding.conjugate, star_star] at e1 e2
      rw [e2.2, e1.2, Multiset.map_map]
      exact Multiset.map_congr rfl fun c _ => by simp; ring
  have gN : ArtinGalois.AutomorphicAnalyticInputs.IsNormalizedForm g := ⟨gs, by simp only [ginf, multiset_sum_map_neg, Finset.sum_neg_distrib, hN.2, neg_zero]⟩
  have key : ∀ v e, ArtinGalois.AutomorphicAnalyticInputs.CondLe g v e ↔ ArtinGalois.AutomorphicAnalyticInputs.CondLe f v e := by
    intro v e
    constructor
    · rintro ⟨ϖ, ψ, hϖ, hψ, h0, hinv⟩
      refine ⟨ϖ, fun x => conj (ψ x), hϖ, conj_mem_space hs (fun u a ha => CyclicBaseChange.ConjugateCuspForm.sat_conj ha) hψ, fun e0 => h0 ?_,
        fun g' hg' hc x => congrArg (starRingEnd ℂ) (hinv g' hg' hc x)⟩
      funext x
      have h1 : (starRingEnd ℂ) (ψ x) = 0 := congrFun e0 x
      show ψ x = (0 : ℂ)
      exact (RingHom.injective (starRingEnd ℂ)) (by rw [h1, map_zero])
    · rintro ⟨ϖ, ψ, hϖ, hψ, h0, hinv⟩
      refine ⟨ϖ, fun x => conj (ψ x), hϖ, conj_mem_space gs (fun u a ha => sat_cc ha) hψ, fun e0 => h0 ?_,
        fun g' hg' hc x => congrArg (starRingEnd ℂ) (hinv g' hg' hc x)⟩
      funext x
      have h1 : (starRingEnd ℂ) (ψ x) = 0 := congrFun e0 x
      show ψ x = (0 : ℂ)
      exact (RingHom.injective (starRingEnd ℂ)) (by rw [h1, map_zero])
  have gexp : ∀ v, ArtinGalois.AutomorphicAnalyticInputs.aExp g v = ArtinGalois.AutomorphicAnalyticInputs.aExp f v := fun v =>
    le_antisymm ((hT.newform k g v _ gs).1 ((key v _).2 ((hT.newform k f v _ hs).2 le_rfl)))
      ((hT.newform k f v _ hs).1 ((key v _).1 ((hT.newform k g v _ gs).2 le_rfl)))
  have gcond : ArtinGalois.AutomorphicAnalyticInputs.cond g = ArtinGalois.AutomorphicAnalyticInputs.cond f := by
    unfold ArtinGalois.AutomorphicAnalyticInputs.cond
    simp only [gexp, ginf, Multiset.map_map, Function.comp_def, norm_neg]
  have groots : ∀ w, ArtinGalois.PW.roots g w = (ArtinGalois.PW.roots f w).map star := by
    intro w
    obtain ⟨a, ε, r, hr⟩ := hT.llc.2.2.1
    obtain ⟨φ, hφ⟩ := fam_ex hT hr f hs
    obtain ⟨Φs, hΦs⟩ := ArtinGaloisProofs.a12_ht.exists_frobs (F := k) hT
    rw [roots_fam hT hnp g gs hr (gfam hr hφ) w (hΦs w), roots_fam hT hnp f hs hr hφ w (hΦs w)]
    exact hu _ _ _ ((small_of hT hr hs hφ).1 w) _ (hΦs w)
  exact ⟨⟨g, gN⟩, rfl, gcond, groots, gae⟩

end
end ArtinGaloisProofs.a12_b41
