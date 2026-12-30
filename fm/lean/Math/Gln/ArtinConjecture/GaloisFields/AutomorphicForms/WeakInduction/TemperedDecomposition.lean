import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WeakInduction.TemperedMembers
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_core
open ArtinGalois.Pair ArtinGalois.BaseChangeIntermediate ArtinGalois.InducedConverseTheorem ArtinGaloisProofs.e_adj ArtinGaloisProofs.PointSequence ArtinGalois.Aut

section prod
variable {k : Type} [Field k] [NumberField k]

theorem allSpherical_toList {S : RamanujanSelberg.RealIsobaricSum k} (h : ∀ i, Sph (S.f i).φ) : AllSpherical (toL S) := by
  intro f hf
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hf
  exact h i

theorem prod_one (hTP : WeakTensorProductExists k) {f g : RamanujanSelberg.Form k} (hf : Sph f.φ) (hg : Sph g.φ) (ht : f.IsTemperedAtAlmostAllPlaces ∨ g.IsTemperedAtAlmostAllPlaces) :
    ∃ P : List (RamanujanSelberg.Form k), AllSpherical P ∧ EqAtAlmostAllPlaces (cuspFormDatum f * cuspFormDatum g) (dL P) ∧
      (f.IsTemperedAtAlmostAllPlaces → g.IsTemperedAtAlmostAllPlaces → ∀ h ∈ P, h.IsTemperedAtAlmostAllPlaces) := by
  obtain ⟨S, hS, hae, hU⟩ := hTP f g hf hg
  have hU' := hU ht
  rw [sumDatum_eq_listDatum_toList hU'] at hae
  exact ⟨toL S, allSpherical_toList hS, ae_symm hae, fun h1 h2 => temperedAE_of_ae_dL_mul h1 h2 (allSpherical_toList hS) hae⟩

theorem prod_list (hTP : WeakTensorProductExists k) {L : List (RamanujanSelberg.Form k)} (hL : AllSpherical L) (hT : ∀ f ∈ L, f.IsTemperedAtAlmostAllPlaces) {g : RamanujanSelberg.Form k}
    (hg : Sph g.φ) : ∃ P : List (RamanujanSelberg.Form k), AllSpherical P ∧ EqAtAlmostAllPlaces (dL L * cuspFormDatum g) (dL P) ∧
      (g.IsTemperedAtAlmostAllPlaces → ∀ h ∈ P, h.IsTemperedAtAlmostAllPlaces) := by
  induction L with
  | nil => exact ⟨[], fun _ h => by simp at h, ae_of_agreeAtPositivePowers fun v m _ => by simp [dL], fun _ _ h => by simp at h⟩
  | cons f L ih =>
    have hL' : AllSpherical L := fun x hx => hL x (List.mem_cons_of_mem _ hx)
    obtain ⟨P, hP, hPa, hPt⟩ := ih hL' fun x hx => hT x (List.mem_cons_of_mem _ hx)
    have hf := hL f (List.mem_cons_self ..)
    have hft := hT f (List.mem_cons_self ..)
    obtain ⟨Q, hQ, hQa, hQt⟩ := prod_one hTP hf hg (Or.inl hft)
    refine ⟨Q ++ P, allSpherical_append hQ hP, ?_, fun hgt h hh => ?_⟩
    · rw [listDatum_cons, add_mul, dL_append_eq_add]; exact ae_add hQa hPa
    · rcases List.mem_append.1 hh with hh | hh
      exacts [hQt hft hgt h hh, hPt hgt h hh]

theorem prod_lists (hTP : WeakTensorProductExists k) {L : List (RamanujanSelberg.Form k)} (hL : AllSpherical L) (hT : ∀ f ∈ L, f.IsTemperedAtAlmostAllPlaces)
    {L' : List (RamanujanSelberg.Form k)} (hL' : AllSpherical L') : ∃ P : List (RamanujanSelberg.Form k), AllSpherical P ∧ EqAtAlmostAllPlaces (dL L * dL L') (dL P) ∧
      ((∀ g ∈ L', g.IsTemperedAtAlmostAllPlaces) → ∀ h ∈ P, h.IsTemperedAtAlmostAllPlaces) := by
  induction L' with
  | nil => exact ⟨[], fun _ h => by simp at h, ae_of_agreeAtPositivePowers fun v m _ => by simp [dL], fun _ _ h => by simp at h⟩
  | cons g L' ih =>
    have hL'' : AllSpherical L' := fun x hx => hL' x (List.mem_cons_of_mem _ hx)
    obtain ⟨P, hP, hPa, hPt⟩ := ih hL''
    obtain ⟨Q, hQ, hQa, hQt⟩ := prod_list hTP hL hT (hL' g (List.mem_cons_self ..))
    refine ⟨Q ++ P, allSpherical_append hQ hP, ?_, fun hgt h hh => ?_⟩
    · rw [listDatum_cons, mul_add, dL_append_eq_add]; exact ae_add hQa hPa
    · rcases List.mem_append.1 hh with hh | hh
      exacts [hQt (hgt g (List.mem_cons_self ..)) h hh, hPt (fun x hx => hgt x (List.mem_cons_of_mem _ hx)) h hh]

theorem dual_list (hTw : ArtinGalois.InducedDatumApproximation.Tw) {L : List (RamanujanSelberg.Form k)} (hL : AllSpherical L) (hT : ∀ f ∈ L, f.IsTemperedAtAlmostAllPlaces) :
    ∃ L' : List (RamanujanSelberg.Form k), AllSpherical L' ∧ (∀ f ∈ L', f.IsTemperedAtAlmostAllPlaces) ∧ EqAtAlmostAllPlaces (star (dL L)) (dL L') := by
  induction L with
  | nil => exact ⟨[], fun _ h => by simp at h, fun _ h => by simp at h, ae_of_agreeAtPositivePowers fun v m _ => by simp [dL]⟩
  | cons f L ih =>
    obtain ⟨L', hL', hT', hae⟩ := ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))
      (fun x hx => hT x (List.mem_cons_of_mem _ hx))
    have hf := hL f (List.mem_cons_self ..)
    obtain ⟨g, hg, _, hgae⟩ := (hTw k).2.1 f hf
    have hgt := temperedAE_of_ae_star hg (hT f (List.mem_cons_self ..)) hgae
    refine ⟨g :: L', ?_, ?_, ?_⟩
    · intro x hx; rcases List.mem_cons.1 hx with rfl | hx; exacts [hg, hL' x hx]
    · intro x hx; rcases List.mem_cons.1 hx with rfl | hx; exacts [hgt, hT' x hx]
    · rw [listDatum_cons, listDatum_cons, star_add]; exact ae_add (ae_symm hgae) hae

end prod

section decomp
variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]

theorem ind_char (hR1 : ArtinGalois.EL.R1) (hCI : ∀ χ : RamanujanSelberg.Form K, ArtinGalois.InducedDatumApproximation.FinChar χ → Auto (ind k (cuspFormDatum χ)))
    {c : RamanujanSelberg.Form K} (hc : ArtinGalois.InducedDatumApproximation.FinChar c) :
    ∃ L : List (RamanujanSelberg.Form k), AllSpherical L ∧ (∀ f ∈ L, f.IsTemperedAtAlmostAllPlaces) ∧ EqAtAlmostAllPlaces (ind k (cuspFormDatum c)) (dL L) := by
  obtain ⟨S, hS, hae⟩ := hCI c hc
  rw [sumDatum_eq_listDatum_toList hS.1] at hae
  exact ⟨toL S, allSpherical_toList_of_isSum hS, temperedAE_of_ae_dL_ind hR1 hc.1 (allSpherical_toList_of_isSum hS) (ae_symm hae), hae⟩

theorem ind_char' (hR1 : ArtinGalois.EL.R1) (hCI : ∀ χ : RamanujanSelberg.Form K, ArtinGalois.InducedDatumApproximation.FinChar χ → Auto (ind k (cuspFormDatum χ)))
    {c : RamanujanSelberg.Form K} (hc : ArtinGalois.InducedDatumApproximation.FinChar c) {b : Dat K} (hb : EqAtAlmostAllPlaces (cuspFormDatum c) b) :
    ∃ L : List (RamanujanSelberg.Form k), AllSpherical L ∧ (∀ f ∈ L, f.IsTemperedAtAlmostAllPlaces) ∧ EqAtAlmostAllPlaces (ind k b) (dL L) := by
  obtain ⟨L, h1, h2, h3⟩ := ind_char hR1 hCI hc
  exact ⟨L, h1, h2, ae_trans (ae_symm (ind_AE hb)) h3⟩

theorem r_decomp (hTP : WeakTensorProductExists k) (hTwK : ArtinGalois.InducedDatumApproximation.Tw)
    (hR1 : ArtinGalois.EL.R1) (hCI : ∀ χ : RamanujanSelberg.Form K, ArtinGalois.InducedDatumApproximation.FinChar χ → Auto (ind k (cuspFormDatum χ)))
    {χ χ' η : RamanujanSelberg.Form K} (hχ : ArtinGalois.InducedDatumApproximation.FinChar χ) (hχ' : ArtinGalois.InducedDatumApproximation.FinChar χ') (hη : ArtinGalois.InducedDatumApproximation.FinChar η) :
    ∃ P N : List (RamanujanSelberg.Form k), AllSpherical P ∧ AllSpherical N ∧ (∀ f ∈ P, f.IsTemperedAtAlmostAllPlaces) ∧ (∀ f ∈ N, f.IsTemperedAtAlmostAllPlaces) ∧
      EqAtAlmostAllPlaces (ind k (cuspFormDatum χ * cuspFormDatum η) * star (ind k (cuspFormDatum χ' * cuspFormDatum η)) - ind k (cuspFormDatum χ * star (cuspFormDatum χ')))
        (dL P - dL N) := by
  obtain ⟨c1, hc1, hc1a⟩ := exists_finChar_ae_mul hTwK hχ hη
  obtain ⟨c2, hc2, hc2a⟩ := exists_finChar_ae_mul hTwK hχ' hη
  obtain ⟨d, hd, hda⟩ := exists_finChar_ae_star hTwK hχ'
  obtain ⟨c0, hc0, hc0a⟩ := exists_finChar_ae_mul hTwK hχ hd
  obtain ⟨L1, h1s, h1t, h1a⟩ := ind_char' hR1 hCI hc1 hc1a
  obtain ⟨L2, h2s, h2t, h2a⟩ := ind_char' hR1 hCI hc2 hc2a
  obtain ⟨L0, h0s, h0t, h0a⟩ := ind_char' hR1 hCI hc0 (ae_trans hc0a (ae_mul (ae_refl _) hda))
  obtain ⟨L2', h2s', h2t', h2a'⟩ := dual_list hTwK h2s h2t
  obtain ⟨P, hPs, hPa, hPt⟩ := prod_lists hTP h1s h1t h2s'
  exact ⟨P, L0, hPs, h0s, hPt h2t', h0t, ae_sub (ae_trans (ae_mul h1a (ae_trans (ae_star h2a) h2a')) hPa) h0a⟩

end decomp
end ArtinGaloisProofs.e_core
