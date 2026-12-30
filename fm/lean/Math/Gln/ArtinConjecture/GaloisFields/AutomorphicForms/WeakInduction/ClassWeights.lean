import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WeakInduction.PairingValues
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_core
open ArtinGalois.Pair ArtinGalois.BaseChangeIntermediate ArtinGalois.InducedConverseTheorem ArtinGaloisProofs.e_adj ArtinGaloisProofs.PointSequence ArtinGalois.Aut

section ClosureLimit
variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]

theorem char_bdd' (hR1 : ArtinGalois.EL.R1) {χ : RamanujanSelberg.Form K} (hχ : ArtinGalois.InducedDatumApproximation.FinChar χ) : Bdd 1 (cuspFormDatum χ) := char_bdd hR1 hχ.1

theorem r_bdd (hR1 : ArtinGalois.EL.R1) {χ χ' η : RamanujanSelberg.Form K} (hχ : ArtinGalois.InducedDatumApproximation.FinChar χ) (hχ' : ArtinGalois.InducedDatumApproximation.FinChar χ')
    (hη : ArtinGalois.InducedDatumApproximation.FinChar η) : ∃ C, 0 ≤ C ∧
      Bdd C (ind k (cuspFormDatum χ * cuspFormDatum η) * star (ind k (cuspFormDatum χ' * cuspFormDatum η)) - ind k (cuspFormDatum χ * star (cuspFormDatum χ'))) := by
  have d0 : (0 : ℝ) ≤ Module.finrank k K := Nat.cast_nonneg _
  have h1 := ind_bdd (F := k) (by norm_num) ((char_bdd' hR1 hχ).mul (char_bdd' hR1 hη) (by norm_num))
  have h2 := ind_bdd (F := k) (by norm_num) ((char_bdd' hR1 hχ').mul (char_bdd' hR1 hη) (by norm_num))
  have h3 := ind_bdd (F := k) (by norm_num) ((char_bdd' hR1 hχ).mul (char_bdd' hR1 hχ').star (by norm_num))
  exact ⟨_, by positivity, (h1.mul h2.star (by positivity)).sub h3⟩

theorem finN_sum_datS_Uc (hO : Orth)
    {U : ∀ h : RamanujanSelberg.Form k, Sph h.φ → h.IsTemperedAtAlmostAllPlaces → RamanujanSelberg.RealIsobaricSum k} (hU1 : ∀ h H1 H2, IsSum (U h H1 H2))
    (L : List (RamanujanSelberg.Form k)) : HasFiniteNorm (L.map fun h => isobaricSumDatum (ChosenIsobaricSum U h)).sum := by
  induction L with
  | nil => exact fin_zero
  | cons f L ih => simp only [List.map_cons, List.sum_cons]; exact fin_add (finiteNorm_chosenIsobaricSum hO hU1 f) ih

theorem bdP_sum_datS_Uc (hL : LuoRudnickSarnakExponentBound) {U : ∀ h : RamanujanSelberg.Form k, Sph h.φ → h.IsTemperedAtAlmostAllPlaces → RamanujanSelberg.RealIsobaricSum k}
    (hU1 : ∀ h H1 H2, IsSum (U h H1 H2)) (L : List (RamanujanSelberg.Form k)) : HasExponentBound (L.map fun h => isobaricSumDatum (ChosenIsobaricSum U h)).sum := by
  induction L with
  | nil => exact HasExponentBound.zero
  | cons f L ih => simp only [List.map_cons, List.sum_cons]; exact (bdP_datS_Uc hL hU1 f).add ih

theorem ip_sum_datS_Uc_eq_sum_val (hO : Orth) {π' : RamanujanSelberg.Form k} (hπ' : Sph π'.φ)
    {U : ∀ h : RamanujanSelberg.Form k, Sph h.φ → h.IsTemperedAtAlmostAllPlaces → RamanujanSelberg.RealIsobaricSum k} (hU1 : ∀ h H1 H2, IsSum (U h H1 H2))
    (L : List (RamanujanSelberg.Form k)) : ip (L.map fun h => isobaricSumDatum (ChosenIsobaricSum U h)).sum (cuspFormDatum π') = (L.map (val π' U)).sum := by
  induction L with
  | nil => exact dataInner_zero_left (finiteNorm_formDatum hO hπ')
  | cons f L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [datumInner_add_left (finiteNorm_chosenIsobaricSum hO hU1 f) (finN_sum_datS_Uc hO hU1 L) (finiteNorm_formDatum hO hπ'), ih]; rfl

theorem ae_dL_mul_datF_sum_datS_Uc {π : RamanujanSelberg.Form k} {U : ∀ h : RamanujanSelberg.Form k, Sph h.φ → h.IsTemperedAtAlmostAllPlaces → RamanujanSelberg.RealIsobaricSum k}
    (hU2 : ∀ h H1 H2, EqAtAlmostAllPlaces (isobaricSumDatum (U h H1 H2)) (cuspFormDatum π * cuspFormDatum h)) {L : List (RamanujanSelberg.Form k)} (hs : AllSpherical L)
    (ht : ∀ h ∈ L, h.IsTemperedAtAlmostAllPlaces) : EqAtAlmostAllPlaces (dL L * cuspFormDatum π) (L.map fun h => isobaricSumDatum (ChosenIsobaricSum U h)).sum := by
  induction L with
  | nil => exact ae_of_agreeAtPositivePowers fun v m _ => by simp [dL]
  | cons f L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [listDatum_cons, add_mul]
    have hf := hs f (List.mem_cons_self ..)
    have hft := ht f (List.mem_cons_self ..)
    have e : ChosenIsobaricSum U f = U f hf hft := by unfold ChosenIsobaricSum; rw [dif_pos ⟨hf, hft⟩]
    refine ae_add ?_ (ih (fun x hx => hs x (List.mem_cons_of_mem _ hx)) (fun x hx => ht x (List.mem_cons_of_mem _ hx)))
    rw [e, mul_comm]; exact ae_symm (hU2 f hf hft)

theorem val_list (hO : Orth) (hL : LuoRudnickSarnakExponentBound) {π π' : RamanujanSelberg.Form k} (hπ' : Sph π'.φ) {R : ℕ} {τ : Fin R → RamanujanSelberg.Form k}
    {U : ∀ h : RamanujanSelberg.Form k, Sph h.φ → h.IsTemperedAtAlmostAllPlaces → RamanujanSelberg.RealIsobaricSum k}
    (hU : ∀ h H1 H2, IsSum (U h H1 H2) ∧ EqAtAlmostAllPlaces (isobaricSumDatum (U h H1 H2)) (cuspFormDatum π * cuspFormDatum h) ∧
      ((∀ j, ¬ Near h (τ j)) → Pair (isobaricSumDatum (U h H1 H2)) (cuspFormDatum π') 0))
    (g : Fin R → RamanujanSelberg.Form k) (hg : ∀ j, Sph (g j).φ)
    (hgj : ∀ j, (∃ h : RamanujanSelberg.Form k, Sph h.φ ∧ h.IsTemperedAtAlmostAllPlaces ∧ Near h (τ j)) → Near (g j) (τ j))
    {L : List (RamanujanSelberg.Form k)} (hs : AllSpherical L) (ht : ∀ h ∈ L, h.IsTemperedAtAlmostAllPlaces) :
    (L.map (val π' U)).sum = ∑ j, phi π' τ U j * ip (dL L) (cuspFormDatum (g j)) := by
  have e1 : (L.map (val π' U)).sum = (L.map fun h => ∑ j, if Near h (τ j) then phi π' τ U j else 0).sum := by
    congr 1
    exact List.map_congr_left fun h hh => val_eq π hO hL hπ' hU (hs h hh) (ht h hh)
  rw [e1, sum_swap]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ip_dL_left_eq_sum hO hs (finiteNorm_formDatum hO (hg j))]
  by_cases H : ∃ h : RamanujanSelberg.Form k, Sph h.φ ∧ h.IsTemperedAtAlmostAllPlaces ∧ Near h (τ j)
  · have hn := hgj j H
    rw [← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun h hh => ?_
    rw [ip_datF_eq_ite_near_of_orth hO (hs h hh) (hg j)]
    have : Near h (τ j) ↔ Near h (g j) :=
      ⟨fun h1 => near_trans h1 (near_symm hn), fun h1 => near_trans h1 hn⟩
    by_cases h1 : Near h (τ j)
    · rw [if_pos h1, if_pos (this.1 h1), mul_one]
    · rw [if_neg h1, if_neg (fun h2 => h1 (this.2 h2)), mul_zero]
  · have h0 : phi π' τ U j = 0 := by rw [phi, dif_neg H]
    rw [h0, zero_mul]
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨h, _, rfl⟩ := List.mem_map.1 hx
    simp

end ClosureLimit
end ArtinGaloisProofs.e_core
