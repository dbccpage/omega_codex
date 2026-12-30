import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.BaseChangeFibres.CuspFormPairings
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.BaseChangeFibres.InductionRestriction
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Twists.Main
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.BaseChangeFibres
open ArtinGalois ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.InducedDatumApproximation ArtinGalois.LocalGlobalCompatibilityInputs

section one
variable {F : Type} [Field F] [NumberField F]

theorem ae_symm {a b : Dat F} (h : EqAtAlmostAllPlaces a b) : EqAtAlmostAllPlaces b a := by
  filter_upwards [h] with v hv m hm using (hv m hm).symm

theorem ae_trans {a b c : Dat F} (h : EqAtAlmostAllPlaces a b) (h' : EqAtAlmostAllPlaces b c) : EqAtAlmostAllPlaces a c := by
  filter_upwards [h, h'] with v hv hv' m hm using (hv m hm).trans (hv' m hm)

theorem ae_sum {ι : Type} [Fintype ι] {a b : ι → Dat F} (h : ∀ i, EqAtAlmostAllPlaces (a i) (b i)) :
    EqAtAlmostAllPlaces (fun v m => ∑ i, a i v m) (fun v m => ∑ i, b i v m) := by
  filter_upwards [eventually_all.2 h] with v hv m hm using Finset.sum_congr rfl fun i _ => hv i m hm

theorem ae_mul {a b a' b' : Dat F} (h : EqAtAlmostAllPlaces a b) (h' : EqAtAlmostAllPlaces a' b') : EqAtAlmostAllPlaces (a * a') (b * b') := by
  filter_upwards [h, h'] with v hv hv' m hm
  simp only [Pi.mul_apply, hv m hm, hv' m hm]

variable {K : Type} [Field K] [NumberField K] [Algebra F K]

theorem res_ae' {a b : Dat F} (h : EqAtAlmostAllPlaces a b) : EqAtAlmostAllPlaces (res K a) (res K b) := by
  filter_upwards [ArtinGaloisProofs.WeakTransferDataEquality.under_ae (K := K) h] with w hw m hm
  exact hw _ (Nat.mul_pos (ArtinGaloisProofs.e_adj.fd_pos w) hm)

theorem ind_ae' {a b : Dat K} (h : EqAtAlmostAllPlaces a b) : EqAtAlmostAllPlaces (ind F a) (ind F b) := by
  filter_upwards [RamanujanSelberg.CuspFormVectorClauses.eventually_cofinite_forall_under_eq₂ (F := F) h] with v hv m hm
  rw [ArtinGaloisProofs.e_adj.ind_eq, ArtinGaloisProofs.e_adj.ind_eq]
  refine Finset.sum_congr rfl fun u hu => ?_
  obtain ⟨hu, hd⟩ := Finset.mem_filter.1 hu
  rw [hv u ((RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := K) v).mem_toFinset.1 hu) _ (Nat.div_pos (Nat.le_of_dvd hm hd) (ArtinGaloisProofs.e_adj.fd_pos u))]

theorem exists_form_family_ae_eq_induced (hd : WeakTransferIffDataEq) (hi : ∀ f : RamanujanSelberg.Form K, Sph f.φ → ∃ S : RamanujanSelberg.RealIsobaricSum F, WeakInd f S) (f : RamanujanSelberg.Form K)
    (hf : Sph f.φ) : ∃ (r : ℕ) (p : Fin r → RamanujanSelberg.Form F), (∀ i, Sph (p i).φ) ∧ EqAtAlmostAllPlaces (formFamilySum p) (ind F (cuspFormDatum f)) := by
  obtain ⟨S, hS⟩ := hi f hf
  obtain ⟨hd1, -, hd3, -⟩ := hd F K
  have hs : IsSum S := hd3 f S hS
  refine ⟨S.r, S.f, hs.2, ?_⟩
  rw [← datS_formFamilySum hs]
  exact (hd1 f S hf hs).1 hS

theorem exists_formFamilySum_ae_res_of_weakBaseChange (hd : WeakTransferIffDataEq) (hb : ∀ f : RamanujanSelberg.Form F, Sph f.φ → ∃ S : RamanujanSelberg.RealIsobaricSum K, WeakBC f S) (f : RamanujanSelberg.Form F)
    (hf : Sph f.φ) : ∃ (r : ℕ) (p : Fin r → RamanujanSelberg.Form K), (∀ i, Sph (p i).φ) ∧ EqAtAlmostAllPlaces (formFamilySum p) (res K (cuspFormDatum f)) := by
  obtain ⟨S, hS⟩ := hb f hf
  obtain ⟨-, hd2, -, hd4⟩ := hd F K
  have hs : IsSum S := hd4 f S hS
  refine ⟨S.r, S.f, hs.2, ?_⟩
  rw [← datS_formFamilySum hs]
  exact (hd2 f S hf hs).1 hS

theorem res_formFamilySum {ι : Type} [Fintype ι] (p : ι → RamanujanSelberg.Form F) (w : RamanujanSelberg.Pl K) (m : ℕ) :
    res K (formFamilySum p) w m = ∑ i, res K (cuspFormDatum (p i)) w m := rfl

end one

theorem conjugate_datum_one {M : Type} [Field M] [NumberField M] (a : Dat M) : conjugateDatum (1 : M ≃ₐ[ℚ] M) a = a := by
  funext w m
  exact congrArg (a · m) (HeightOneSpectrum.ext (one_smul _ w.asIdeal))

section two
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M] [IsGalois ℚ M]

theorem members (ho : Orth) (hl : LuoRudnickSarnakExponentBound) (hone : One) (hd : WeakTransferIffDataEq) {b : Dat K} {ι κ : Type} [Fintype ι] [Fintype κ]
    {f : ι → RamanujanSelberg.Form M} (hf : ∀ i, Sph (f i).φ) (he : EqAtAlmostAllPlaces (formFamilySum f) (res M b))
    {p : κ → RamanujanSelberg.Form ℚ} (hp : EqAtAlmostAllPlaces (formFamilySum p) (ind ℚ b))
    {d : κ → ℕ} {T : ∀ j, Fin (d j) → RamanujanSelberg.Form M} (hT : ∀ j i, Sph (T j i).φ)
    (hTe : ∀ j, EqAtAlmostAllPlaces (formFamilySum (T j)) (res M (cuspFormDatum (p j)))) {g : RamanujanSelberg.Form M} (hg : Sph g.φ) :
    (0 < cnt f g → ∃ j, 0 < cnt (T j) g) ∧
      ∀ j, 0 < cnt (T j) g → ∃ i, ∃ t : M ≃ₐ[ℚ] M, EqAtAlmostAllPlaces (conjugateDatum t (cuspFormDatum (f i))) (cuspFormDatum g) := by
  choose c hc1 hc2 using fun q : (M ≃ₐ[ℚ] M) × ι => conj_form hone hd q.1 (f q.2) (hf q.2)
  let U : Fin (Module.finrank K M) × (Σ j, Fin (d j)) → RamanujanSelberg.Form M := fun q => T q.2.1 q.2.2
  have hU : EqAtAlmostAllPlaces (formFamilySum U) (formFamilySum c) := by
    have h1 : EqAtAlmostAllPlaces (fun w m => ∑ j, formFamilySum (T j) w m) (res M (formFamilySum p)) := ae_sum hTe
    have h2 := res_ae' (K := M) hp
    have h3 : EqAtAlmostAllPlaces (formFamilySum c) (fun w m => ∑ t : M ≃ₐ[ℚ] M, ∑ i, conjugateDatum t (cuspFormDatum (f i)) w m) := by
      refine ae_trans (ae_sum hc2) (Eventually.of_forall fun w m _ => ?_)
      exact Fintype.sum_prod_type _
    have h4 : EqAtAlmostAllPlaces (fun w m => ∑ t : M ≃ₐ[ℚ] M, ∑ i, conjugateDatum t (cuspFormDatum (f i)) w m)
        (fun w m => ∑ t : M ≃ₐ[ℚ] M, conjugateDatum t (res M b) w m) :=
      ae_sum fun t => conjugate_datum_ae_eq (t := t) he
    have h5 := ae_trans h1 h2
    refine ae_trans ?_ (ae_symm (ae_trans h3 (ae_trans h4 (ae_symm (res_ind_formula (M := M) b)))))
    filter_upwards [h5] with w hw m hm
    rw [← hw m hm]
    simp [formFamilySum, U, Fintype.sum_prod_type, Fintype.sum_sigma]
  have key := cnt_ae ho hl (f := U) (f' := c) (fun q => hT _ _) hc1 hU hg
  refine ⟨fun h => ?_, fun j h => ?_⟩
  · obtain ⟨i, hi⟩ := cnt_pos.1 h
    have h0 : 0 < cnt c g := cnt_pos.2 ⟨(1, i), ae_trans (hc2 (1, i)) ((conjugate_datum_one (cuspFormDatum (f i))).symm ▸ hi)⟩
    obtain ⟨⟨_, j, l⟩, hl⟩ := cnt_pos.1 (key ▸ h0)
    exact ⟨j, cnt_pos.2 ⟨l, hl⟩⟩
  · obtain ⟨l, hl⟩ := cnt_pos.1 h
    have h0 : 0 < cnt U g := cnt_pos.2 ⟨(⟨0, Module.finrank_pos⟩, ⟨j, l⟩), hl⟩
    obtain ⟨⟨t, i⟩, hi⟩ := cnt_pos.1 (key ▸ h0)
    exact ⟨i, t, ae_trans (ae_symm (hc2 (t, i))) hi⟩

theorem fibre (ho : Orth) (hl : LuoRudnickSarnakExponentBound) (hone : One) (hd : WeakTransferIffDataEq)
    (hiK : ∀ f : RamanujanSelberg.Form K, Sph f.φ → ∃ S : RamanujanSelberg.RealIsobaricSum ℚ, WeakInd f S)
    (hiM : ∀ f : RamanujanSelberg.Form M, Sph f.φ → ∃ S : RamanujanSelberg.RealIsobaricSum ℚ, WeakInd f S)
    (hbK : ∀ f : RamanujanSelberg.Form ℚ, Sph f.φ → ∃ S : RamanujanSelberg.RealIsobaricSum K, WeakBC f S)
    (hbM : ∀ f : RamanujanSelberg.Form ℚ, Sph f.φ → ∃ S : RamanujanSelberg.RealIsobaricSum M, WeakBC f S)
    (hA : ∀ π : RamanujanSelberg.Form K, Sph π.φ → ∃ (r : ℕ) (f : Fin r → RamanujanSelberg.Form M), (∀ i, Sph (f i).φ) ∧
      EqAtAlmostAllPlaces (formFamilySum f) (res M (cuspFormDatum π))) (P : RamanujanSelberg.Form M) (hP : Sph P.φ) :
    ∃ k, ∃ g : Fin k → RamanujanSelberg.Form K, ∀ π, Sph π.φ → ¬ Pair (res M (cuspFormDatum π)) (cuspFormDatum P) 0 → ∃ i, Pair.Near π (g i) := by
  obtain ⟨r1, q, hq, hqe⟩ := exists_form_family_ae_eq_induced hd hiM P hP
  choose rK G hG hGe using fun i => exists_formFamilySum_ae_res_of_weakBaseChange hd hbK (q i) (hq i)
  refine ⟨_, fun l => let s := (Fintype.equivFin (Σ i, Fin (rK i))).symm l; G s.1 s.2, fun π hπ hne => ?_⟩
  obtain ⟨r, f, hf, hfe⟩ := hA π hπ
  have hmem := (mem_iff ho hl hf (hasPowerSaving_res (hasPowerSaving_formDatum hl π hπ)) hfe hP).1 hne
  obtain ⟨rp, p, hp, hpe⟩ := exists_form_family_ae_eq_induced hd hiK π hπ
  choose d T hT hTe using fun j => exists_formFamilySum_ae_res_of_weakBaseChange hd hbM (p j) (hp j)
  obtain ⟨j, hj⟩ := (members ho hl hone hd hf hfe hpe hT hTe hP).1 hmem
  have h1 := cnt_adj ho hl hq (hT j) hP (hp j) hqe (hTe j)
  obtain ⟨i, hi⟩ := cnt_pos.1 (h1.symm ▸ hj)
  obtain ⟨d', T', hT', hT'e⟩ := exists_formFamilySum_ae_res_of_weakBaseChange hd hbK (p j) (hp j)
  have h2 : 0 < cnt T' π := by
    rw [← cnt_adj ho hl hp hT' hπ (hp j) hpe hT'e]
    exact cnt_pos.2 ⟨j, Eventually.of_forall fun _ _ _ => rfl⟩
  rw [cnt_ae ho hl hT' (hG i) (ae_trans hT'e (ae_trans (ae_symm (res_ae' (K := K) hi)) (ae_symm (hGe i)))) hπ] at h2
  obtain ⟨l, hl⟩ := cnt_pos.1 h2
  refine ⟨Fintype.equivFin (Σ i, Fin (rK i)) ⟨i, l⟩, ?_⟩
  dsimp only
  rw [Equiv.symm_apply_apply]
  exact ae_symm hl

end two
end ArtinGaloisProofs.BaseChangeFibres
