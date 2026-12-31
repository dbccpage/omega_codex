import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BoundedParameters.LFactorPoles
import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.RanksAndTraces
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InductionLocalGlobal.InfinitelyManyPlaces
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Matrix
noncomputable section
namespace ArtinGaloisProofs.e_l1c
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate ArtinGalois.ConverseMainTheoremsReduction ArtinGalois.EL
open LocalCorrespondence (WD lf)

section wd
variable {x y : LocalCorrespondence.LF}

theorem tr_cast {n m : ℕ} (h : n = m) (V : WD x n) : (h ▸ V : WD x m).tr = V.tr := by subst h; rfl

theorem isRes_iso {e : LocalCorrespondence.Ext x y} {n : ℕ} {V V' : WD x n} {U : WD y n} (h : WD.IsRes e V U) (hi : V.Iso V') :
    WD.IsRes e V' U := by
  obtain ⟨X, hXN, hX⟩ := h
  obtain ⟨Y, hYN, hY⟩ := hi
  refine ⟨X * Y⁻¹, ?_, fun w' w hw => ?_⟩
  · have hY' : Y⁻¹.val * V'.N = V.N * Y⁻¹.val := by
      calc Y⁻¹.val * V'.N = Y⁻¹.val * (V'.N * Y.val) * Y⁻¹.val := by
              rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
        _ = V.N * Y⁻¹.val := by
              rw [hYN, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
    rw [Units.val_mul, ← Matrix.mul_assoc, hXN, Matrix.mul_assoc, Matrix.mul_assoc, hY']
  · have hY' : Y⁻¹.val * V'.ρ w = V.ρ w * Y⁻¹.val := by
      calc Y⁻¹.val * V'.ρ w = Y⁻¹.val * (V'.ρ w * Y.val) * Y⁻¹.val := by
              rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
        _ = V.ρ w * Y⁻¹.val := by
              rw [hY, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
    rw [Units.val_mul, ← Matrix.mul_assoc, hX w' w hw, Matrix.mul_assoc, Matrix.mul_assoc, hY']

theorem isRes_iso_cast {e : LocalCorrespondence.Ext x y} {n m l : ℕ} (hnm : n = m) (hnl : n = l) (V : WD x n) (V' : WD x m)
    (U : WD y l) (h1 : WD.IsRes e (hnl ▸ V : WD x l) U) (h5 : (hnm ▸ V : WD x m).Iso V') :
    WD.IsRes e ((hnm.symm.trans hnl) ▸ V' : WD x l) U := by
  subst hnm; subst hnl; exact isRes_iso h1 h5

theorem isSum_reindex {ι κ : Type} [Fintype ι] [Fintype κ] (e : κ ≃ ι) {d : ι → ℕ} (V : ∀ i, WD x (d i))
    (s : ι → ℂ) {n : ℕ} (U : WD x n) (h : WD.IsSum V s U) : WD.IsSum (fun k => V (e k)) (fun k => s (e k)) U := by
  obtain ⟨hn, j, hj, hN⟩ := h
  refine ⟨hn.trans (e.sum_comp d).symm, fun k => j (e k), ?_, fun k => hN (e k)⟩
  rw [← hj]; exact e.iSup_comp (g := fun i => LinearMap.range (j i).mulVecLin)

theorem tr_isSum (hR : ArtinGalois.FamilyRanksAndTraces.Ranks) {ι : Type} [Fintype ι] {d : ι → ℕ} (V : ∀ i, WD x (d i)) (s : ι → ℂ)
    {n : ℕ} (U : WD x n) (h : WD.IsSum V s U) : U.tr = ∑ i, (V i).tr * LocalCorrespondence.LF.nrm (s i) := by
  have h2 := isSum_reindex (Fintype.equivFin ι).symm V s U h
  have := (hR.2.2.1 x _ n _ _ _ U h2).2
  rw [this]
  exact (Fintype.equivFin ι).symm.sum_comp (fun i => (V i).tr * LocalCorrespondence.LF.nrm (s i))

theorem hom_tr_left (hWa : WDa) {n n' m : ℕ} (V : WD x n) (V' : WD x n') (U : WD x m) (h : V.tr = V'.tr) :
    hom V U = hom V' U := by
  have := (hWa x).2.2.2.1 1 1 m (fun _ => n) (fun _ => n') (fun _ => V) (fun _ => V') U (by simpa using h)
  simpa using this

theorem hom_symm (hWa : WDa) {n m : ℕ} (V : WD x n) (U : WD x m) : hom V U = hom U V :=
  ((hWa x).2.2.1 n m V U).1

theorem hom_tr_right (hWa : WDa) {n m m' : ℕ} (V : WD x n) (U : WD x m) (U' : WD x m') (h : U.tr = U'.tr) :
    hom V U = hom V U' := by
  rw [hom_symm hWa, hom_tr_left hWa U U' V h, hom_symm hWa]

theorem hom_tw {n m : ℕ} (V : WD x n) (U : WD x m) (s : ℂ) : hom (tw V s) (tw U s) = hom V U := by
  have hH : Hom (tw V s) (tw U s) = Hom V U := by
    ext M
    show (∀ w, (tw V s).ρ w * M = M * (tw U s).ρ w) ↔ ∀ w, V.ρ w * M = M * U.ρ w
    simp only [tw_ρ, Matrix.smul_mul, Matrix.mul_smul]
    exact forall_congr' fun w => (smul_right_injective _ (nrm_ne_zero s w)).eq_iff
  unfold hom; rw [hH]

theorem isOpen_normQuasiCharacter_eq_one_or_deg_ne_zero (t : ℂ) : IsOpen {w : x.W | normQuasiCharacter t w = 1 ∨ LocalCorrespondence.LF.deg w ≠ 0} := by
  have : {w : x.W | normQuasiCharacter t w = 1 ∨ LocalCorrespondence.LF.deg w ≠ 0} =
      {w | (x.q : ℂ) ^ ((LocalCorrespondence.LF.deg w : ℂ) * t) = 1 ∨ LocalCorrespondence.LF.deg w ≠ 0} := by
    ext w; simp [Units.ext_iff, LocalCorrespondence.LF.nrm]
  rw [this]; exact isOpen_deg (fun d => (x.q : ℂ) ^ ((d : ℂ) * t) = 1 ∨ d ≠ 0)

theorem mult_tr (hWa : WDa) (hWb : WDb) {n n' : ℕ} (V : WD x n) (V' : WD x n') (h : V.tr = V'.tr) (t : ℂ) :
    mult V (normQuasiCharacter t) = mult V' (normQuasiCharacter t) := by
  obtain ⟨c, -, hc⟩ := (hWb x).1 (normQuasiCharacter t) (isOpen_normQuasiCharacter_eq_one_or_deg_ne_zero t)
  rw [(hWb x).2.1 n V c _ hc, (hWb x).2.1 n' V' c _ hc, hom_tr_left hWa V V' c h]
end wd

section glue
variable {x : LocalCorrespondence.LF}

theorem bdd_of_mult (hWa : WDa) (hWb : WDb) (hR : ArtinGalois.FamilyRanksAndTraces.Ranks) {n l : ℕ} (V D : WD x n) (Y : WD x l)
    (hsm : SmallF V) (hD : V.IsDual D) (hY : V.IsTensorProductWD D Y) (hG : ∀ t : ℝ, 0 < t → mult Y (normQuasiCharacter (t : ℂ)) = 0) :
    Bdd V := by
  have pos : ∀ t : ℝ, 0 < t → hom V (tw V t) = 0 := by
    intro t ht
    rw [← (hWb x).2.2.1 n n l V (tw V t) (tw D (-t)) (tw Y (-t)) (tw_dual hD t) (isTensor_normTwist hY (-t)), mult_tw]
    exact hG t ht
  have key : ∀ t : ℝ, t ≠ 0 → hom V (tw V t) = 0 := by
    intro t ht
    rcases lt_or_gt_of_ne ht with hlt | hgt
    · rw [hom_symm hWa, ← hom_tw (tw V t) V (-(t : ℂ))]
      have htr : (tw (tw V t) (-(t : ℂ))).tr = V.tr := by
        funext w; rw [tw_tr, tw_tr]; simp only [Pi.mul_apply]
        rw [mul_assoc, nrm_neg_mul, mul_one]
      rw [hom_tr_left hWa _ V _ htr]
      have := pos (-t) (by linarith)
      simpa using this
    · exact pos t hgt
  rw [((hWb x).2.2.2.2.2.1 n V hsm).2]
  intro t U ht hU
  have htr : U.tr = (tw V t).tr := by
    rw [tr_isSum hR _ _ U hU, tw_tr]; simp
  rw [hom_tr_right hWa V U (tw V t) htr]
  exact key t ht

theorem bdd_cast {n m : ℕ} (h : n = m) (V : WD x n) (hV : Bdd V) : Bdd (h ▸ V : WD x m) := by subst h; exact hV

theorem bdd_uncast {n m : ℕ} (h : n = m) (V : WD x n) (hV : Bdd (h ▸ V : WD x m)) : Bdd V := by subst h; exact hV
end glue

section fam
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem bdd_res_fam (hS : LocalCorrespondence.LocalDataNonempty) {φ : Fam F} {θ : Fam K} (h : Res φ θ) (w : RamanujanSelberg.Pl K)
    (hb : Bdd (φ.fin (w.under (𝓞 F)))) : Bdd (θ.fin w) := by
  obtain ⟨hn, hfin, -⟩ := h
  obtain ⟨e, he⟩ := hS.2.2 F K w
  exact bdd_res (fun e w' => (hS.2.1 _ _ e w').exists) (hfin w e he) (bdd_cast hn _ hb)

theorem bdd_dual_fam {φ ψ : Fam F} (h : Dual φ ψ) (v : RamanujanSelberg.Pl F) (hb : Bdd (φ.fin v)) : Bdd (ψ.fin v) := by
  obtain ⟨hn, hfin, -⟩ := h
  exact bdd_dual (hfin v) (bdd_cast hn _ hb)

theorem bounded_tensor_family {φ ψ η : Fam F} (h : IsTensorFamily₃ φ ψ η) (v : RamanujanSelberg.Pl F) (h1 : Bdd (φ.fin v)) (h2 : Bdd (ψ.fin v)) :
    Bdd (η.fin v) := bounded_tensor₂ (h.1 v) h1 h2

theorem mult_ind_zero (hS : LocalCorrespondence.LocalDataNonempty) (hWc : WDc) (H : Fam K) (Z : Fam F) (hI : Ind H Z) (v : RamanujanSelberg.Pl F)
    (hB : ∀ u : RamanujanSelberg.Pl K, u.under (𝓞 F) = v → Bdd (H.fin u)) (t : ℝ) (ht : 0 < t) :
    mult (Z.fin v) (normQuasiCharacter (t : ℂ)) = 0 := by
  by_contra hne
  obtain ⟨Φ, hΦ⟩ := (hS.1 (lf v)).2.2
  obtain ⟨k, hk⟩ := inverse_lFactor_zero_of_mult_ne_zero (Z.fin v) t Φ hΦ hne
  haveI := ArtinGaloisProofs.e_e51.finite_over (F := F) (K := K) v
  letI := Fintype.ofFinite {u : RamanujanSelberg.Pl K // u.under (𝓞 F) = v}
  let E := Fintype.equivFin {u : RamanujanSelberg.Pl K // u.under (𝓞 F) = v}
  have hex : ∀ u : {u : RamanujanSelberg.Pl K // u.under (𝓞 F) = v}, ∃ e : LocalCorrespondence.Ext (lf v) (lf u.1), e.Over := by
    rintro ⟨u, hu⟩; obtain ⟨e, he⟩ := hS.2.2 F K u; subst hu; exact ⟨e, he⟩
  choose e he using hex
  have hInd := hI.1 v (Fin _) E.symm (fun i => e (E.symm i)) (fun i => he _)
  have hL := (hWc (lf v) _ _ (fun i => lf (E.symm i).1) (fun i => e (E.symm i)) H.n
    (fun i => H.fin (E.symm i).1) (Z.fin v) hInd).2.2
  choose Ψ hΨ using fun i => (hS.1 (lf (E.symm i).1)).2.2
  rw [hL Φ Ψ _ hΦ hΨ, Finset.prod_eq_zero_iff] at hk
  obtain ⟨i, -, hi⟩ := hk
  have := re_eq_zero_of_inverse_lFactor_zero _ (hB _ (E.symm i).2) _ _ hi
  simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.natCast_re] at this
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  linarith
end fam
end ArtinGaloisProofs.e_l1c
