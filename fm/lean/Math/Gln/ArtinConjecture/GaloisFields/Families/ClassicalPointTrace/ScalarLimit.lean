import Gln.ArtinConjecture.GaloisFields.Families.ClassicalPointTrace.PaddedMatrices
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise TensorProduct
noncomputable section
namespace ArtinGaloisProofs.F8t_cl
open ArtinGalois.Fam ArtinGalois.Fam.F8t_cl ArtinGalois.Fam.F8_trace
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal)
set_option genInjectivity false
set_option genSizeOf false
set_option maxHeartbeats 800000
variable {B : Base} {D : Datum B} {c : Coef B}

theorem key [CanP] (hUp : Up) (hO : CoefficientRingProperties) (hSa : WeightRingProperties) (hH : ConvergentSequencesHensel) (hCh : BreveLevelCharacterProperties) (hL : ChainRelationOfCohomologyAction) (hM : CohomologyActionOfChainRelation)
    (hBc : ArtinGalois.Fam.F8t_gen.UnobstructedFieldExtension) {H : Type} (C : Cx D c H) (h0 : C.FamilyComplexHypotheses) {φ0 : RamanujanSelberg.G D.K D.N → ℂ}
    (𝓕 : FamilyThroughAnchor C.loci φ0) (Λ : PB D c →+* SrW D c) (hLA : LimAt 𝓕 Λ) (m : ℕ) (hβ : D.β = m + 1)
    (U : ∀ n, Matrix (Fin (C.rk n (m + 1))) (Fin (C.rk n (m + 1))) (Sbr D c n)) (hU : Scalar C.loci m U)
    (χ : Arith D) (x : 𝓕.TT →+* Ql B.p) (X : 𝓕.HeckeRingScalarExtension →+* PadicComplexUltrapower B.p) (hCl : 𝓕.Cl χ x) (hExt : 𝓕.Ext x X)
    (Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ) (z : ℕ → ℂ_[B.p]) (hAp : 𝓕.Appr χ x Fs)
    (hz : ∀ᶠ n in NatHyperfilter₂, ActsBy C.loci m n (U n) χ (Fs n) (z n)) :
    ∃ w, ArtinSoluble.Ultra.HasLim z w ∧ ActsAt C.loci m (ptW 𝓕 X) (opAt 𝓕 Λ m U X) w := by
  classical
  let y0 : bT D c →+* Ql B.p := x.comp 𝓕.πT
  have hG : C.Good y0 := hCl.1
  have hχ : IsOfFinOrder χ.μ := hCl.2.1
  obtain ⟨f, hfe, hf⟩ := hAp.2.1
  have hOv : LiesOverCharacter χ y0 := by
    refine ⟨x.comp (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT), hCl.2.2, fun s x' hs => ?_⟩
    show x (algebraMap _ _ (𝓕.π (levelwiseAlgebraMap D c s))) = x (algebraMap _ _ (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.A x'))
    rw [𝓕.compat s x' hs]
  have hocc : ∀ᶠ n in NatHyperfilter₂, EvS χ n ((f n).comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n))) ∧
      C.OccursInDegree D.β ((f n).comp (prT D c n)) := by
    filter_upwards [hfe] with n hn
    exact ⟨hn.2.1, (h0.form n χ (Fs n) (f n) _ hχ hn.1 (sph_of_form hn.1) hn.2 rfl).2.1⟩
  obtain ⟨A', _, s', θ, e, r, rD, dD, f', g, hSm, σ, ybX, hσf, hybX, hconv, hrD, hrank⟩ :=
    setup hUp hH hBc C h0 m hβ χ hχ y0 hG hOv f hf hocc
  obtain ⟨hex, hcohA, -, hfin⟩ := hCh hO hSa B D c χ
  obtain ⟨χ1, hμ1, hδ1, -⟩ := (hSa B D c).2.2.2.1 1 1
    (isOfFinOrder_iff_pow_eq_one.2 ⟨1, one_pos, by simp⟩) (isOfFinOrder_iff_pow_eq_one.2 ⟨1, one_pos, by simp⟩)
  have hex1 := (hCh hO hSa B D c χ1).1
  have h1μ : ∀ n : ℕ, χ1.μ ^ (B.p ^ n) = 1 := fun n => by rw [hμ1]; ext g; simp
  have h1δ : ∀ n : ℕ, χ1.δ ^ (B.p ^ n) = 1 := fun n => by rw [hδ1]; ext g; simp
  let en : ∀ n, Sbr D c n →+* ℂ_[B.p] := fun n =>
    if h : χ.μ ^ (B.p ^ n) = 1 ∧ χ.δ ^ (B.p ^ n) = 1 then (hex n h.1 h.2).choose
    else (hex1 n (h1μ n) (h1δ n)).choose
  have hen : ∀ᶠ n in NatHyperfilter₂, IsEvalByCharacter χ n (en n) := by
    filter_upwards [hfin hχ] with n hn
    have e1 : en n = (hex n hn.1 hn.2).choose := dif_pos hn
    rw [e1]
    exact (hex n hn.1 hn.2).choose_spec
  have hcoh : ∀ᶠ n in NatHyperfilter₂, ∀ s, en n (toBreveLevelRing D c n s) =
      algebraMap (Ql B.p) ℂ_[B.p] (f n (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) s)) := by
    filter_upwards [hen, hfe] with n hn hn2
    exact hcohA n (en n) ((f n).comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n))) hn hn2.2.1
  have hLA' := hLA χ x X en hCl hExt hen
  have hyX : ptW 𝓕 X = (cstQ B.p).comp y0 := by
    ext t
    exact hExt.1 (𝓕.πT t)
  let ybU : A' →+* PadicComplexUltrapower B.p := (cstQ B.p).comp ybX
  have hyt : ptW 𝓕 X = ybU.comp θ := by rw [hyX, ← hybX]; rfl
  have hXX : ptW 𝓕 X (ind {n | ∀ i, C.rk n i = r i}) = 1 := by
    rw [hyt, RingHom.comp_apply, ← levelwiseAlgebraMap_indicator, ← RingHom.comp_apply θ, hSm.2.1, hSm.1, map_one]
  have hXr : ∀ i, rankAtPoint (ptW 𝓕 X) (fun n => C.rk n i) = r i := fun i =>
    rankAtPoint_eq_of_indicator _ _ _ (ind_one_of_sub _ (Y := {n | C.rk n i = r i}) (fun n (hn : ∀ i, C.rk n i = r i) => hn i) hXX)
  have hrk' : ∀ᶠ n in NatHyperfilter₂, ∀ i, C.rk n i = rankAtPoint (ptW 𝓕 X) (fun n => C.rk n i) := by
    filter_upwards [hrank] with n hn i
    rw [hn, hXr]
  have hMid := isMid_X C 𝓕 Λ m U X y0 hyX f hf en hLA' hcoh hrk' (hU.mono fun n hn => hn.1)
  have hlev : ∀ᶠ n in NatHyperfilter₂, ∃ hrn : C.rk n (m + 1) = r (m + 1),
      (g (m + 1)).map ((algebraMap (Ql B.p) ℂ_[B.p]).comp (σ n)) *
        ((U n).map (en n)).submatrix (Fin.cast hrn.symm) (Fin.cast hrn.symm) *
        (f' (m + 1)).map ((algebraMap (Ql B.p) ℂ_[B.p]).comp (σ n)) = z n • 1 := by
    filter_upwards [hσf, hz, hen, hfe, hcoh, hrank] with n h1 h2 h3 h4 h5 h6
    exact ⟨h6 (m + 1), lvl_stage hL C m hSm n (σ n) (f n) h1 (U n) χ (Fs n) (z n) h2 (en n) h3 h4.2 h5 (h6 (m + 1))⟩
  let Upad : ℕ → Matrix (Fin (r (m + 1))) (Fin (r (m + 1))) ℂ_[B.p] := fun n k l => en n (paddedEntry U k l n)
  let Mn : ℕ → Matrix (Fin (rD (m + 1))) (Fin (rD (m + 1))) ℂ_[B.p] := fun n =>
    (g (m + 1)).map ((algebraMap (Ql B.p) ℂ_[B.p]).comp (σ n)) * Upad n *
      (f' (m + 1)).map ((algebraMap (Ql B.p) ℂ_[B.p]).comp (σ n))
  let MX : Matrix (Fin (rD (m + 1))) (Fin (rD (m + 1))) (PadicComplexUltrapower B.p) := (g (m + 1)).map ybU *
    Matrix.reindex (finCongr (hXr (m + 1))) (finCongr (hXr (m + 1))) (opAt 𝓕 Λ m U X) * (f' (m + 1)).map ybU
  have hyb : ∀ a, ArtinSoluble.Ultra.HasLim (fun n => algebraMap (Ql B.p) ℂ_[B.p] (σ n a)) (ybU a) :=
    fun a => hasLim_algebraMap_of_tendsto (hconv a)
  have hUl : ∀ k l, ArtinSoluble.Ultra.HasLim (fun n => Upad n k l)
      (Matrix.reindex (finCongr (hXr (m + 1))) (finCongr (hXr (m + 1))) (opAt 𝓕 Λ m U X) k l) :=
    fun k l => hLA' (paddedEntry U k l)
  have hlim : ∀ i j, ArtinSoluble.Ultra.HasLim (fun n => Mn n i j) (MX i j) :=
    hasLim_matrix_mul _ _ _ _ (hasLim_matrix_mul _ _ _ _ (fun i j => hyb _) hUl) (fun i j => hyb _)
  have hMn : ∀ᶠ n in NatHyperfilter₂, Mn n = z n • 1 := by
    filter_upwards [hlev] with n hn
    obtain ⟨hrn, hn⟩ := hn
    have hUp : Upad n = ((U n).map (en n)).submatrix (Fin.cast hrn.symm) (Fin.cast hrn.symm) := by
      ext k l
      show en n (paddedEntry U k l n) = en n (U n (Fin.cast hrn.symm k) (Fin.cast hrn.symm l))
      simp only [paddedEntry]
      rw [dif_pos ⟨by rw [hrn]; exact k.2, by rw [hrn]; exact l.2⟩]
      rfl
    show (g (m + 1)).map ((algebraMap (Ql B.p) ℂ_[B.p]).comp (σ n)) * Upad n *
      (f' (m + 1)).map ((algebraMap (Ql B.p) ℂ_[B.p]).comp (σ n)) = _
    rw [hUp]
    exact hn
  have hdiag : ∀ i j, ArtinSoluble.Ultra.HasLim (fun n => Mn n i j) (if i = j then MX ⟨0, hrD⟩ ⟨0, hrD⟩ else 0) := by
    intro i j
    have h0' := hlim ⟨0, hrD⟩ ⟨0, hrD⟩
    by_cases hij : i = j
    · rw [if_pos hij]
      refine h0'.congr ?_
      filter_upwards [hMn] with n hn
      rw [hn, hij]
      simp
    · rw [if_neg hij]
      refine ArtinSoluble.Ultra.HasLim.zero.congr ?_
      filter_upwards [hMn] with n hn
      rw [hn]
      simp [hij]
  have hzl : ArtinSoluble.Ultra.HasLim z (MX ⟨0, hrD⟩ ⟨0, hrD⟩) := by
    refine (hlim ⟨0, hrD⟩ ⟨0, hrD⟩).congr ?_
    filter_upwards [hMn] with n hn
    rw [hn]
    simp
  have hMX : MX = MX ⟨0, hrD⟩ ⟨0, hrD⟩ • 1 := by
    ext i j
    rw [ArtinSoluble.Ultra.HasLim.unique (hlim i j) (hdiag i j), Matrix.smul_apply, Matrix.one_apply]
    split_ifs <;> simp
  refine ⟨MX ⟨0, hrD⟩ ⟨0, hrD⟩, hzl, ?_⟩
  have hfin := hM B D c H C m A' s' θ e r rD dD f' g hSm (PadicComplexUltrapower B.p) ybU (ptW 𝓕 X) hyt (opAt 𝓕 Λ m U X)
    (MX ⟨0, hrD⟩ ⟨0, hrD⟩) hMid (hXr (m + 1)) hMX
  intro xv hxv
  refine ⟨(e.map fun p : bT D c × A' => (p.1, ybU p.2) : List (bT D c × PadicComplexUltrapower B.p)), ?_, ?_⟩
  swap
  · exact hfin xv hxv
  have h1 := congrArg ybU hSm.2.2.1
  rw [map_list_sum, List.map_map, map_one] at h1
  have h2 : ((e.map fun p : bT D c × A' => (p.1, ybU p.2)).map fun p => p.2 * ptW 𝓕 X p.1).sum =
      (List.map (⇑ybU ∘ fun p => p.2 * θ p.1) e).sum := by
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun p _ => ?_
    simp only [Function.comp_apply, map_mul, hyt, RingHom.comp_apply]
  rw [h2, h1]
  exact one_ne_zero

end ArtinGaloisProofs.F8t_cl
