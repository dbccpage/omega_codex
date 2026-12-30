import Gln.ArtinConjecture.GaloisFields.Families.FamilyThroughPoint.PointOverBase
set_option autoImplicit false
open NumberField Filter Matrix Topology
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.f2_21xa
open ArtinGalois.Fam
open DworkFamily.St (Ql AbsGaloisRat Gal)
variable {B : Base} {D : Datum B} {c : Coef B} {H : Type}

theorem overS_of_isOldFormLimitPoint (hS : WeightRingProperties) {χ : Arith D} {φ : RamanujanSelberg.G D.K D.N → ℂ} {y : bT D c →+* Ql B.p}
    (hy : IsOldFormLimitPoint χ y φ) (hμ : IsOfFinOrder χ.μ) : LiesOverCharacter χ y := by
  obtain ⟨-, -, hch, -⟩ := hS B D c
  obtain ⟨⟨fS, hfS, -⟩, hlev⟩ := hch χ
  refine ⟨fS, hfS, fun s x hsx => ?_⟩
  obtain ⟨-, f, hf, hlim⟩ := hy
  refine tendsto_nhds_unique (hlim (levelwiseAlgebraMap D c s)) ((tend hμ hfS hsx).congr' ?_)
  filter_upwards [hf] with n hn
  exact ((hlev n hn.1.2.1).2 fS ((f n).comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n))) hfS hn.2.1 (s n)).symm

theorem in_rn_unique {w : RamanujanSelberg.Pl D.K} {n n' : ℕ} (h : D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w) (h' : D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n') w) : n = n' := by
  obtain ⟨v, hv, hov⟩ := h
  obtain ⟨v', hv', hov'⟩ := h'
  by_cases h0 : n = 0
  · simp [Datum.AuxiliaryPlaceSet₂, h0] at hv
  by_cases h0' : n' = 0
  · simp [Datum.AuxiliaryPlaceSet₂, h0'] at hv'
  simp only [Datum.AuxiliaryPlaceSet₂, h0, h0', if_false, Set.mem_range] at hv hv'
  obtain ⟨i, rfl⟩ := hv
  obtain ⟨i', rfl⟩ := hv'
  have e : D.q i n = D.q i' n' := IsDedekindDomain.HeightOneSpectrum.ext
    (((ArtinGaloisProofs.LevelGaloisStability.ov_iff_asIdeal_eq_dn D.hFK w _).1 hov).trans ((ArtinGaloisProofs.LevelGaloisStability.ov_iff_asIdeal_eq_dn D.hFK w _).1 hov').symm)
  exact (Prod.ext_iff.1 (D.hq (a₁ := (i, n)) (a₂ := (i', n')) e)).2

theorem ev_notin (w : RamanujanSelberg.Pl D.K) : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ¬ D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w :=
  (Set.Subsingleton.finite fun _ hn _ hn' => in_rn_unique hn hn').compl_mem_hyperfilter

theorem s0_finite : {w : RamanujanSelberg.Pl D.K | D.LiesAbovePlaceSet₂ (↑D.S0) w}.Finite := by
  refine (D.S0.finite_toSet.biUnion fun v _ => ArtinGaloisProofs.NebentypusDeterminant.finite_places_over₂ (D := D) v).subset ?_
  rintro w ⟨v, hv, hov⟩
  exact Set.mem_biUnion hv hov

theorem sysF_of_isOldFormLimitPoint {χ : Arith D} {φ : RamanujanSelberg.G D.K D.N → ℂ} {y : bT D c →+* Ql B.p} (hy : IsOldFormLimitPoint χ y φ) :
    IsEigensystemOfCuspForm φ (eigensystemAtPoint y) := by
  obtain ⟨⟨h0, -⟩, f, hf, hlim⟩ := hy
  filter_upwards [s0_finite.compl_mem_cofinite] with w hw
  have hw0 : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ 0) w := by
    rintro ⟨v, hv, hov⟩
    rcases hv with hv | hv
    · exact hw ⟨v, hv, hov⟩
    · simp [Datum.AuxiliaryPlaceSet₂] at hv
  obtain ⟨-, ψ, hψ, hne, a, ha⟩ := h0.2.2.2.1 w hw0
  refine ⟨a, ⟨ψ, hψ, hne, ha⟩, fun j hj hjN => ?_⟩
  refine tendsto_nhds_unique (hlim (heckeOperatorFamily w j)) (tendsto_const_nhds.congr' ?_)
  filter_upwards [hf, ev_notin w] with n hn hnr
  have hn' : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w := by
    rintro ⟨v, hv, hov⟩
    rcases hv with hv | hv
    · exact hw ⟨v, hv, hov⟩
    · exact hnr ⟨v, hv, hov⟩
  have e : (heckeOperatorFamily w j : bT D c) n = T D c n ⟨w, hn'⟩ j := by
    unfold heckeOperatorFamily; exact dif_pos hn'
  show _ = f n ((heckeOperatorFamily w j : bT D c) n)
  rw [e]
  exact (hn.2.2 ⟨w, hn'⟩ j a hj hjN ⟨ψ, hψ, hne, ha⟩).symm

theorem good_of_anchor (h61 : OccurringPointsClosed) (h72 : FiniteOrderPointLemma) (hS : WeightRingProperties) (C : Cx D c H) (hC : C.FamilyComplexHypotheses) (hgal : D.IsGal)
    {χ0 : Arith D} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (hA : Anchor χ0 φ0) (hsph : ArtinGalois.Aut.Sph φ0)
    {y0 : bT D c →+* Ql B.p} (hy : IsOldFormLimitPoint χ0 y0 φ0) : C.Good y0 := by
  obtain ⟨hinv, hold, hμ, hδ, hna, -⟩ := hA
  have hov := overS_of_isOldFormLimitPoint hS hy hμ
  have hocc : C.OccursInDegree D.β y0 := ArtinGaloisProofs.F8F_rec.occ_beta_of_limOf C h61 hC χ0 y0 (fun _ => φ0) hμ hy.2
  obtain ⟨-, -, h3⟩ := h72 B D c H C hC χ0 y0 hδ hμ hov hocc
  exact (h3 φ0 hold.1.1 hsph (sysF_of_isOldFormLimitPoint hy)).2.2.2.2 hgal hinv hold hna

theorem anchorFamilyExistsUnique_core (hS : WeightRingProperties) (h61 : OccurringPointsClosed) (h64 : SimplePointIdealCorollary) (h65 : FamilyRecognition) (h72 : FiniteOrderPointLemma)
    (C : Cx D c H) (hC : C.FamilyComplexHypotheses) (hgal : D.IsGal) {χ0 : Arith D} {φ0 : RamanujanSelberg.G D.K D.N → ℂ}
    (hA : Anchor χ0 φ0) (hsph : ArtinGalois.Aut.Sph φ0) (hO : ContainsEigenvalues c χ0 φ0)
    (y0 : bT D c →+* Ql B.p) (hy0 : IsOldFormLimitPoint χ0 y0 φ0) :
    ∃ Z : Cmp D c, IsLocalFiniteAnchorFamily C χ0 φ0 Z ∧ ∀ Z' : Cmp D c, IsLocalFiniteAnchorFamily C χ0 φ0 Z' → RingHom.ker Z'.π = RingHom.ker Z.π := by
  obtain ⟨-, ⟨l, hls, hl⟩, -⟩ := hS B D c
  exact exists_unique_fam l hl hls h64 h65 C hC y0 hy0 (good_of_anchor h61 h72 hS C hC hgal hA hsph hy0)
    (overS_of_isOldFormLimitPoint hS hy0 hA.2.2.1) hO.1

end ArtinGaloisProofs.f2_21xa
