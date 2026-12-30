import Gln.ArtinConjecture.GaloisFields.Families.ArithmeticPoints.PointBounds
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical
noncomputable section
open ArtinGalois.Fam ArtinGalois.Fam.HeckePolysInterpolate ArtinGalois.Fam.HeckePointsOverArithmetic
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob)

theorem ArtinGalois.Fam.HeckePointsOverArithmetic.pDet_holds : ArtinGalois.Fam.HeckePointsOverArithmetic.HeckeRootProductIsDeterminant := by
  unfold ArtinGalois.Fam.HeckePointsOverArithmetic.HeckeRootProductIsDeterminant
  intro _ hFrob hUp hIns hO hS hPartsDef4 hF h10 hdesc hform B D A c hOK hS0 hV hconj K2 _ h2 L hK2 hMid hsm
    𝔊1 φ1 𝓕1 𝔊2 φ2 𝓕2 hd1 hd2 ho1 ho2 f α j hj hBC hαinj hαS hαH η e y hη he hy
  obtain ⟨S, hr, hSat⟩ := ArtinGaloisProofs.HeckePointsOverArithmetic.iso_point hUp hF hO hS h10 D A c hS0 hconj K2 h2 L hsm 𝔊1 φ1 𝓕1 𝔊2 φ2 𝓕2
    f α j hj hBC hαS η e y hη he hy
  have hMidK : A.Mid D.K := by
    obtain ⟨⟨-, σ, hσ, hc, hω⟩, -⟩ := hMid
    exact ⟨⟨kF_le D, σ, ((hK2 σ).1 hσ).1, hc, hω⟩, le_sup_left⟩
  obtain ⟨x1, hx1b, hx1⟩ := ArtinGaloisProofs.DeterminantAtArithmeticPoints.origin hUp hF hS hdesc h10 A c hMidK hS0 𝓕1 hd1 ho1
  obtain ⟨hyc, hyb⟩ := ArtinGaloisProofs.DeterminantAtArithmeticPoints.y_facts hUp hF hO hS A c K2 h2 L hsm 𝓕1 𝓕2 f α j hj hBC hαS η e y he hy
  obtain ⟨hloc, -⟩ := ArtinGaloisProofs.DeterminantAtArithmeticPoints.tt_facts hUp hF 𝓕1
  have h2n : ‖(2 : Ql B.p)‖ = 1 := ArtinGaloisProofs.DeterminantAtArithmeticPoints.two_norm (by have := B.h7; omega)
  have hfin := ArtinGaloisProofs.HeckePointsOverArithmetic.p_finite (B := B) D.K
  filter_upwards [hFrob B D A K2 h2 hK2, hfin.eventually_cofinite_notMem] with w hwF hwp P g hL hfr
  obtain ⟨a, hSa, ha⟩ := hSat w hwp
  have hcard : Multiset.card a = B.p := (ArtinGaloisProofs.HeckePointsOverArithmetic.card_eq_rank_of_isobaric_satake S hSa).trans hr
  obtain ⟨w', hLw', hs1, hs2⟩ := hwF P g hL hfr
  have hw' := ArtinGaloisProofs.HeckePointsOverArithmetic.not_p_of_lies hLw' hL hwp
  have hgK : g⁻¹ ∈ Gal D.K := inv_mem hfr.1
  set δ := (IR A η g⁻¹).det with hδ
  set q := B.iC.symm a.prod with hq
  have hyu : y ((𝓕1.FamilyHeckePolynomial fun _ => w).coeff B.p) = (-1) ^ B.p * q := by
    rw [← Polynomial.coeff_map, ha]
    have h0 := ArtinGaloisProofs.HeckePolysInterpolate.hp_coeff B a
    rwa [hcard] at h0
  have hsq : q ^ 2 = δ ^ 2 := by
    have key : ∀ (k : ℕ) (g' : AbsGaloisRat), LiesOverWithResidueDegree w' w k → IsFrob K2 P g' → q ^ k = (IR A η g'⁻¹).det := by
      intro k g' hov hfr'
      have h := ArtinGaloisProofs.HeckePointsOverArithmetic.k2_rel D A c hS0 hV K2 h2 hK2 L 𝓕1 𝓕2 f α hBC hαH η e y he hy w' w k a P g'
        hw' hov hLw' hfr' ha hcard
      have h3 := congrArg (fun r => r.coeff B.p) h
      rw [ArtinGaloisProofs.DeterminantAtArithmeticPoints.coeff_pow a k hcard, ArtinGaloisProofs.HeckePolysInterpolate.charpolyRev_coeff] at h3
      exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) h3
    rcases A.ωpm g with hω | hω
    · obtain ⟨hf1, hov⟩ := hs1 hω
      have h1 := key 1 g hov hf1
      rw [pow_one] at h1
      rw [h1]
    · obtain ⟨hf2, hov⟩ := hs2 hω
      have h1 := key 2 (g ^ 2) hov hf2
      rw [h1, ← inv_pow]
      have hg : g⁻¹ ∈ Gal D.kF := IntermediateField.fixingSubgroup_antitone (kF_le D) hgK
      show (ArtinGalois.Data.IndRep A.t (D.kF ⊔ A.M) (A.psiEta η) (g⁻¹ ^ 2)).val.det = _
      rw [ArtinGaloisProofs.DescentsExistUnique.indRep_pow A hη hg 2, Matrix.det_pow]
  set o1 : c.O := ArtinSoluble.Iwasawa.aug c.O A.Wax (A.InducedAxisMatrix c g⁻¹).det with ho1d
  have hdet1 : (IR A 1 g⁻¹).det = (o1 : Ql B.p) := ArtinGaloisProofs.DeterminantAtArithmeticPoints.det_one A c hV hgK
  have hdet : δ = e (A.InducedAxisMatrix c g⁻¹).det := by
    rw [hδ]
    show (ArtinGalois.Data.IndRep A.t (D.kF ⊔ A.M) (A.psiEta η) g⁻¹).val.det = _
    rw [ArtinGaloisProofs.HeckePolysInterpolate.indRep_val A c hV he hgK,
      show (A.InducedAxisMatrix c g⁻¹).map e = e.mapMatrix (A.InducedAxisMatrix c g⁻¹) from rfl, ← RingHom.map_det]
  have hclose : ‖δ - o1‖ < 1 := by rw [hdet]; exact ArtinGaloisProofs.DeterminantAtArithmeticPoints.e_close hO A c e he.1 _
  have ho1n : ‖(o1 : Ql B.p)‖ = 1 := by
    obtain ⟨⟨_, _, -, -, hu, -⟩, -⟩ := hO B c
    exact (hu o1).1 ((ArtinGaloisProofs.DescentMatchAlmostAll.det_unit A c hV hgK).map _)
  have hx1u := hx1 w P g hwp hL hfr
  set t : 𝓕1.TT := (𝓕1.FamilyHeckePolynomial fun _ => w).coeff B.p -
    @algebraMap _ _ _ _ (FamilyThroughAnchor.instAlgebraTwistedAdjointStarRingT 𝓕1) (algebraMap c.O _ ((-1) ^ B.p * o1)) with ht
  have hx1t : x1 t = 0 := by
    rw [ht, map_sub, hx1u, hx1b, AlgHom.commutes, hdet1]
    simp
  have hnu : ¬ IsUnit t := fun hu => by
    have h0 := hu.map x1
    rw [hx1t] at h0
    exact not_isUnit_zero h0
  have hyt := ArtinGaloisProofs.DeterminantAtArithmeticPoints.small_of_nonunit y hyb t hnu
  rw [ht, map_sub, hyu, hyc] at hyt
  have hqc : ‖q - o1‖ < 1 := by
    have e1 : (-1 : Ql B.p) ^ B.p * q - (((-1) ^ B.p * o1 : c.O) : Ql B.p) = (-1) ^ B.p * (q - o1) := by
      push_cast; ring
    rw [e1, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at hyt
    exact hyt
  have hqδ := ArtinGaloisProofs.DeterminantAtArithmeticPoints.eq_of_sq h2n ho1n hsq hqc hclose
  rw [Polynomial.coeff_map, hyu, hqδ]
