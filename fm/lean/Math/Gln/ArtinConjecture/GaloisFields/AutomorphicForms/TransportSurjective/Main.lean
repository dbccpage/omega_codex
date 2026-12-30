import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TransportSurjective.CochainFromFrame
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI

theorem ArtinGalois.HarmonicFormComparison.formTransportSurjective_holds : ArtinGalois.HarmonicFormComparison.FormTransportSurjective := by
  unfold ArtinGalois.HarmonicFormComparison.FormTransportSurjective
  intro B D j wt V _ _ σ ρi U Uw S f A M ι ev Yf tw hr hP k c hc hdeg
  obtain ⟨⟨-, hW, hE, hL, -⟩, -, hwt, hi, hev, hY, ht, -⟩ := hP
  obtain ⟨hU, -, -, hcp, -⟩ := hL
  obtain ⟨⟨heqK, -, hlev⟩, hsm⟩ := hc
  obtain ⟨φ, hφk, hφY⟩ := ArtinGaloisProofs.CochainSurjectivityFrame.coords hY hi
  let e := LinearEquiv.ofBijective ev hev.1
  have he : ∀ z, ev (e.symm z) = z := fun z => e.apply_symm_apply z
  let F : {P : Finset (ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n) // P.card = k} → RamanujanSelberg.G D.K D.N → V := fun P y =>
    (tw (ι.symm y))⁻¹ • e.symm (fun b => c (ι.symm y) (P.1, b))
  let ω : Alt D V k := ArtinGaloisProofs.CochainSurjectivityFrame.mkAlt k φ F
  have hω : ∀ (X : Fin k → ComplexLieAlgebraCoordinates D) (y : RamanujanSelberg.G D.K D.N), ω X y = ∑ P : {P : Finset (ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n) // P.card = k},
      (Matrix.of fun m m' => φ (X m) (P.1.orderEmbOfFin P.2 m')).det • F P y := fun X y => by
    simp only [ω, ArtinGaloisProofs.CochainSurjectivityFrame.mkAlt_apply, Finset.sum_apply, Pi.smul_apply]
  have hfr : ∀ (Q : Finset (ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n)) (hQ : Q.card = k) y,
      ω (fun m => Yf (Q.orderEmbOfFin hQ m)) y = F ⟨Q, hQ⟩ y := fun Q hQ y =>
    congrFun (ArtinGaloisProofs.CochainSurjectivityFrame.mkAlt_frame k φ F Yf hφY Q hQ) y
  have hk0 : ∀ X : Fin k → ComplexLieAlgebraCoordinates D, (∃ m, ∀ κ, X m (cj D κ) = X m κ) → ω X = 0 := by
    rintro X ⟨m, hm⟩
    exact ArtinGaloisProofs.CochainSurjectivityFrame.mkAlt_zero k φ F X m (hφk _ hm)
  refine ⟨⟨ω, hk0, ?_, ?_, ?_⟩, ?_⟩
  · intro X ℓ x
    simp only [hω, map_sum, map_smul, F, smul_eq_mul]
    exact ContDiff.sum fun P _ => contDiff_const.mul (ArtinGaloisProofs.CochainSurjectivityFrame.contDiff_main ht hi c hsm x
      ((ℓ.comp e.symm.toLinearMap).comp (LinearMap.funLeft ℂ ℂ fun b => (P.1, b))))
  · intro X u hu h x hh
    have hfin : adelicFinitePart D h = u := Units.ext (Matrix.ext fun a b => (hh a b).2)
    have h1 := ArtinGaloisProofs.CochainSurjectivityFrame.fst_one hi (ArtinGaloisProofs.CochainSurjectivityFrame.twc_eq_one_of_fst_eq_one fun a b => (hh a b).1)
    obtain ⟨v, ev', hχ⟩ := ArtinGaloisProofs.CochainSurjectivityFrame.lev_mem hi hU hu hfin h1
    rw [hω, hω]
    refine Finset.sum_congr rfl fun P _ => ?_
    have hx : ι.symm (x * h) = ι.symm x * (1, (v : AutomorphicCohomology.GfN D.K M.n)) := by rw [map_mul, ev']
    have hcx : c (ι.symm (x * h)) = c (ι.symm x) := by
      rw [hx]
      have := hlev v (ι.symm x)
      rw [hχ] at this
      show c ((ι.symm x).1 * 1, (ι.symm x).2 * (v : AutomorphicCohomology.GfN D.K M.n)) = _
      rw [mul_one]
      simpa using this
    simp only [F, hcx]
    rw [hx, ArtinGaloisProofs.CochainSurjectivityFrame.tw_mul ht, ArtinGaloisProofs.CochainSurjectivityFrame.tw_lev ht (fun w => (hcp w).2) v, mul_one]
  · intro κ hκ h hh
    let adL : ComplexLieAlgebraCoordinates D →ₗ[ℂ] ComplexLieAlgebraCoordinates D :=
      { toFun := ad D κ
        map_add' := fun X Y => funext fun l => by simp [ad, Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun r X => funext fun l => by simp [ad] }
    intro X x
    have hz : ((LinearMap.proj x : (RamanujanSelberg.G D.K D.N → V) →ₗ[ℂ] V).compAlternatingMap (ω.compLinearMap adL)) -
        ((ρi κ).comp (LinearMap.proj (x * h) : (RamanujanSelberg.G D.K D.N → V) →ₗ[ℂ] V)).compAlternatingMap ω = 0 := by
      refine ArtinGaloisProofs.CartanDecompositionInjectivity.alt_zero _ Yf (fun Z => ∀ ι', Z (cj D ι') = Z ι') ?_ (fun Z => ArtinGaloisProofs.CartanDecompositionInjectivity.decomp hY hi Z) ?_
      · intro X hX
        have h1 : ω (fun m => adL (X m)) = 0 := by
          obtain ⟨m, hm⟩ := hX
          refine hk0 _ ⟨m, fun ι' => ?_⟩
          show ad D κ (X m) (cj D ι') = ad D κ (X m) ι'
          simp only [ad, (hκ ι').1, hm ι']
        show ω (fun m => adL (X m)) x - ρi κ (ω X (x * h)) = 0
        rw [h1, hk0 X hX]
        simp
      · intro T hT
        show ω (fun m => ad D κ (Yf (T.orderEmbOfFin hT m))) x -
          ρi κ (ω (fun m => Yf (T.orderEmbOfFin hT m)) (x * h)) = 0
        rw [sub_eq_zero, hfr, hω]
        obtain ⟨e1, hK⟩ := ArtinGaloisProofs.CochainSurjectivityFrame.inK hi hκ hh
        set g := (ι.symm h).1 with hg
        have hκ' : κ = fun ι' => twistedInfiniteCoordinate D j ι' (ι (g, 1)) := by
          rw [← e1, MulEquiv.apply_symm_apply]
          exact funext fun ι' => (hh.2 ι').symm
        have hx : ι.symm (x * h) = ι.symm x * (g, 1) := by rw [map_mul, e1]
        have hdet : ∀ P : {P : Finset (ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n) // P.card = k},
            (Matrix.of fun m m' => φ (ad D κ (Yf (T.orderEmbOfFin hT m))) (P.1.orderEmbOfFin P.2 m')).det =
              ((UnitaryBaseChange.Lam ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).adp g) P.1 T : ℝ) : ℂ) := fun P => by
          rw [← ArtinGaloisProofs.CochainSurjectivityFrame.det_minor_eq_Lam ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).adp g) P.1 T P.2 hT]
          refine congrArg Matrix.det (Matrix.ext fun m m' => ?_)
          simp [ArtinGaloisProofs.CochainSurjectivityFrame.adY hi hY hκ hh, hφY, Pi.single_apply, ← hg]
        apply hev.1.1
        rw [hκ', ArtinGaloisProofs.CochainSurjectivityFrame.ev_K hW hE hwt hi hev g hK]
        rw [← hκ']
        simp only [hdet, map_sum, map_smul, F, he]
        rw [Matrix.mulVec_smul, hx, ArtinGaloisProofs.CochainSurjectivityFrame.tw_mul ht, ArtinGaloisProofs.CochainSurjectivityFrame.tw_K ht hK, mul_one]
        simp only [smul_comm _ (tw (ι.symm x))⁻¹, ← Finset.smul_sum]
        congr 1
        refine ArtinGaloisProofs.CochainSurjectivityFrame.sum_Lam_smul_eq_mulVec _ ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).adjointP_orthogonal g hK) _ _ _ ?_ (fun p hp => hdeg _ p hp) T hT
        have h2 : ι.symm x * (g, (1 : AutomorphicCohomology.GfN D.K M.n)) = ((ι.symm x).1 * g, (ι.symm x).2) :=
          Prod.ext rfl (mul_one _)
        rw [h2]
        exact heqK g hK (ι.symm x)
    exact sub_eq_zero.1 (AlternatingMap.congr_fun hz X)
  · funext y p
    show (if h : p.1.card = k then tw y * ev (ω (fun m => Yf (p.1.orderEmbOfFin h m)) (ι y)) p.2 else 0) = _
    split_ifs with h
    · rw [hfr]
      simp only [F, map_smul, he, MulEquiv.symm_apply_apply, Pi.smul_apply, smul_eq_mul]
      rw [← mul_assoc, mul_inv_cancel₀ (ArtinGaloisProofs.CochainSurjectivityFrame.tw_ne ht y), one_mul]
    · exact (hdeg y p h).symm
