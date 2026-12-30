import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TransportSurjective.MaximalCompact
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FormTransport.AdelicIdentification
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator Topology
noncomputable section
namespace ArtinGaloisProofs.CochainSurjectivityFrame
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
variable {B : Base} {D : Datum B} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
  {S : Set (RamanujanSelberg.Pl D.K)} {A : RamanujanSelberg.Pl D.K → Multiset ℂ}
variable {j : DworkFamily.St.Qb →+* ℂ} {M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A}
  {ι : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n ≃* RamanujanSelberg.G D.K D.N} {Yf : ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n → ComplexLieAlgebraCoordinates D}

theorem linearIndependent_Yv (n : ℕ) : LinearIndependent ℂ (Sy.HermitianBasisMatrix₂ (n := n)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hc' : ∑ i, starRingEnd ℂ (c i) • Sy.HermitianBasisMatrix₂ i = (0 : Matrix (Fin n) (Fin n) ℂ) := by
    have := congrArg Matrix.conjTranspose hc
    simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Sy.hermitian_conjTranspose_Yv, Matrix.conjTranspose_zero] at this
    exact this
  have hre : ∀ r : Sy.ιP n → ℝ, (∑ i, (r i : ℂ) • Sy.HermitianBasisMatrix₂ i = (0 : Matrix (Fin n) (Fin n) ℂ)) → ∀ i, r i = 0 := by
    intro r hr i
    refine Fintype.linearIndependent_iff.1 (Sy.bP n).toBasis.linearIndependent r ?_ i
    apply Subtype.ext
    simp only [OrthonormalBasis.coe_toBasis, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, ZeroMemClass.coe_zero]
    have hr' : ∑ q, r q • Sy.HermitianBasisMatrix₂ q = (0 : Matrix (Fin n) (Fin n) ℂ) :=
      (Finset.sum_congr rfl fun q _ => RCLike.real_smul_eq_coe_smul (K := ℂ) _ _).trans hr
    simp only [Sy.HermitianBasisMatrix₂, ← map_smul, ← map_sum] at hr'
    exact (map_eq_zero_iff Sy.toM (EquivLike.injective Sy.toM)).1 hr'
  intro i
  have h1 : (c i).re = 0 := by
    refine hre (fun q => (c q).re) ?_ i
    have : ∀ q, ((c q).re : ℂ) = (2 : ℂ)⁻¹ * (c q + starRingEnd ℂ (c q)) := fun q => by
      rw [Complex.add_conj]; push_cast; ring
    simp only [this, mul_add, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hc, hc', smul_zero, add_zero]
  have h2 : (c i).im = 0 := by
    refine hre (fun q => (c q).im) ?_ i
    have : ∀ q, ((c q).im : ℂ) = (-(Complex.I / 2)) * (c q - starRingEnd ℂ (c q)) := fun q => by
      rw [Complex.sub_conj]; push_cast
      linear_combination ((c q).im : ℂ) * Complex.I_mul_I
    simp only [this, mul_sub, sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hc, hc', smul_zero, sub_zero]
  exact Complex.ext h1 h2

theorem coords (hY : IsBasisVectorTransport j M ι Yf) (hi : IsStandardIdentification j M ι) :
    ∃ φ : ComplexLieAlgebraCoordinates D →ₗ[ℂ] (ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n → ℂ), (∀ Z : ComplexLieAlgebraCoordinates D, (∀ κ, Z (cj D κ) = Z κ) → φ Z = 0) ∧
      ∀ q, φ (Yf q) = Pi.single q 1 := by
  let T : (ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n → ℂ) →ₗ[ℂ] ComplexLieAlgebraCoordinates D := Fintype.linearCombination ℂ Yf
  let P : ComplexLieAlgebraCoordinates D →ₗ[ℂ] ({ι' : D.K →+* ℂ // Phi D j ι'} → Matrix (Fin D.N) (Fin D.N) ℂ) :=
    LinearMap.pi fun ι' => LinearMap.proj (R := ℂ) (φ := fun _ : D.K →+* ℂ => Matrix (Fin D.N) (Fin D.N) ℂ) ι'.1 -
      LinearMap.proj (R := ℂ) (φ := fun _ : D.K →+* ℂ => Matrix (Fin D.N) (Fin D.N) ℂ) (cj D ι'.1)
  have hinj : LinearMap.ker (P ∘ₗ T) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    obtain ⟨sg, hv⟩ := ArtinGaloisProofs.CartanDecompositionInjectivity.exists_sign_Yf_apply_eq_ite hY hi
    funext q
    obtain ⟨⟨l, a⟩, rfl⟩ : ∃ p, toLex p = q := ⟨ofLex q, rfl⟩
    obtain ⟨ι0, h0, hl⟩ := phi_surj (D := D) j l
    have hanti : ∀ p, Yf p (cj D ι0) = -(Yf p ι0) := by
      intro p
      obtain ⟨⟨l', a'⟩, rfl⟩ : ∃ p', toLex p' = p := ⟨ofLex p, rfl⟩
      rw [← Matrix.conjTranspose_conjTranspose (Yf _ (cj D ι0)), ArtinGaloisProofs.CartanDecompositionInjectivity.conjTranspose_Yf_conj_eq_neg hY _ h0, Matrix.conjTranspose_neg]
      congr 1
      rw [hv l' a' ι0 h0]
      split_ifs with h
      · exact congrArg (Matrix.reindexLinearEquiv ℂ ℂ (finCongr M.hN) (finCongr M.hN)).symm (ArtinGaloisProofs.CartanDecompositionInjectivity.hermitian_conjTranspose_rd_Yv _ a')
      · simp
    have h1 : (T c) ι0 - (T c) (cj D ι0) = 0 := congrFun hc ⟨ι0, h0⟩
    simp only [T, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply, hanti, smul_neg,
      Finset.sum_neg_distrib, sub_neg_eq_add] at h1
    replace h1 : ∑ p, c p • Yf p ι0 = 0 := by
      rw [← two_smul ℂ] at h1
      exact (smul_eq_zero.1 h1).resolve_left two_ne_zero
    rw [← Equiv.sum_comp toLex, Fintype.sum_sigma, Finset.sum_eq_single l (fun l' _ h => Finset.sum_eq_zero fun a' _ => by
      rw [hv l' a' ι0 h0, if_neg (by rw [hl]; exact Ne.symm h), smul_zero]) (by simp)] at h1
    simp only [hv l _ ι0 h0, if_pos hl, ← map_smul, ← map_sum, LinearEquiv.map_eq_zero_iff] at h1
    exact Fintype.linearIndependent_iff.1 (linearIndependent_Yv (M.n + 1)) (fun a' => c (toLex ⟨l, a'⟩)) h1 a
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective (P ∘ₗ T) hinj
  refine ⟨L ∘ₗ P, fun Z hZ => ?_, fun q => ?_⟩
  · have : P Z = 0 := by
      funext ι'; simp [P, hZ]
    simp [this]
  · have := LinearMap.congr_fun hL (Pi.single q 1)
    simpa [T, Fintype.linearCombination_apply_single] using this

theorem detA_mul (g h : AutomorphicRepresentationsGL.GA D.K (Fin (M.n + 1))) : AutomorphicRepresentationsGL.adelicDet (g * h) = AutomorphicRepresentationsGL.adelicDet g * AutomorphicRepresentationsGL.adelicDet h := by
  refine Prod.ext (Prod.ext (funext fun w => ?_) (funext fun w => ?_)) ?_ <;>
    simp only [AutomorphicRepresentationsGL.adelicDet, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, map_mul]

variable {tw : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n → ℂ}

theorem tw_ne (ht : IsRealPowerOfAbsDet M tw) (x : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n) : tw x ≠ 0 := by
  obtain ⟨s, hs⟩ := ht
  rw [hs]
  exact Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos (AutomorphicRepresentationsGL.ideleNorm_pos₂ _) s).ne'

theorem tw_mul (ht : IsRealPowerOfAbsDet M tw) (x y : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n) : tw (x * y) = tw x * tw y := by
  obtain ⟨s, hs⟩ := ht
  rw [hs, hs, hs, map_mul, detA_mul, AutomorphicRepresentationsGL.ideleNorm_mul₃, Real.mul_rpow (AutomorphicRepresentationsGL.ideleNorm_pos₂ _).le (AutomorphicRepresentationsGL.ideleNorm_pos₂ _).le, Complex.ofReal_mul]

theorem tw_inf (ht : IsRealPowerOfAbsDet M tw) : ∃ s : ℝ, ∀ g : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n,
    tw (g, 1) = (((∏ l : AutomorphicRepresentationsGL.CP D.K, ‖((g l).val.det)‖ ^ 2) ^ s : ℝ) : ℂ) := by
  obtain ⟨s, hs⟩ := ht
  refine ⟨s, fun g => ?_⟩
  rw [hs]
  have he : ((ArtinGalois.ArchimedeanStandardDatum.eH D.K M.n).symm (g, 1)).2 = 1 := map_one (UnitaryTraceFormula.e0 D.K (M.n + 1))
  haveI : IsEmpty (AutomorphicRepresentationsGL.RP D.K) := ⟨fun w => InfinitePlace.not_isComplex_iff_isReal.2 w.2 (IsTotallyComplex.isComplex w.1)⟩
  simp only [AutomorphicRepresentationsGL.abI, AutomorphicRepresentationsGL.adelicDet, Finset.univ_eq_empty, Finset.prod_empty, one_mul, he, map_one, Units.val_one,
    norm_one, finprod_one, mul_one, ArtinGaloisProofs.StandardAdelicIdentification.eH_symm_archimedean_component, Matrix.GeneralLinearGroup.val_det_apply]

end ArtinGaloisProofs.CochainSurjectivityFrame
