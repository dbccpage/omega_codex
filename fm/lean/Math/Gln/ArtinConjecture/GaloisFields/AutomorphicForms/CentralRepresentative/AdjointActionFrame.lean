import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CentralRepresentative.CentreLattice
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeterminantTwist.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeRhamDifferential.Main
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGaloisProofs.CentralOneFormRepresentative
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum Matrix.Norms.Operator
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
variable {B : Base} {D : Datum B} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
  {S : Set (RamanujanSelberg.Pl D.K)} {A : RamanujanSelberg.Pl D.K → Multiset ℂ} {j : DworkFamily.St.Qb →+* ℂ}
variable (M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A)

def phA (τ : D.K →+* ℂ) : Matrix (Fin (M.n + 1)) (Fin (M.n + 1)) ℂ →ₐ[ℝ] Matrix (Fin (M.n + 1)) (Fin (M.n + 1)) ℂ :=
  if decide (AutomorphicRepresentationsGL.coE (plQ τ) = τ) then AlgHom.id ℝ _ else Complex.conjAe.toAlgHom.mapMatrix

def rd (τ : D.K →+* ℂ) : ((ArtinGalois.ArchimedeanStandardDatum.A0 D.K M.n).I → Matrix (Fin (M.n + 1)) (Fin (M.n + 1)) ℂ) →ₐ[ℝ] Matrix (Fin D.N) (Fin D.N) ℂ :=
  ((Matrix.reindexAlgEquiv ℝ ℂ (finCongr M.hN).symm).toAlgHom.comp (phA M τ)).comp (Pi.evalAlgHom ℝ _ (plQ τ))

theorem twc_iota_val_eq_rd (g : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n) (τ : D.K →+* ℂ) (hP : Phi D j τ) :
    (twistedInfiniteCoordinate D j τ (ArtinGaloisProofs.StandardAdelicIdentification.iota M (g, 1))).val = rd M τ ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).r g) := by
  have h := congrArg Units.val (ArtinGaloisProofs.StandardAdelicIdentification.infinite_component_eq M j g τ hP)
  apply (Matrix.reindex (finCongr M.hN) (finCongr M.hN)).injective
  refine h.trans ?_
  unfold rd phA
  by_cases hb : AutomorphicRepresentationsGL.coE (plQ τ) = τ
  · simp only [hb, decide_true, if_true]
    ext a b
    rfl
  · simp only [hb, decide_false, if_false, Bool.false_eq_true]
    ext a b
    rfl

variable {Yf : ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n → ComplexLieAlgebraCoordinates D} (hI : IsStandardIdentification j M (ArtinGaloisProofs.StandardAdelicIdentification.iota M))
  (hY : IsBasisVectorTransport j M (ArtinGaloisProofs.StandardAdelicIdentification.iota M) Yf)
include hI hY

theorem Yf_apply_eq_rd_basis (i : ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n) (τ : D.K →+* ℂ) (hP : Phi D j τ) :
    Yf i τ = rd M τ ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).Y i).1 := by
  have h0 : ∀ t : ℝ, NormedSpace.exp (t • Yf i τ) = NormedSpace.exp (t • rd M τ ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).Y i).1) := by
    intro t
    have h1 := twc_iota_val_eq_rd (j := j) M ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).ex ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).Y i) t) τ hP
    rw [(hY i t).1, ArtinGaloisProofs.DeRhamAugmentation₂.twistedCoord_eq_twistedCoordHom, ArtinGaloisProofs.DeRhamAugmentation₂.twistedCoordHom_ex, ArtinGaloisProofs.DeRhamAugmentation₂.coe_eU_eq_exp, ArtinGaloisProofs.DeRhamAugmentation₂.lieComponent_of_mem D j _ τ hP,
      (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).r_ex] at h1
    have hr : Matrix.of (Y1 D j (Yf i) ⟨τ, hP⟩) = Yf i τ := by
      rw [← ArtinGaloisProofs.DeRhamAugmentation₂.lieComponent_of_mem D j _ τ hP]; exact congrFun (ArtinGaloisProofs.DeterminantTwistForms.frame_Y2_eq_zero_and_rl_and_cj hI hY i).2.1 τ
    rw [show Matrix.of ((t • Y1 D j (Yf i)) ⟨τ, hP⟩) = t • Matrix.of (Y1 D j (Yf i) ⟨τ, hP⟩) from rfl, hr] at h1
    rw [h1, ← map_smul (rd M τ) t]
    exact NormedSpace.map_exp (rd M τ).toRingHom (rd M τ).toLinearMap.continuous_of_finiteDimensional _
  have d1 := hasDerivAt_exp_smul_const (Yf i τ) (0 : ℝ)
  have d2 := hasDerivAt_exp_smul_const (rd M τ ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).Y i).1) (0 : ℝ)
  have d3 := d2.congr_of_eventuallyEq (f₁ := fun u : ℝ => NormedSpace.exp (u • Yf i τ)) (Filter.Eventually.of_forall fun u => h0 u)
  simpa using d1.unique d3

omit hI hY in
theorem kU {k : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n} (hk : k ∈ (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).K) (p : AutomorphicRepresentationsGL.CP D.K) :
    (k p).valᴴ * (k p).val = 1 :=
  AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact.1 ((Sym.pi_mem_K (fun _ => complexGLSymmetricSpace (M.n + 1)) (-1) (Or.inr rfl) _).1 hk p)

omit hI hY in
theorem embeddingComponent_mem_maximalCompact {k : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n} (hk : k ∈ (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).K) :
    InUnitaryCompactSubgroup D (fun τ => twistedInfiniteCoordinate D j τ (ArtinGaloisProofs.StandardAdelicIdentification.iota M (k, 1))) := by
  have hu : ∀ τ, Phi D j τ → (twistedInfiniteCoordinate D j τ (ArtinGaloisProofs.StandardAdelicIdentification.iota M (k, 1))).valᴴ * (twistedInfiniteCoordinate D j τ (ArtinGaloisProofs.StandardAdelicIdentification.iota M (k, 1))).val = 1 := by
    intro τ hP
    rw [twc_iota_val_eq_rd M k τ hP]
    have hu0 := kU M hk (plQ τ)
    unfold rd phA
    by_cases hb : AutomorphicRepresentationsGL.coE (plQ τ) = τ
    · simp only [hb, decide_true, if_true]
      show ((Matrix.reindex _ _) (k (plQ τ)).val)ᴴ * (Matrix.reindex _ _) (k (plQ τ)).val = 1
      simp only [Matrix.reindex_apply, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
      rw [hu0, Matrix.submatrix_one_equiv]
    · simp only [hb, decide_false, if_false, Bool.false_eq_true]
      show ((Matrix.reindex _ _) ((k (plQ τ)).val.map (starRingEnd ℂ)))ᴴ * (Matrix.reindex _ _) ((k (plQ τ)).val.map (starRingEnd ℂ)) = 1
      simp only [Matrix.reindex_apply, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
      rw [← Matrix.conjTranspose_map (starRingEnd ℂ) (fun z => by simp), ← Matrix.map_mul, hu0,
        Matrix.map_one _ (map_zero _) (map_one _), Matrix.submatrix_one_equiv]
  have hfix : ∀ τ, Phi D j τ → inverseTransposeHom₄ (ArtinGaloisProofs.drd.cG D (twistedInfiniteCoordinate D j τ (ArtinGaloisProofs.StandardAdelicIdentification.iota M (k, 1)))) = twistedInfiniteCoordinate D j τ (ArtinGaloisProofs.StandardAdelicIdentification.iota M (k, 1)) := by
    intro τ hP
    refine Units.ext ?_
    set u := twistedInfiniteCoordinate D j τ (ArtinGaloisProofs.StandardAdelicIdentification.iota M (k, 1))
    have hi : (u⁻¹).val = u.valᴴ := Units.inv_eq_of_mul_eq_one_left (hu τ hP)
    ext a b
    show starRingEnd ℂ ((u⁻¹).val b a) = u.val a b
    rw [hi]
    simp
  intro τ
  have hc : ∀ τ, ¬ Phi D j τ → twistedInfiniteCoordinate D j τ (ArtinGaloisProofs.StandardAdelicIdentification.iota M (k, 1)) = twistedInfiniteCoordinate D j (cj D τ) (ArtinGaloisProofs.StandardAdelicIdentification.iota M (k, 1)) := by
    intro τ hn
    have hP := ArtinGaloisProofs.DeRhamAugmentation₂.at_least D j τ hn
    rw [ArtinGaloisProofs.drd.twistedCoord_eq_conj_conjEmbedding D j τ hP, hfix _ hP]
  refine ⟨?_, ?_⟩
  · by_cases hP : Phi D j τ
    · have hn : ¬ Phi D j (cj D τ) := (ArtinGaloisProofs.drd.phi_xor D j τ).1 hP
      show twistedInfiniteCoordinate D j (cj D τ) _ = twistedInfiniteCoordinate D j τ _
      rw [hc _ hn, ArtinGaloisProofs.DeRhamAugmentation₂.conjEmbedding_involution]
    · exact (hc _ hP).symm
  · rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    by_cases hP : Phi D j τ
    · exact hu τ hP
    · show (twistedInfiniteCoordinate D j τ _).valᴴ * (twistedInfiniteCoordinate D j τ _).val = 1
      rw [hc τ hP]
      exact hu _ (ArtinGaloisProofs.DeRhamAugmentation₂.at_least D j τ hP)

theorem ad_iota_frame_eq_sum_adp {k : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n} (hk : k ∈ (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).K) (m : ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n) :
    ad D (fun τ => twistedInfiniteCoordinate D j τ (ArtinGaloisProofs.StandardAdelicIdentification.iota M (k, 1))) (Yf m) =
      ∑ i, (((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).adp k i m : ℝ) : ℂ) • Yf i := by
  set κ := fun τ => twistedInfiniteCoordinate D j τ (ArtinGaloisProofs.StandardAdelicIdentification.iota M (k, 1))
  have hp : ∀ τ, Phi D j τ → (κ τ).val * Yf m τ * ((κ τ)⁻¹).val =
      ∑ i, (((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).adp k i m : ℝ) : ℂ) • Yf i τ := by
    intro τ hP
    have e : (κ τ).val * Yf m τ = (∑ i, (((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).adp k i m : ℝ) : ℂ) • Yf i τ) * (κ τ).val := by
      have h1 := congrArg (rd M τ) ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).adjointNoncompactEq k hk m)
      simp only [map_mul, map_sum, map_smul] at h1
      simp only [κ, twc_iota_val_eq_rd M k τ hP, Yf_apply_eq_rd_basis M hI hY _ τ hP, Complex.coe_smul]
      exact h1
    rw [e, mul_assoc, Units.mul_inv, mul_one]
  funext τ
  rw [Finset.sum_apply]
  show (κ τ).val * Yf m τ * ((κ τ)⁻¹).val = _
  by_cases hP : Phi D j τ
  · exact hp τ hP
  · have h1 := hp _ (ArtinGaloisProofs.DeRhamAugmentation₂.at_least D j τ hP)
    have h2 : κ (cj D τ) = κ τ := (embeddingComponent_mem_maximalCompact M hk τ).1
    simp only [h2, (ArtinGaloisProofs.DeterminantTwistForms.frame_Y2_eq_zero_and_rl_and_cj hI hY _).2.2, Matrix.mul_neg, Matrix.neg_mul, smul_neg, Finset.sum_neg_distrib, neg_inj] at h1
    exact h1

end ArtinGaloisProofs.CentralOneFormRepresentative
