import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TransportSurjective.Identification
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

variable (M) in
def CoordinateRealAlgHom (b : Bool) : Matrix (Fin (M.n + 1)) (Fin (M.n + 1)) ℂ →ₐ[ℝ] Matrix (Fin D.N) (Fin D.N) ℂ :=
  ((Matrix.reindexAlgEquiv ℝ ℂ (finCongr M.hN)).symm.toAlgHom).comp
    (if b then AlgHom.id ℝ _ else Complex.conjAe.toAlgHom.mapMatrix)

theorem inf_R (hi : IsStandardIdentification j M ι) : ∃ sg : (D.K →+* ℂ) → Bool, ∀ (g : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n) (ι' : D.K →+* ℂ),
    Phi D j ι' → (twistedInfiniteCoordinate D j ι' (ι (g, 1))).val = CoordinateRealAlgHom M (sg ι') (g (plQ ι')).val := by
  obtain ⟨sg, hsg⟩ := hi.inf
  refine ⟨sg, fun g ι' h => ?_⟩
  have := congrArg (fun u : GL (Fin (M.n + 1)) ℂ => u.val) (hsg g ι' h)
  apply (Matrix.reindexAlgEquiv ℝ ℂ (finCongr M.hN)).injective
  cases hs : sg ι' <;> rw [hs] at this <;>
    exact this.trans ((Matrix.reindexAlgEquiv ℝ ℂ (finCongr M.hN)).apply_symm_apply _).symm

theorem Y_R (hY : IsBasisVectorTransport j M ι Yf) {sg : (D.K →+* ℂ) → Bool}
    (hsg : ∀ (g : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n) (ι' : D.K →+* ℂ), Phi D j ι' → (twistedInfiniteCoordinate D j ι' (ι (g, 1))).val = CoordinateRealAlgHom M (sg ι') (g (plQ ι')).val)
    (i : ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n) {ι' : D.K →+* ℂ} (hp : Phi D j ι') :
    Yf i ι' = CoordinateRealAlgHom M (sg ι') (((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).Y i).1 (plQ ι')) := by
  refine ArtinGaloisProofs.CartanDecompositionInjectivity.exp_inj fun t => ?_
  have h1 := hsg ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).ex ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).Y i) t) ι' hp
  rw [(hY i t).1] at h1
  have hs := (Classical.epsilon_spec (ArtinGaloisProofs.CochainHeckeDifferential.ex_exists D j (t • Y1 D j (Yf i)))).2 ι'
  change (twistedInfiniteCoordinate D j ι' (ex D j (t • Y1 D j (Yf i)))).val = _ at hs
  replace hs := hs.trans (congrArg NormedSpace.exp (ArtinGaloisProofs.CartanDecompositionInjectivity.rl_smul_Y1_Yf_eq_smul_Yf hY i t hp))
  rw [hs] at h1
  rw [h1, ← map_smul (CoordinateRealAlgHom M (sg ι'))]
  have hc : Continuous (CoordinateRealAlgHom M (sg ι')) := (CoordinateRealAlgHom M (sg ι')).toLinearMap.continuous_of_finiteDimensional
  refine Eq.trans ?_ (NormedSpace.map_exp (CoordinateRealAlgHom M (sg ι')) hc _)
  refine congrArg _ ?_
  obtain ⟨⟨l, a⟩, rfl⟩ : ∃ q, toLex q = i := ⟨ofLex i, rfl⟩
  have key : ∀ q : (ArtinGalois.ArchimedeanStandardDatum.A0 D.K M.n).I, ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).ex ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).Y (toLex ⟨l, a⟩)) t q).val =
      NormedSpace.exp (t • ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).Y (toLex ⟨l, a⟩)).1 q) := by
    intro q
    rw [show (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).ex ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).Y (toLex ⟨l, a⟩)) t q = _ from
      congrFun (Sym.pi_ex_Y (fun _ : (ArtinGalois.ArchimedeanStandardDatum.A0 D.K M.n).I => complexGLSymmetricSpace (M.n + 1)) (-1) (Or.inr rfl)
        (UnitaryBaseChange.generalLinearSymmetricSpace_sign (M.n + 1) _) l a t) q,
      show ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).Y (toLex ⟨l, a⟩)).1 q = _ from
      congrFun (Sym.pi_Y (fun _ : (ArtinGalois.ArchimedeanStandardDatum.A0 D.K M.n).I => complexGLSymmetricSpace (M.n + 1)) (-1) (Or.inr rfl)
        (UnitaryBaseChange.generalLinearSymmetricSpace_sign (M.n + 1) _) l a) q]
    by_cases hl : q = l
    · subst hl
      rw [Pi.mulSingle_eq_same, Pi.single_eq_same]
      exact (complexGLSymmetricSpace (M.n + 1)).r_ex ((complexGLSymmetricSpace (M.n + 1)).Y a) t
    · rw [Pi.mulSingle_eq_of_ne hl, Pi.single_eq_of_ne hl, smul_zero, NormedSpace.exp_zero]
      rfl
  exact key (plQ (D := D) ι')

theorem inK (hi : IsStandardIdentification j M ι) {κ : (D.K →+* ℂ) → GL (Fin D.N) ℂ} (hκ : InUnitaryCompactSubgroup D κ) {h : RamanujanSelberg.G D.K D.N}
    (hh : IsInfK D j κ h) : ι.symm h = ((ι.symm h).1, 1) ∧ (ι.symm h).1 ∈ (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).K := by
  have hf : adelicFinitePart D h = 1 := Units.ext (Matrix.ext fun a b => hh.1 a b)
  have e2 := snd_one hi hf
  refine ⟨fst_mk _ e2, ?_⟩
  refine (Sym.pi_mem_K _ _ _ _).2 fun l => Subgroup.subset_closure ?_
  obtain ⟨ι0, h0, -, hg⟩ := coord hi (ι.symm h).1 l
  have hx : ι ((ι.symm h).1, 1) = h := by rw [← fst_mk _ e2, MulEquiv.apply_symm_apply]
  rw [hx, hh.2 ι0] at hg
  have hu := Matrix.mem_unitaryGroup_iff'.1 (hκ ι0).2
  have hr : (Matrix.reindexAlgEquiv ℂ ℂ (finCongr M.hN) (κ ι0).val)ᴴ * Matrix.reindexAlgEquiv ℂ ℂ (finCongr M.hN) (κ ι0).val = 1 := by
    rw [show (Matrix.reindexAlgEquiv ℂ ℂ (finCongr M.hN) (κ ι0).val)ᴴ = Matrix.reindexAlgEquiv ℂ ℂ (finCongr M.hN) (κ ι0).valᴴ
      from rfl, ← map_mul, ← Matrix.star_eq_conjTranspose, hu, map_one]
  show _ = 1
  rcases hg with e | e <;> rw [e]
  · exact hr
  · have := congrArg (fun X : Matrix (Fin (M.n + 1)) (Fin (M.n + 1)) ℂ => X.map (starRingEnd ℂ)) hr
    simp only [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at this
    exact this

theorem adY (hi : IsStandardIdentification j M ι) (hY : IsBasisVectorTransport j M ι Yf) {κ : (D.K →+* ℂ) → GL (Fin D.N) ℂ} (hκ : InUnitaryCompactSubgroup D κ)
    {h : RamanujanSelberg.G D.K D.N} (hh : IsInfK D j κ h) (q : ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n) :
    ad D κ (Yf q) = ∑ p, ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).adp (ι.symm h).1 p q : ℂ) • Yf p := by
  obtain ⟨e, hK⟩ := inK hi hκ hh
  obtain ⟨sg, hsg⟩ := inf_R hi
  set g := (ι.symm h).1 with hg
  have hx : ι (g, 1) = h := by rw [← e, MulEquiv.apply_symm_apply]
  have hP : ∀ ι', Phi D j ι' → (κ ι').val * Yf q ι' =
      (∑ p, ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).adp g p q : ℂ) • Yf p ι') * (κ ι').val := by
    intro ι' hp
    have h1 : (g (plQ (D := D) ι')).val * ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).Y q).1 (plQ (D := D) ι') =
        (∑ p, (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).adp g p q • ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).Y p).1 (plQ (D := D) ι')) *
          (g (plQ (D := D) ι')).val := by
      refine (congrFun ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).adjointNoncompactEq g hK q) (plQ (D := D) ι')).trans ?_
      exact congrArg (fun z : Matrix (Fin (M.n + 1)) (Fin (M.n + 1)) ℂ => z * (g (plQ (D := D) ι')).val) (Finset.sum_apply _ _ _)
    have h2 := congrArg (CoordinateRealAlgHom M (sg ι')) h1
    simp only [map_mul, map_sum, map_smul, ← Y_R hY hsg _ hp, ← hsg g ι' hp, hx, hh.2 ι'] at h2
    refine h2.trans (congrArg (· * (κ ι').val) (Finset.sum_congr rfl fun p _ => ?_))
    exact RCLike.real_smul_eq_coe_smul (K := ℂ) _ _
  have hu : ∀ ι', (κ ι').valᴴ = ((κ ι')⁻¹).val := fun ι' => by
    have h1 : (κ ι').valᴴ * (κ ι').val = 1 := Matrix.mem_unitaryGroup_iff'.1 (hκ ι').2
    calc (κ ι').valᴴ = (κ ι').valᴴ * ((κ ι').val * ((κ ι')⁻¹).val) := by rw [Units.mul_inv, mul_one]
      _ = ((κ ι')⁻¹).val := by rw [← mul_assoc, h1, one_mul]
  have hP' : ∀ ι', Phi D j ι' → ad D κ (Yf q) ι' = ∑ p, ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).adp g p q : ℂ) • Yf p ι' := by
    intro ι' hp
    show (κ ι').val * Yf q ι' * ((κ ι')⁻¹).val = _
    rw [hP ι' hp, mul_assoc, Units.mul_inv, mul_one]
  funext ι'
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply]
  by_cases hp : Phi D j ι'
  · exact hP' ι' hp
  obtain ⟨ι0, hp0, rfl⟩ : ∃ ι0, Phi D j ι0 ∧ cj D ι0 = ι' :=
    ⟨cj D ι', not_not.1 ((ArtinGaloisProofs.CochainHeckeDifferential.phi_xor D j _).not.1 hp), ArtinGaloisProofs.CochainHeckeDifferential.conjEmbedding_conjEmbedding₃ D ι'⟩
  have hY' : ∀ p, Yf p (cj D ι0) = -(Yf p ι0)ᴴ := fun p => by
    rw [← Matrix.conjTranspose_neg, ← ArtinGaloisProofs.CartanDecompositionInjectivity.conjTranspose_Yf_conj_eq_neg hY p hp0, Matrix.conjTranspose_conjTranspose]
  show (κ (cj D ι0)).val * Yf q (cj D ι0) * ((κ (cj D ι0))⁻¹).val = _
  rw [(hκ ι0).1, hY']
  simp only [hY', smul_neg, Finset.sum_neg_distrib, mul_neg, neg_mul, neg_inj]
  have h3 := congrArg Matrix.conjTranspose (hP' ι0 hp0)
  change ((κ ι0).val * Yf q ι0 * ((κ ι0)⁻¹).val)ᴴ = _ at h3
  rw [← hu, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hu, ← mul_assoc,
    Matrix.conjTranspose_sum] at h3
  rw [h3]
  exact Finset.sum_congr rfl fun p _ => by simp [Matrix.conjTranspose_smul]

end ArtinGaloisProofs.CochainSurjectivityFrame
