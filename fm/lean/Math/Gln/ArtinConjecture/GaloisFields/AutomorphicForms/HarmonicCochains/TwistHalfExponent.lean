import Gln.ArtinConjecture.GaloisFields.Statements.HarmonicForms.ComparisonMap
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeterminantTwist.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FormTransport.LieAlgebraDecomposition
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeRhamDifferential.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeRhamAugmentation.Main
import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.SmoothFunctions
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Matrix.Norms.Operator Topology Kronecker
noncomputable section
namespace ArtinGaloisProofs.CochainLevelInvariance
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI

variable {B : Base} {D : Datum B} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
  {S : Set (RamanujanSelberg.Pl D.K)} {A : RamanujanSelberg.Pl D.K → Multiset ℂ}

theorem trace_ne (m : ℕ) : ∃ q : Sy.ιP (m + 1), (Sy.HermitianBasisMatrix₂ q).trace ≠ 0 := by
  by_contra h
  push_neg at h
  have : (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) ∈ Submodule.span ℂ (Set.range (Sy.HermitianBasisMatrix₂ (n := m + 1))) := by
    rw [ArtinGaloisProofs.CartanDecompositionInjectivity.span_range_Yv]; exact Submodule.mem_top
  have hle : Submodule.span ℂ (Set.range (Sy.HermitianBasisMatrix₂ (n := m + 1))) ≤
      LinearMap.ker (Matrix.traceLinearMap (Fin (m + 1)) ℂ ℂ) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨q, rfl⟩
    exact h q
  have h1 : (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ).trace = 0 := hle this
  rw [Matrix.trace_one, Fintype.card_fin] at h1
  exact Nat.succ_ne_zero m (Nat.cast_eq_zero.1 h1)

theorem s_eq {j : DworkFamily.St.Qb →+* ℂ} {wt : (D.K →+* ℂ) → Fin D.N → ℤ} {V : Type} [AddCommGroup V] [Module ℂ V]
    {σ : Representation ℂ (GL (Fin D.N) D.K) V} {ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V}
    {U : Subgroup (FiniteAdelicGL₁₁ D)} (M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A)
    {ι : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n ≃* RamanujanSelberg.G D.K D.N} {ev : V →ₗ[ℂ] (ArtinGalois.ArchimedeanStandardDatum.δN M.l → ℂ)}
    {Yf : ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n → ComplexLieAlgebraCoordinates D} {tw : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n → ℂ}
    (hwt : ArtinGalois.RCt.IsWt wt σ) (hE : IsArchimedeanExtension D j σ ρi) (hL : Lev D U Uw S)
    (ha : ∀ τ k, M.l.a τ k = wt τ (Fin.cast M.hN.symm k))
    (hI : IsStandardIdentification j M ι) (hEv : IsCoefficientIntertwiner j M ρi ι ev) (hY : IsBasisVectorTransport j M ι Yf) (b : ArtinGalois.ArchimedeanStandardDatum.δN M.l)
    (s : ℝ) (hs : ∀ x, tw x = ArtinGaloisProofs.DeterminantTwistForms.determinantNormTwist₃ s x)
    (hd : ∀ d', IsChevalleyEilenbergOnForms D j ρi U d' → ∀ k (ω : Om D j ρi U k), TfQ M ι ev Yf tw (k + 1) (d' k ω) =
      AutomorphicCohomology.dExt M.u.w (TfQ M ι ev Yf tw k ω)) : s = M.l.ex / 2 := by
  obtain ⟨hev, χ, hχ⟩ := hEv
  obtain ⟨d, hdd⟩ := ArtinGalois.HarmonicFormComparison.dRd_holds D j wt σ ρi hwt hE U Uw S hL
  obtain ⟨aug, haug, -, hker⟩ := ArtinGalois.HarmonicFormComparison.deRhamAugmentation_holds D j wt σ ρi hwt hE U Uw S hL
  obtain ⟨v, hv⟩ := hev.2 (Pi.single b 1)
  obtain ⟨q, hq⟩ := trace_ne M.n
  let p : AutomorphicRepresentationsGL.CP D.K := plQ (Classical.arbitrary (D.K →+* ℂ))
  obtain ⟨i, hi⟩ : ∃ i : ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n, i = toLex ⟨p, q⟩ := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : FiniteAdelicGL₁₁ D → V, f = fun g => if g ∈ U then v else 0 := ⟨_, rfl⟩
  have hfm : f ∈ LevelInvariantFunctions₂ D (R := ℂ) (M := V) U := by
    intro u hu g
    subst hf
    simp only [Subgroup.mul_mem_cancel_right _ hu]
  have h0 := (hker _ hdd (aug.hom ⟨f, hfm⟩)).2 ⟨_, rfl⟩
  have hT := hd _ hdd 0 (aug.hom ⟨f, hfm⟩)
  simp only at h0 hT
  rw [h0, Submodule.coe_zero, map_zero] at hT
  set T := TfQ M ι ev Yf tw 0 ((aug.hom ⟨f, hfm⟩ : Om D j ρi U 0) : Alt D V 0) with hTdef
  have hc := congrFun (congrFun hT ((1 : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n), (1 : AutomorphicCohomology.GfN D.K M.n))) ({i}, b)
  have hz : (0 : ℂ) = (AutomorphicCohomology.rightDerivative (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n) ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).Y i) T (1, 1) (∅, b)) +
      (M.u.w.dW ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).Y i) *ᵥ fun b' => T (1, 1) (∅, b')) b := by
    refine hc.trans ((ArtinGaloisProofs.DeterminantTwistForms.differential_apply_eq_signed_sum _ _ _ {i} b).trans ?_)
    simp
  obtain ⟨hc1, hc2⟩ := hY i 0
  set Z := (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).Y i with hZ
  set γ : ℝ → ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n := fun t => (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).ex Z t with hγ
  have hγ0 : γ 0 = 1 := UnitaryBaseChange.SP.ex_zero' (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).toLG Z
  have hbl : ∀ t, γ t = ArtinGaloisProofs.DeterminantTwistForms.bl p (AutomorphicRepresentationsGL.matrixExpGL (Sy.HermitianBasisMatrix₂ q) t) := fun t => by
    show (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).ex ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).Y i) t = _
    rw [hi]; exact ArtinGaloisProofs.DeterminantTwistForms.exp_basisVector_eq_mulSingle_matrixExp p q t
  have hneg : ∀ t, γ (-t) = (γ t)⁻¹ := fun t => by
    rw [hbl, hbl, ← map_inv, AutomorphicRepresentationsGL.Loc.expG_neg]
  set c : ℂ := (M.l.ex : ℂ) * (Sy.HermitianBasisMatrix₂ q).trace with hcd
  have hχd : HasDerivAt (fun t => χ (γ t)) c 0 := by
    rw [funext hbl]; exact ArtinGaloisProofs.DeterminantTwistForms.chi_deriv hev hχ hwt hE hI ha b p _ (Sy.hermitian_conjTranspose_Yv q)
  have hW : HasDerivAt (fun t => (M.u.w.W (γ t) *ᵥ ev v) b) ((M.u.w.dW Z *ᵥ ev v) b) 0 := by
    simp only [Matrix.mulVec, dotProduct]
    exact HasDerivAt.fun_sum fun b' _ => (M.u.w.hasDerivAtCoefficient Z b b').mul_const _
  have hg := hχd.mul hW
  have hg' : HasDerivAt (fun t : ℝ => χ (γ (-t)) * (M.u.w.W (γ (-t)) *ᵥ ev v) b)
      (-(c * ev v b + (M.u.w.dW Z *ᵥ ev v) b)) 0 := by
    simp only [hγ0, map_one, Matrix.one_mulVec, ArtinGaloisProofs.DeterminantTwistForms.chi_one hev hχ b, one_mul] at hg
    have hn : HasDerivAt (fun t : ℝ => -t) (-1) 0 := (hasDerivAt_id (0 : ℝ)).neg
    have := HasDerivAt.scomp (0 : ℝ) (by rw [neg_zero]; exact hg) hn
    simp only [Function.comp_def, neg_smul, one_smul] at this
    exact this
  have hTv : ∀ t b', T (γ t, 1) (∅, b') = tw (γ t, 1) * (χ (γ (-t)) * (M.u.w.W (γ (-t)) *ᵥ ev v) b') := by
    intro t b'
    show (if h : (∅ : Finset (ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n)).card = 0 then _ else (0 : ℂ)) = _
    rw [dif_pos Finset.card_empty]
    refine congrArg (tw (γ t, 1) * ·) ?_
    rw [haug]
    have e : (fun ι' => twistedInfiniteCoordinate D j ι' (ι (γ t, 1)))⁻¹ = ArtinGaloisProofs.DeterminantTwistForms.TwistedCoordinates j ι (γ (-t)) := by
      rw [hneg]
      exact inv_eq_of_mul_eq_one_right (by
        show ArtinGaloisProofs.DeterminantTwistForms.TwistedCoordinates j ι (γ t) * ArtinGaloisProofs.DeterminantTwistForms.TwistedCoordinates j ι (γ t)⁻¹ = 1
        rw [← ArtinGaloisProofs.DeterminantTwistForms.Gc_mul, mul_inv_cancel, ArtinGaloisProofs.DeterminantTwistForms.Gc_one])
    show ev (ρi (fun ι' => twistedInfiniteCoordinate D j ι' (ι (γ t, 1)))⁻¹ (f (adelicFinitePart D (ι (γ t, 1))))) b' = _
    rw [hI.fin1, hf]
    beta_reduce
    rw [if_pos (one_mem U), e]
    exact congrFun (hχ (γ (-t)) v) b'
  have htw : HasDerivAt (fun t => tw (γ t, 1)) (((2 * s : ℝ) : ℂ) * (Sy.HermitianBasisMatrix₂ q).trace * tw (1, 1)) 0 := by
    have := ArtinGaloisProofs.DeterminantTwistForms.tw_deriv s ((1 : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n), (1 : AutomorphicCohomology.GfN D.K M.n)) p q
    rw [hs]
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    show tw (γ t, 1) = _
    rw [hs, hγ, hZ, hi]
    exact congrArg (ArtinGaloisProofs.DeterminantTwistForms.determinantNormTwist₃ s) (Prod.ext (one_mul _).symm rfl)
  have hu := (htw.mul hg').congr_of_eventuallyEq (f₁ := fun t => T (γ t, 1) (∅, b)) (Eventually.of_forall fun t => hTv t b)
  simp only [neg_zero, hγ0, map_one, Matrix.one_mulVec, ArtinGaloisProofs.DeterminantTwistForms.chi_one hev hχ b, one_mul] at hu
  have h00 : ∀ b', T (1, 1) (∅, b') = tw (1, 1) * ev v b' := fun b' => by
    have := hTv 0 b'
    rwa [neg_zero, hγ0, map_one, Matrix.one_mulVec, ArtinGaloisProofs.DeterminantTwistForms.chi_one hev hχ b, one_mul] at this
  have hdr : AutomorphicCohomology.rightDerivative (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n) Z T (1, 1) (∅, b) =
      ((2 * s : ℝ) : ℂ) * (Sy.HermitianBasisMatrix₂ q).trace * tw (1, 1) * ev v b + tw (1, 1) * -(c * ev v b + (M.u.w.dW Z *ᵥ ev v) b) := by
    unfold AutomorphicCohomology.rightDerivative
    simp only [one_mul]
    have hdiff : ∀ Qb, DifferentiableAt ℝ (fun t => T (γ t, 1) Qb) 0 := by
      rintro ⟨Q, b'⟩
      by_cases hQ : Q.card = 0
      · obtain rfl := Finset.card_eq_zero.1 hQ
        simp only [hTv]
        refine htw.differentiableAt.mul ?_
        have hn : DifferentiableAt ℝ (fun t : ℝ => -t) 0 := differentiableAt_id.neg
        have h1 : DifferentiableAt ℝ (fun t => χ (γ t)) (-0) := by rw [neg_zero]; exact hχd.differentiableAt
        have h2 : DifferentiableAt ℝ (fun t => (M.u.w.W (γ t) *ᵥ ev v) b') (-0) := by
          rw [neg_zero]
          simp only [Matrix.mulVec, dotProduct]
          exact (HasDerivAt.fun_sum fun b'' _ => (M.u.w.hasDerivAtCoefficient Z b' b'').mul_const (ev v b'')).differentiableAt
        exact ((h1.mul h2).comp (0 : ℝ) hn)
      · exact (differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq (Eventually.of_forall fun t => dif_neg hQ)
    exact (congrFun (deriv_pi hdiff) (∅, b)).trans hu.deriv
  have hw : (M.u.w.dW Z *ᵥ fun b' => T (1, 1) (∅, b')) b = tw (1, 1) * (M.u.w.dW Z *ᵥ ev v) b := by
    rw [show (fun b' => T (1, 1) (∅, b')) = tw (1, 1) • ev v from funext h00, Matrix.mulVec_smul]; rfl
  rw [hdr, hw, hv] at hz
  simp only [Pi.single_eq_same, mul_one] at hz
  have ht : tw (1, 1) ≠ 0 := by
    rw [hs]
    exact Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos (AutomorphicRepresentationsGL.ideleNorm_pos₂ _) _).ne'
  have : tw (1, 1) * (Sy.HermitianBasisMatrix₂ q).trace * (((2 * s : ℝ) : ℂ) - (M.l.ex : ℂ)) = 0 := by
    rw [hcd] at hz; linear_combination -hz
  have h2 := (mul_eq_zero.1 this).resolve_left (mul_ne_zero ht hq)
  have h3 : 2 * s = M.l.ex := Complex.ofReal_injective (sub_eq_zero.1 h2)
  linarith

end ArtinGaloisProofs.CochainLevelInvariance
