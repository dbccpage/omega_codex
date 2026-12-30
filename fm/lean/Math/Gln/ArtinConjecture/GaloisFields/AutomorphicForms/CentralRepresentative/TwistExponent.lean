import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CentralRepresentative.CompactEquivariance
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeterminantTwist.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeRhamAugmentation.AugmentationClosed
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeRhamDifferential.Main
import Gln.ArtinConjecture.GaloisFields.RealGroups.Smoothness.LocalGluing
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGaloisProofs.CentralOneFormRepresentative
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open ArtinGaloisProofs.StandardAdelicIdentification ArtinGaloisProofs.DeterminantTwistForms
open scoped ArtinGalois.ArchimedeanStandardDatum Matrix.Norms.Operator Kronecker
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
variable {B : Base} {D : Datum B} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
  {S : Set (RamanujanSelberg.Pl D.K)} {A : RamanujanSelberg.Pl D.K → Multiset ℂ} {j : DworkFamily.St.Qb →+* ℂ}
variable (M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A) {V : Type} [AddCommGroup V] [Module ℂ V] {U : Subgroup (FiniteAdelicGL₁₁ D)}
  {wt : (D.K →+* ℂ) → Fin D.N → ℤ} {σ : Representation ℂ (GL (Fin D.N) D.K) V}
  {ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V}
  {ev : V →ₗ[ℂ] (ArtinGalois.ArchimedeanStandardDatum.δN M.l → ℂ)} {Yf : ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n → ComplexLieAlgebraCoordinates D}

theorem TfQ_iota_apply (tw : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n → ℂ) {k : ℕ} (ω : Alt D V k)
    (x : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n) (Q : Finset (ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n)) (b : ArtinGalois.ArchimedeanStandardDatum.δN M.l) (h : Q.card = k) :
    TfQ M (iota M) ev Yf tw k ω x (Q, b) = tw x * ev (ω (fun m => Yf (Q.orderEmbOfFin h m)) (iota M x)) b := by
  show dite _ _ _ = _
  exact dif_pos h

theorem exists_trace_Yv_ne_zero : ∃ q : Sy.ιP (M.n + 1), (Sy.HermitianBasisMatrix₂ q).trace ≠ 0 := by
  by_contra hc
  push Not at hc
  have h := congrArg Matrix.trace (Sy.sum_ip_smul_Yv_of_hermitian (show (1 : Matrix (Fin (M.n + 1)) (Fin (M.n + 1)) ℂ)ᴴ = 1 from Matrix.conjTranspose_one))
  rw [Matrix.trace_sum, Finset.sum_eq_zero fun q _ => by rw [Matrix.trace_smul, hc q, smul_zero], Matrix.trace_one] at h
  simp at h
  exact absurd h (by exact_mod_cast (Nat.succ_ne_zero M.n).symm)

theorem s_eq (hI : IsStandardIdentification j M (iota M)) (hY : IsBasisVectorTransport j M (iota M) Yf) (hE : IsArchimedeanExtension D j σ ρi) (hb : Function.Bijective ev)
    (b : ArtinGalois.ArchimedeanStandardDatum.δN M.l) (s : ℝ) (d : ∀ n, Om D j ρi U n → Om D j ρi U (n + 1))
    (h1 : ∀ k (ω : Om D j ρi U k), TfQ M (iota M) ev Yf (determinantNormTwist₃ s) (k + 1) (d k ω : Alt D V (k + 1)) =
      AutomorphicCohomology.dExt M.u.w (TfQ M (iota M) ev Yf (determinantNormTwist₃ s) k (ω : Alt D V k))) (hd0 : IsChevalleyEilenbergOnForms D j ρi U d) (hwt : ArtinGalois.RCt.IsWt wt σ)
    (ha : ∀ τ k, M.l.a τ k = wt τ (Fin.cast M.hN.symm k)) {χ : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n → ℂ}
    (hχ : ∀ g v, ev (ρi (fun ι' => twistedInfiniteCoordinate D j ι' (iota M (g, 1))) v) = χ g • (M.u.w.W g *ᵥ ev v)) : s = M.l.ex / 2 := by
  obtain ⟨v, hv⟩ := hb.2 (fun _ => 1)
  obtain ⟨q, hq⟩ := exists_trace_Yv_ne_zero M
  obtain ⟨p⟩ : Nonempty (AutomorphicRepresentationsGL.CP D.K) := by
    obtain ⟨w⟩ : Nonempty (InfinitePlace D.K) := inferInstance
    exact ⟨⟨w, NumberField.IsTotallyComplex.isComplex w⟩⟩
  set i₀ : ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n := toLex ⟨p, q⟩
  let ω : Om D j ρi U 0 := ⟨ArtinGaloisProofs.DeRhamAugmentation₂.augmentationZeroForm D j ρi fun _ => v, ArtinGaloisProofs.DeRhamAugmentation₂.aug_mem D j hE U _ fun u hu g => rfl⟩
  set x : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n := 1
  have ht1 : ∀ t : ℝ, determinantNormTwist₃ t x = 1 := fun t => by
    rw [twf_eq_detNorm_iota_rpow M x t, map_one, show DeterminantAbsoluteValue M 1 = 1 from ?_, Real.one_rpow, Complex.ofReal_one]
    have := detNorm_mul M 1 1
    rw [one_mul] at this
    exact (mul_eq_left₀ (detNorm_pos₂ M 1).ne').1 this.symm
  have hval : ev ((ω : Alt D V 0) (fun m => Yf ((∅ : Finset (ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n)).orderEmbOfFin rfl m)) (iota M x)) b = 1 := by
    show ev (ArtinGaloisProofs.DeRhamAugmentation₂.augmentationFunction D j ρi (fun _ => v) (iota M x)) b = 1
    rw [ArtinGaloisProofs.DeRhamAugmentation₂.augmentationFunction, map_one, show (fun ι' => twistedInfiniteCoordinate D j ι' (1 : RamanujanSelberg.G D.K D.N)) = 1 from funext fun ι' => by
      rw [ArtinGaloisProofs.DeRhamAugmentation₂.twistedCoord_eq_twistedCoordHom, map_one]; rfl, inv_one, map_one, Module.End.one_apply, hv]
  have key : ∀ t : ℝ, ∃ g : ℂ, AutomorphicCohomology.dExt M.u.w (TfQ M (iota M) ev Yf (determinantNormTwist₃ t) 0 (ω : Alt D V 0)) x ({i₀}, b) =
      ((2 * t : ℝ) : ℂ) * (Sy.HermitianBasisMatrix₂ q).trace + g ∧ (∀ t' : ℝ, AutomorphicCohomology.dExt M.u.w (TfQ M (iota M) ev Yf (determinantNormTwist₃ t') 0 (ω : Alt D V 0)) x ({i₀}, b) =
      ((2 * t' : ℝ) : ℂ) * (Sy.HermitianBasisMatrix₂ q).trace + g) ∧ g = deriv (fun u : ℝ => ev ((ω : Alt D V 0) (fun m => Yf ((∅ : Finset (ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n)).orderEmbOfFin rfl m)) (iota M (x.1 * (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).ex ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).Y i₀) u, x.2))) b) 0 +
      (M.u.w.dW ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).Y i₀) *ᵥ fun b' => ev ((ω : Alt D V 0) (fun m => Yf ((∅ : Finset (ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n)).orderEmbOfFin rfl m)) (iota M x)) b') b := by
    intro t
    set F : RamanujanSelberg.G D.K D.N → ℂ := fun y => ev ((ω : Alt D V 0) (fun m => Yf ((∅ : Finset (ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n)).orderEmbOfFin rfl m)) y) b
    have hF : IsSmoothAtInfinity₂ D j F := ω.2.2.1 _ ((LinearMap.proj b).comp ev)
    set γ : ℝ → ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n := fun t => (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).ex ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).Y i₀) t
    have hg : HasDerivAt (fun u : ℝ => F (iota M (x.1 * γ u, x.2))) (deriv (fun u : ℝ => F (iota M (x.1 * γ u, x.2))) 0) 0 := by
      refine (?_ : DifferentiableAt ℝ _ _).hasDerivAt
      have h := hasDerivAt_right_exp_curve_of_smooth hF (Y1 D j (Yf i₀)) (iota M x)
      refine h.differentiableAt.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
      show F _ = F _
      rw [← (hY i₀ u).1, ← map_mul]
      exact congrArg F (congrArg _ (Prod.ext rfl (mul_one x.2).symm))
    have hd : ∀ t' : ℝ, HasDerivAt (fun u => TfQ M (iota M) ev Yf (determinantNormTwist₃ t') 0 (ω : Alt D V 0) (x.1 * γ u, x.2) (∅, b))
        (((2 * t' : ℝ) : ℂ) * (Sy.HermitianBasisMatrix₂ q).trace + deriv (fun u : ℝ => F (iota M (x.1 * γ u, x.2))) 0) 0 := by
      intro t'
      have h := (tw_deriv t' x p q).mul hg
      have e0 : γ 0 = 1 := (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).toLG.ex_zero _
      simp only [show (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).ex ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).Y (toLex ⟨p, q⟩)) = γ from rfl, e0, mul_one, Prod.mk.eta, ht1] at h
      rw [show F (iota M x) = 1 from hval, mul_one, one_mul] at h
      refine h.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
      exact TfQ_iota_apply M _ _ _ _ _ Finset.card_empty
    refine ⟨deriv (fun u : ℝ => F (iota M (x.1 * γ u, x.2))) 0 +
      (M.u.w.dW ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).Y i₀) *ᵥ fun b' => ev ((ω : Alt D V 0) (fun m => Yf ((∅ : Finset (ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n)).orderEmbOfFin rfl m)) (iota M x)) b') b, ?_⟩
    have main : ∀ t' : ℝ, AutomorphicCohomology.dExt M.u.w (TfQ M (iota M) ev Yf (determinantNormTwist₃ t') 0 (ω : Alt D V 0)) x ({i₀}, b) =
      ((2 * t' : ℝ) : ℂ) * (Sy.HermitianBasisMatrix₂ q).trace + (deriv (fun u : ℝ => F (iota M (x.1 * γ u, x.2))) 0 +
      (M.u.w.dW ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).Y i₀) *ᵥ fun b' => ev ((ω : Alt D V 0) (fun m => Yf ((∅ : Finset (ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n)).orderEmbOfFin rfl m)) (iota M x)) b') b) := by
      intro t'
      refine (differential_apply_eq_signed_sum _ _ _ {i₀} b).trans ?_
      rw [Finset.sum_singleton, Finset.erase_singleton, Finset.filter_empty]
      show ((-1 : ℂ) ^ 0) * _ = _
      rw [pow_zero, one_mul, ← add_assoc]
      refine congrArg₂ (· + ·) ?_ (congrArg (fun u => (M.u.w.dW _ *ᵥ u) b) (funext fun b' => ?_))
      · have hpi : DifferentiableAt ℝ (fun u => TfQ M (iota M) ev Yf (determinantNormTwist₃ t') 0 (ω : Alt D V 0) (x.1 * γ u, x.2)) 0 := by
          refine differentiableAt_pi.2 fun ⟨Q, b'⟩ => ?_
          by_cases hQ : Q.card = 0
          · obtain rfl := Finset.card_eq_zero.1 hQ
            have h := hasDerivAt_right_exp_curve_of_smooth (ω.2.2.1 (fun m => Yf ((∅ : Finset (ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n)).orderEmbOfFin rfl m)) ((LinearMap.proj b').comp ev)) (Y1 D j (Yf i₀)) (iota M x)
            refine ((tw_deriv t' x p q).mul h).differentiableAt.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
            show TfQ M (iota M) ev Yf (determinantNormTwist₃ t') 0 (ω : Alt D V 0) (x.1 * γ u, x.2) (∅, b') = _
            refine (TfQ_iota_apply M _ _ _ _ _ Finset.card_empty).trans ?_
            rw [show iota M (x.1 * γ u, x.2) = iota M x * ex D j (u • Y1 D j (Yf i₀)) by
              rw [← (hY i₀ u).1, ← map_mul]; exact congrArg _ (Prod.ext rfl (mul_one x.2).symm)]
            rfl
          · exact (differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq (Eventually.of_forall fun u => dif_neg hQ)
        exact (hasDerivAt_pi.1 hpi.hasDerivAt (∅, b)).unique (hd t')
      · refine (TfQ_iota_apply M _ _ _ _ _ Finset.card_empty).trans ?_
        rw [ht1, one_mul]
        rfl
    exact ⟨main t, main, rfl⟩
  have Z0 : ∀ (X : Fin 1 → ComplexLieAlgebraCoordinates D) (ℓ : Module.Dual ℂ V) y, ℓ ((d 0 ω : Alt D V 1) X y) = 0 := fun X ℓ y => by
    rw [hd0, diagonalChevalleyEilenbergValue, Finset.sum_eq_zero fun m _ => ?_]
    · show (0 : ℂ) + ℓ 0 = 0
      rw [map_zero, add_zero]
    · exact mul_eq_zero_of_right _ (ArtinGaloisProofs.DeRhamAugmentation₂.augmentationFunction_closed D j hE (fun _ => v) _ _ ℓ)
  have e1 : AutomorphicCohomology.dExt M.u.w (TfQ M (iota M) ev Yf (determinantNormTwist₃ s) 0 (ω : Alt D V 0)) x ({i₀}, b) = 0 := by
    rw [← h1 0 ω, TfQ_iota_apply M _ _ _ _ _ (Finset.card_singleton i₀)]
    exact mul_eq_zero_of_right _ (Z0 _ ((LinearMap.proj b).comp ev) _)
  set γ : ℝ → ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n := fun t => (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).ex ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).Y i₀) t
  have hχd : HasDerivAt (fun t => χ (γ t)) ((M.l.ex : ℂ) * (Sy.HermitianBasisMatrix₂ q).trace) 0 := by
    have e : γ = fun t => bl p (AutomorphicRepresentationsGL.matrixExpGL (Sy.HermitianBasisMatrix₂ q) t) := funext fun t => exp_basisVector_eq_mulSingle_matrixExp p q t
    rw [e]; exact chi_deriv hb hχ hwt hE hI ha b p _ (Sy.hermitian_conjTranspose_Yv q)
  set ℓ : Module.Dual ℂ V := (LinearMap.proj b).comp ev
  set w0 := (ω : Alt D V 0) (fun m => Yf ((∅ : Finset (ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n)).orderEmbOfFin rfl m))
  have hY0 : (fun τ => rl D j (Y1 D j (Yf i₀)) τ) = Yf i₀ := (frame_Y2_eq_zero_and_rl_and_cj hI hY i₀).2.1
  have hr := dRho_eq hb hχ hE b ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).Y i₀) (Y1 D j (Yf i₀)) (fun t => (hY i₀ t).1) _ hχd (w0 (iota M x))
  rw [hY0] at hr
  have hce := ArtinGaloisProofs.DeRhamAugmentation₂.augmentationFunction_closed D j hE (fun _ => v) (Yf i₀) (iota M x) ℓ
  have hdC : dC D j (fun y => ℓ (w0 y)) (Yf i₀) (iota M x) = rightDerivative₃ D j (fun y => ℓ (w0 y)) (Y1 D j (Yf i₀)) (iota M x) := by
    have z : rightDerivative₃ D j (fun y => ℓ (w0 y)) 0 (iota M x) = 0 := by unfold ArtinGalois.HarmonicFormComparison.rightDerivative₃; simp
    rw [dC, (frame_Y2_eq_zero_and_rl_and_cj hI hY i₀).1, z, mul_zero, add_zero]
  have hdF : HasDerivAt (fun u : ℝ => ℓ (w0 (iota M (x.1 * γ u, x.2)))) (rightDerivative₃ D j (fun y => ℓ (w0 y)) (Y1 D j (Yf i₀)) (iota M x)) 0 := by
    refine (hasDerivAt_right_exp_curve_of_smooth (ω.2.2.1 _ ℓ) (Y1 D j (Yf i₀)) (iota M x)).congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
    show ℓ _ = ℓ _
    rw [← (hY i₀ u).1, ← map_mul]
    exact congrArg (fun z => ℓ (w0 (iota M z))) (Prod.ext rfl (mul_one x.2).symm)
  obtain ⟨g, -, hg, hgv⟩ := key s
  have hg' : g = -((M.l.ex : ℂ) * (Sy.HermitianBasisMatrix₂ q).trace) := by
    have hdv : deriv (fun u => ev (w0 (iota M (x.1 * (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).ex ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).Y i₀) u, x.2))) b) 0 =
        rightDerivative₃ D j (fun y => ℓ (w0 y)) (Y1 D j (Yf i₀)) (iota M x) := hdF.deriv
    rw [hgv, hdv]
    have h3 : rightDerivative₃ D j (fun y => ℓ (w0 y)) (Y1 D j (Yf i₀)) (iota M x) = -dRho D ρi (Yf i₀) (w0 (iota M x)) ℓ :=
      eq_neg_of_add_eq_zero_left (hdC ▸ hce)
    rw [h3, hr, show ev (w0 (iota M x)) b = 1 from hval, mul_one]
    show -(_ + (_ *ᵥ ev (w0 (iota M x))) b) + (_ *ᵥ fun b' => ev (w0 (iota M x)) b') b = _
    ring
  rw [hg s, hg'] at e1
  have e3 : ((2 * s : ℝ) : ℂ) = (M.l.ex : ℂ) := mul_right_cancel₀ hq (by linear_combination e1)
  have e4 : 2 * s = (M.l.ex : ℝ) := by exact_mod_cast e3
  linarith

end ArtinGaloisProofs.CentralOneFormRepresentative
