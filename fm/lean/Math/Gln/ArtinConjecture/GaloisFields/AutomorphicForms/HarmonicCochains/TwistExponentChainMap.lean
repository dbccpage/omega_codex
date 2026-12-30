import Gln.ArtinConjecture.GaloisFields.Statements.HarmonicForms.ComparisonMap
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeterminantTwist.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeRhamAugmentation.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeRhamDifferential.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ParabolicCohomology.ParabolicSubgroups
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGaloisProofs.CochainRepresentationModel
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
open ArtinGaloisProofs.DeterminantTwistForms

theorem exists_trace (n : ℕ) : ∃ q : Sy.ιP (n + 1), (Sy.HermitianBasisMatrix₂ q).trace ≠ 0 := by
  by_contra h
  push Not at h
  have h1 := congrArg Matrix.trace (Sy.sum_ip_smul_Yv_of_hermitian (Z := (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) (by simp))
  simp only [Matrix.trace_sum, Matrix.trace_smul, h, smul_zero, Finset.sum_const_zero, Matrix.trace_one, Fintype.card_fin] at h1
  exact (Nat.cast_ne_zero.2 n.succ_ne_zero) h1.symm

theorem pin {B : Base} {D : Datum B} {j : DworkFamily.St.Qb →+* ℂ} {wt : (D.K →+* ℂ) → Fin D.N → ℤ} {V : Type}
    [AddCommGroup V] [Module ℂ V] {σ : Representation ℂ (GL (Fin D.N) D.K) V}
    {ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V} {U : Subgroup (FiniteAdelicGL₁₁ D)}
    {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
    {S : Set (RamanujanSelberg.Pl D.K)} {A : RamanujanSelberg.Pl D.K → Multiset ℂ} {M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A}
    {ι : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n ≃* RamanujanSelberg.G D.K D.N} {ev : V →ₗ[ℂ] (ArtinGalois.ArchimedeanStandardDatum.δN M.l → ℂ)}
    {Yf : ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n → ComplexLieAlgebraCoordinates D} {tw : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n → ℂ}
    (hwt : ArtinGalois.RCt.IsWt wt σ) (hE : IsArchimedeanExtension D j σ ρi) (hL : Lev D U Uw S)
    (ha : ∀ τ k, M.l.a τ k = wt τ (Fin.cast M.hN.symm k)) (hI : IsStandardIdentification j M ι) (hEv : IsCoefficientIntertwiner j M ρi ι ev)
    (hY : IsBasisVectorTransport j M ι Yf) (htwO : IsRealPowerOfAbsDet M tw)
    (hcm : ∀ d' : ∀ n, Om D j ρi U n → Om D j ρi U (n + 1), IsChevalleyEilenbergOnForms D j ρi U d' →
      ∀ k (ω : Om D j ρi U k), TfQ M ι ev Yf tw (k + 1) (d' k ω) = AutomorphicCohomology.dExt M.u.w (TfQ M ι ev Yf tw k ω))
    (v : V) (hv : v ≠ 0) : tw = determinantNormTwist₃ (M.l.ex / 2) := by
  obtain ⟨s, hs⟩ := htwO
  have htwE : tw = determinantNormTwist₃ s := funext hs
  subst htwE
  obtain ⟨hev, χ, hχ⟩ := hEv
  obtain ⟨d, hd⟩ := ArtinGalois.HarmonicFormComparison.dRd_holds D j wt σ ρi hwt hE U Uw S hL
  obtain ⟨aug, haug, -, hker⟩ := ArtinGalois.HarmonicFormComparison.deRhamAugmentation_holds D j wt σ ρi hwt hE U Uw S hL
  let ω : Om D j ρi U 0 := aug.hom (⟨fun _ => v, fun _ _ _ => rfl⟩ : LevelInvariantFunctions₂ D (R := ℂ) (M := V) U)
  have hω0 : (d 0).hom ω = 0 := (hker _ hd ω).2 ⟨_, rfl⟩
  have hval : ∀ X x, (ω : Alt D V 0) X x = ρi (fun ι => twistedInfiniteCoordinate D j ι x)⁻¹ v := fun X x => haug _ X x
  set T := TfQ M ι ev Yf (determinantNormTwist₃ s) 0 (ω : Alt D V 0) with hT
  obtain ⟨p⟩ := ArtinGaloisProofs.cohn.nonempty_complexPlaces₄ (E := D.K)
  obtain ⟨q, hq⟩ := exists_trace M.n
  set i : ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n := toLex ⟨p, q⟩ with hi
  let x : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n := 1
  obtain ⟨b, hb⟩ : ∃ b, ev ((ω : Alt D V 0) Fin.elim0 (ι x)) b ≠ 0 := by
    by_contra h
    push Not at h
    apply hv
    have h1 : ev ((ω : Alt D V 0) Fin.elim0 (ι x)) = ev 0 := by rw [map_zero]; exact funext h
    have h2 := hev.1 h1
    rw [hval] at h2
    simpa [← Module.End.mul_apply, ← map_mul] using congrArg (ρi (fun τ => twistedInfiniteCoordinate D j τ (ι x))) h2
  have hX : ∀ y b', T y (∅, b') = determinantNormTwist₃ s y * ev ((ω : Alt D V 0) Fin.elim0 (ι y)) b' := fun y b' => by
    have hX' : ∀ Q (hQ : Q.card = 0), T y (Q, b') =
      determinantNormTwist₃ s y * ev ((ω : Alt D V 0) (fun r => Yf (Q.orderEmbOfFin hQ r)) (ι y)) b' := fun Q hQ => dif_pos hQ
    refine (hX' ∅ Finset.card_empty).trans ?_
    rw [show (fun r : Fin 0 => Yf ((∅ : Finset (ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n)).orderEmbOfFin Finset.card_empty r)) = Fin.elim0 from
      funext fun r => r.elim0]
  have h0 : AutomorphicCohomology.dExt M.u.w T x ({i}, b) = 0 := by
    rw [hT, ← hcm _ hd 0 ω, hω0]
    simp [TfQ]
  have h1 := (differential_apply_eq_signed_sum _ _ _ ({i} : Finset (ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n)) b).symm.trans h0
  simp only [Finset.sum_singleton, Finset.erase_singleton, Finset.filter_empty, Finset.card_empty, pow_zero, one_mul] at h1
  set γ : ℝ → ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n := fun t => (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).ex ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).Y i) t with hγ
  set c : ℂ := (M.l.ex : ℂ) * (Sy.HermitianBasisMatrix₂ q).trace with hc
  set c' : ℂ := ((2 * s : ℝ) : ℂ) * (Sy.HermitianBasisMatrix₂ q).trace with hc'
  have hbl : ∀ t, γ t = bl p (AutomorphicRepresentationsGL.matrixExpGL (Sy.HermitianBasisMatrix₂ q) t) := fun t => exp_basisVector_eq_mulSingle_matrixExp p q t
  have hχd : HasDerivAt (fun t => χ (γ t)) c 0 := by
    rw [funext hbl]; exact chi_deriv hev hχ hwt hE hI ha b p _ (Sy.hermitian_conjTranspose_Yv q)
  have htw : HasDerivAt (fun t => determinantNormTwist₃ s (x.1 * γ t, x.2)) (c' * determinantNormTwist₃ s x) 0 := tw_deriv s x p q
  obtain ⟨h2, hz, hanti⟩ := frame_Y2_eq_zero_and_rl_and_cj hI hY i
  have e1 : ∀ t, ι (x.1 * γ t, x.2) = ι x * ex D j (t • Y1 D j (Yf i)) := fun t => by
    rw [← (hY i t).1, ← map_mul]; exact congrArg ι (Prod.ext rfl (mul_one x.2).symm)
  have hF : ∀ b', HasDerivAt (fun t => T (x.1 * γ t, x.2) (∅, b'))
      (c' * determinantNormTwist₃ s x * ev ((ω : Alt D V 0) Fin.elim0 (ι x)) b' +
        determinantNormTwist₃ s x * ArtinGalois.HarmonicFormComparison.rightDerivative₃ D j (fun y => ev ((ω : Alt D V 0) Fin.elim0 y) b') (Y1 D j (Yf i)) (ι x)) 0 := fun b' => by
    have h1 := hasDerivAt_right_exp_curve_of_smooth (ω.2.2.1 Fin.elim0 ((LinearMap.proj b').comp ev)) (Y1 D j (Yf i)) (ι x)
    have e0 : x.1 * γ 0 = x.1 := by rw [hbl, AutomorphicRepresentationsGL.Loc.expG_zero, map_one, mul_one]
    have h3 := htw.mul h1
    simp only [e0, zero_smul, ArtinGaloisProofs.DeRhamAugmentation₂.ex_zero, mul_one, LinearMap.comp_apply, LinearMap.proj_apply, Prod.mk.eta] at h3
    refine h3.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    show T _ _ = _
    rw [hX, e1]
    rfl
  have hD : AutomorphicCohomology.rightDerivative (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n) ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).Y i) T x (∅, b) =
      c' * determinantNormTwist₃ s x * ev ((ω : Alt D V 0) Fin.elim0 (ι x)) b +
        determinantNormTwist₃ s x * ArtinGalois.HarmonicFormComparison.rightDerivative₃ D j (fun y => ev ((ω : Alt D V 0) Fin.elim0 y) b) (Y1 D j (Yf i)) (ι x) := by
    have hdiff : DifferentiableAt ℝ (fun t => T (x.1 * γ t, x.2)) 0 := differentiableAt_pi.2 fun Qb => by
      obtain ⟨Q, b'⟩ := Qb
      by_cases hQ : Q = ∅
      · subst hQ; exact (hF b').differentiableAt
      · exact ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq (Eventually.of_forall fun t =>
          dif_neg fun h => hQ (Finset.card_eq_zero.1 h))).differentiableAt
    exact (hasDerivAt_pi.1 hdiff.hasDerivAt (∅, b)).unique (hF b)
  have hw : (M.u.w.dW ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).Y i) *ᵥ fun b' => T x (∅, b')) b = determinantNormTwist₃ s x *
      (M.u.w.dW ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).Y i) *ᵥ ev ((ω : Alt D V 0) Fin.elim0 (ι x))) b := by
    refine Eq.trans (Finset.sum_congr rfl fun b' _ => ?_) (Finset.mul_sum _ _ _).symm
    show _ * T x (∅, b') = _
    rw [hX]; ring
  have hce := hd 0 ω (fun _ : Fin 1 => Yf i) (ι x) ((LinearMap.proj b).comp ev)
  simp only [hω0] at hce
  rw [diagonalChevalleyEilenbergValue, pair_zero ρi U 0 ω _ (fun _ τ => hanti τ), map_zero, add_zero, Fin.sum_univ_one] at hce
  rw [show Fin.removeNth (0 : Fin 1) (fun _ : Fin 1 => Yf i) = Fin.elim0 from funext fun r => r.elim0] at hce
  have hr := dRho_eq hev hχ hE b ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).Y i) (Y1 D j (Yf i)) (fun t => (hY i t).1) c hχd
    ((ω : Alt D V 0) Fin.elim0 (ι x))
  rw [hz] at hr
  have hdC : dC D j (fun y => ((LinearMap.proj b).comp ev : Module.Dual ℂ V) ((ω : Alt D V 0) Fin.elim0 y)) (Yf i) (ι x) =
      ArtinGalois.HarmonicFormComparison.rightDerivative₃ D j (fun y => ev ((ω : Alt D V 0) Fin.elim0 y) b) (Y1 D j (Yf i)) (ι x) := by
    rw [ArtinGalois.HarmonicFormComparison.dC, h2]; simp [ArtinGalois.HarmonicFormComparison.rightDerivative₃]
  rw [hr, hdC] at hce
  simp only [Fin.val_zero, pow_zero, one_mul, ZeroMemClass.coe_zero] at hce
  rw [show (0 : Alt D V 1) (fun _ : Fin 1 => Yf i) (ι x) = 0 from rfl, map_zero] at hce
  rw [hD, hw] at h1
  have key : (c' - c) * (determinantNormTwist₃ s x * ev ((ω : Alt D V 0) Fin.elim0 (ι x)) b) = 0 := by
    linear_combination h1 + determinantNormTwist₃ s x * hce
  have htx : determinantNormTwist₃ s x ≠ 0 := Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos (AutomorphicRepresentationsGL.ideleNorm_pos₂ _) _).ne'
  have hcc : c' = c := sub_eq_zero.1 ((mul_eq_zero.1 key).resolve_right (mul_ne_zero htx hb))
  have : ((2 * s : ℝ) : ℂ) = (M.l.ex : ℂ) := mul_right_cancel₀ hq hcc
  have : 2 * s = M.l.ex := Complex.ofReal_injective this
  rw [show s = M.l.ex / 2 by linarith]

end ArtinGaloisProofs.CochainRepresentationModel
