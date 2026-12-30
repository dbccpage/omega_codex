import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeterminantTwist.OrderedSums
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeterminantTwist.Twist
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.DeterminantTwistForms
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI

theorem hasDerivAt_right_exp_curve_of_smooth {B : Base} {D : Datum B} {j : DworkFamily.St.Qb →+* ℂ} {F : RamanujanSelberg.G D.K D.N → ℂ} (hF : IsSmoothAtInfinity₂ D j F) (Y : RealLieAlgebraCoordinates D j)
    (x : RamanujanSelberg.G D.K D.N) : HasDerivAt (fun t : ℝ => F (x * ex D j (t • Y))) (rightDerivative₃ D j F Y x) 0 := by
  have h := ((hF x).differentiable (by decide)) 0
  have hl : HasDerivAt (fun t : ℝ => t • Y) Y 0 := by simpa using (hasDerivAt_id (0 : ℝ)).smul_const Y
  have h' : HasFDerivAt (fun Y' : RealLieAlgebraCoordinates D j => F (x * ex D j Y')) (fderiv ℝ (fun Y' : RealLieAlgebraCoordinates D j => F (x * ex D j Y')) 0) ((0 : ℝ) • Y) := by
    rw [zero_smul]; exact h.hasFDerivAt
  exact h'.comp_hasDerivAt (0 : ℝ) hl

variable {B : Base} {D : Datum B} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
  {S : Set (RamanujanSelberg.Pl D.K)} {A : RamanujanSelberg.Pl D.K → Multiset ℂ} {j : DworkFamily.St.Qb →+* ℂ} {M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A}
  {ι : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n ≃* RamanujanSelberg.G D.K D.N}

theorem frame_Y2_eq_zero_and_rl_and_cj (hI : IsStandardIdentification j M ι) {Yf : ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n → ComplexLieAlgebraCoordinates D} (hY : IsBasisVectorTransport j M ι Yf) (i : ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n) :
    Y2 D j (Yf i) = 0 ∧ (fun τ => rl D j (Y1 D j (Yf i)) τ) = Yf i ∧ ∀ τ, Yf i (cj D τ) = -(Yf i τ) := by
  obtain ⟨p, q⟩ := i
  have h2 := (hY (toLex ⟨p, q⟩) 0).2
  obtain ⟨Y', hY', -, hh⟩ := curve hI p (Sy.HermitianBasisMatrix₂ q)
  have e : Y1 D j (Yf (toLex ⟨p, q⟩)) = Y' := ex_inj _ _ fun t => by
    exact ((hY (toLex ⟨p, q⟩) t).1).symm.trans
      ((congrArg (fun g => ι (g, 1)) (exp_basisVector_eq_mulSingle_matrixExp p q t)).trans (hY' t))
  have := anti (j := j) (Yf (toLex ⟨p, q⟩)) h2 (by rw [e]; exact hh (Sy.hermitian_conjTranspose_Yv q))
  exact ⟨h2, this.1, this.2⟩

end ArtinGaloisProofs.DeterminantTwistForms

namespace ArtinGalois.HarmonicFormComparison
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
open ArtinGaloisProofs.DeterminantTwistForms

set_option maxHeartbeats 800000 in
theorem _root_.ArtinGalois.HarmonicFormComparison.detTwistChainMap_holds : ArtinGalois.HarmonicFormComparison.DetTwistChainMap := by
  unfold ArtinGalois.HarmonicFormComparison.DetTwistChainMap
  intro B D j wt V _ _ σ ρi U Uw S f A hn hH M ha ι ev Yf hI hEv hY
  obtain ⟨-, hwt, hE, -⟩ := hH
  obtain ⟨hev, χ, hχ⟩ := hEv
  refine ⟨determinantNormTwist₃ (M.l.ex / 2), ⟨_, fun x => rfl⟩, fun d hd k ω => ?_⟩
  funext x ⟨P, b⟩
  refine Eq.trans ?_ (differential_apply_eq_signed_sum _ _ _ P b).symm
  set T := TfQ M ι ev Yf (determinantNormTwist₃ (M.l.ex / 2)) k (ω : Alt D V k) with hT
  by_cases hP : P.card = k + 1
  swap
  · rw [Finset.sum_eq_zero]
    · exact dif_neg hP
    intro i hi
    have hne : (P.erase i).card ≠ k := fun h => hP (by rw [← Finset.card_erase_add_one hi, h])
    have hc : ∀ y b', T y (P.erase i, b') = 0 := fun y b' => dif_neg hne
    have hu : AutomorphicCohomology.rightDerivative (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n) ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).Y i) T x (P.erase i, b) = 0 := by
      unfold AutomorphicCohomology.rightDerivative
      by_cases hdf : DifferentiableAt ℝ (fun t => T (x.1 * (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).ex ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).Y i) t, x.2)) 0
      · refine (hasDerivAt_pi.1 hdf.hasDerivAt (P.erase i, b)).unique ?_
        simpa only [hc] using hasDerivAt_const (0 : ℝ) (0 : ℂ)
      · rw [deriv_zero_of_not_differentiableAt hdf]; rfl
    have hw : (M.u.w.dW ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).Y i) *ᵥ fun b' => T x (P.erase i, b')) b = 0 :=
      Finset.sum_eq_zero fun b' _ => mul_eq_zero_of_right _ (hc x b')
    exact mul_eq_zero_of_right _ ((congrArg₂ (· + ·) hu hw).trans (add_zero 0))
  rw [sum_pos P hP]
  refine (dif_pos hP).trans ?_
  set e := P.orderEmbOfFin hP with he
  show determinantNormTwist₃ (M.l.ex / 2) x * ((LinearMap.proj b).comp ev : Module.Dual ℂ V) (((d k ω : Om D j ρi U (k + 1)) : Alt D V (k + 1)) (fun m => Yf (e m)) (ι x)) = _
  rw [hd, diagonalChevalleyEilenbergValue, pair_zero ρi U k ω _ (fun m τ => (frame_Y2_eq_zero_and_rl_and_cj hI hY (e m)).2.2 τ), map_zero, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [card_filter_lt_erase_orderEmbOfFin P hP m]
  have hcard : (P.erase (e m)).card = k := by
    rw [Finset.card_erase_of_mem (P.orderEmbOfFin_mem hP m), hP]; rfl
  have hX : ∀ Q (hQ : Q.card = k) y b', T y (Q, b') =
      determinantNormTwist₃ (M.l.ex / 2) y * ev ((ω : Alt D V k) (fun r => Yf (Q.orderEmbOfFin hQ r)) (ι y)) b' := fun Q hQ y b' => dif_pos hQ
  obtain ⟨h2, hz, -⟩ := frame_Y2_eq_zero_and_rl_and_cj hI hY (e m)
  obtain ⟨p, q, hi⟩ : ∃ p q, e m = toLex ⟨p, q⟩ := ⟨(ofLex (e m)).1, (ofLex (e m)).2, rfl⟩
  set i := e m with hi'
  set c : ℂ := (M.l.ex : ℂ) * (Sy.HermitianBasisMatrix₂ q).trace with hc
  set γ : ℝ → ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n := fun t => (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).ex ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).Y i) t with hγ
  have hbl : ∀ t, γ t = bl p (AutomorphicRepresentationsGL.matrixExpGL (Sy.HermitianBasisMatrix₂ q) t) := fun t => by
    show (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).ex ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).Y i) t = _
    rw [hi]; exact exp_basisVector_eq_mulSingle_matrixExp p q t
  have hχd : HasDerivAt (fun t => χ (γ t)) c 0 := by
    rw [funext hbl]; exact chi_deriv hev hχ hwt hE hI ha b p _ (Sy.hermitian_conjTranspose_Yv q)
  have htw : HasDerivAt (fun t => determinantNormTwist₃ (M.l.ex / 2) (x.1 * γ t, x.2)) (c * determinantNormTwist₃ (M.l.ex / 2) x) 0 := by
    refine (tw_deriv (M.l.ex / 2) x p q).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_) |>.congr_deriv ?_
    · show determinantNormTwist₃ _ (x.1 * (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).ex ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).Y i) t, x.2) = _
      rw [hi]
    · rw [hc]; push_cast; ring
  have hF : ∀ (Q : Finset (ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n)) (hQ : Q.card = k) b',
      HasDerivAt (fun t => T (x.1 * γ t, x.2) (Q, b'))
        (c * determinantNormTwist₃ (M.l.ex / 2) x * ev ((ω : Alt D V k) (fun r => Yf (Q.orderEmbOfFin hQ r)) (ι x)) b' +
          determinantNormTwist₃ (M.l.ex / 2) x * rightDerivative₃ D j (fun y => ev ((ω : Alt D V k) (fun r => Yf (Q.orderEmbOfFin hQ r)) y) b') (Y1 D j (Yf i)) (ι x)) 0 := by
    intro Q hQ b'
    have h1 := hasDerivAt_right_exp_curve_of_smooth (ω.2.2.1 (fun r => Yf (Q.orderEmbOfFin hQ r)) ((LinearMap.proj b').comp ev)) (Y1 D j (Yf i)) (ι x)
    have e1 : ∀ t, ι (x.1 * γ t, x.2) = ι x * ex D j (t • Y1 D j (Yf i)) := fun t => by
      rw [← (hY i t).1, ← map_mul]; exact congrArg ι (Prod.ext rfl (mul_one x.2).symm)
    have e0 : x.1 * γ 0 = x.1 := by rw [hbl, AutomorphicRepresentationsGL.Loc.expG_zero, map_one, mul_one]
    have h3 := htw.mul h1
    simp only [e0, zero_smul, ArtinGaloisProofs.DeRhamAugmentation₂.ex_zero, mul_one, LinearMap.comp_apply, LinearMap.proj_apply, Prod.mk.eta] at h3
    refine h3.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    show T _ _ = _
    rw [hX Q hQ, e1]
    rfl
  let Dv : Finset (ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n) × ArtinGalois.ArchimedeanStandardDatum.δN M.l → ℂ := fun Qb => if hQ : Qb.1.card = k then
      c * determinantNormTwist₃ (M.l.ex / 2) x * ev ((ω : Alt D V k) (fun r => Yf (Qb.1.orderEmbOfFin hQ r)) (ι x)) Qb.2 +
        determinantNormTwist₃ (M.l.ex / 2) x * rightDerivative₃ D j (fun y => ev ((ω : Alt D V k) (fun r => Yf (Qb.1.orderEmbOfFin hQ r)) y) Qb.2) (Y1 D j (Yf i)) (ι x)
    else 0
  have hD : AutomorphicCohomology.rightDerivative (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n) ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).Y i) T x = Dv := by
    unfold AutomorphicCohomology.rightDerivative
    refine HasDerivAt.deriv (hasDerivAt_pi.2 fun Qb => ?_)
    obtain ⟨Q, b'⟩ := Qb
    by_cases hQ : Q.card = k
    · simp only [Dv, dif_pos hQ]; exact hF Q hQ b'
    · simp only [Dv, dif_neg hQ]
      exact (hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq (Eventually.of_forall fun t => dif_neg hQ)
  have herase : (fun r => Yf ((P.erase i).orderEmbOfFin hcard r)) = Fin.removeNth m (fun r => Yf (e r)) := by
    funext r
    exact congrArg Yf (congrFun (erase_orderEmbOfFin_eq_succAbove P hP m hcard) r)
  have hr := dRho_eq hev hχ hE b ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).Y i) (Y1 D j (Yf i)) (fun t => (hY i t).1) c hχd
    ((ω : Alt D V k) (Fin.removeNth m (fun r => Yf (e r))) (ι x))
  rw [hz] at hr
  rw [hr]
  have hdC : dC D j (fun y => ((LinearMap.proj b).comp ev : Module.Dual ℂ V) ((ω : Alt D V k) (Fin.removeNth m (fun r => Yf (e r))) y)) (Yf i) (ι x) =
      rightDerivative₃ D j (fun y => ev ((ω : Alt D V k) (Fin.removeNth m (fun r => Yf (e r))) y) b) (Y1 D j (Yf i)) (ι x) := by
    rw [dC, h2]
    simp [rightDerivative₃]
  rw [hdC]
  have hw : (M.u.w.dW ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).Y i) *ᵥ fun b' => T x (P.erase i, b')) b = determinantNormTwist₃ (M.l.ex / 2) x *
      (M.u.w.dW ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).Y i) *ᵥ ev ((ω : Alt D V k) (Fin.removeNth m (fun r => Yf (e r))) (ι x))) b := by
    refine Eq.trans (Finset.sum_congr rfl fun b' _ => ?_) (Finset.mul_sum _ _ _).symm
    show _ * T x (P.erase i, b') = _
    rw [hX _ hcard, herase]
    ring
  rw [hD]
  refine Eq.trans ?_ (congrArg (fun z => (-1 : ℂ) ^ (m : ℕ) * (Dv (P.erase i, b) + z)) hw.symm)
  simp only [Dv, dif_pos hcard, herase]
  ring

end ArtinGalois.HarmonicFormComparison
end
