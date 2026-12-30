import Gln.ArtinConjecture.GaloisFields.Statements.HarmonicForms.Transport
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeRhamAugmentation.AugmentationClosed
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGaloisProofs.DeterminantTwistForms
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
variable {B : Base} {D : Datum B} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
  {S : Set (RamanujanSelberg.Pl D.K)} {A : RamanujanSelberg.Pl D.K → Multiset ℂ} {j : DworkFamily.St.Qb →+* ℂ} {M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A}
  {V : Type} [AddCommGroup V] [Module ℂ V]
  {ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V}
  {ι : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n ≃* RamanujanSelberg.G D.K D.N}
  {ev : V →ₗ[ℂ] (ArtinGalois.ArchimedeanStandardDatum.δN M.l → ℂ)}

def TwistedCoordinates (j : DworkFamily.St.Qb →+* ℂ) (ι : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n ≃* RamanujanSelberg.G D.K D.N) (g : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n) :
    (D.K →+* ℂ) → GL (Fin D.N) ℂ := fun ι' => twistedInfiniteCoordinate D j ι' (ι (g, 1))

theorem Gc_mul (g h : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n) : TwistedCoordinates j ι (g * h) = TwistedCoordinates j ι g * TwistedCoordinates j ι h := by
  funext ι'
  rw [Pi.mul_apply, TwistedCoordinates, TwistedCoordinates, TwistedCoordinates, ← ArtinGaloisProofs.DeRhamAugmentation₂.twistedCoord_mul, ← map_mul, Prod.mk_mul_mk, one_mul]

theorem Gc_one : TwistedCoordinates j ι (1 : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n) = 1 := by
  funext ι'
  rw [TwistedCoordinates, Prod.mk_one_one, map_one, ArtinGaloisProofs.DeRhamAugmentation₂.twistedCoord_eq_twistedCoordHom, map_one]
  rfl

theorem iota_ex (hI : IsStandardIdentification j M ι) (g : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n) (Y : RealLieAlgebraCoordinates D j)
    (h : ∀ ι', Phi D j ι' → twistedInfiniteCoordinate D j ι' (ι (g, 1)) = eU D (rl D j Y ι')) : ι (g, 1) = ex D j Y := by
  apply ArtinGaloisProofs.DeRhamAugmentation₂.eq_of_finitePart_twistedCoordHom D j
  · rw [hI.fin1, ArtinGaloisProofs.DeRhamAugmentation₂.finitePart_archExp]
  · intro ι' hp
    rw [ArtinGaloisProofs.DeRhamAugmentation₂.twistedCoordHom_ex, ← ArtinGaloisProofs.DeRhamAugmentation₂.twistedCoord_eq_twistedCoordHom, h ι' hp]

theorem rho_curve {σ : Representation ℂ (GL (Fin D.N) D.K) V} (hE : IsArchimedeanExtension D j σ ρi)
    (γ : ℝ → ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n) (Y : RealLieAlgebraCoordinates D j) (hc : ∀ t, ι (γ t, 1) = ex D j (t • Y)) (v : V) (ℓ : Module.Dual ℂ V) :
    HasDerivAt (fun t => ℓ (ρi (TwistedCoordinates j ι (γ t)) v)) (dRho D ρi (fun ι' => rl D j Y ι') v ℓ) 0 := by
  obtain ⟨L, hL⟩ := ArtinGaloisProofs.DeRhamAugmentation₂.dRho_lin hE v ℓ
  obtain ⟨h1, h2⟩ := hL (fun ι' => rl D j Y ι')
  rw [h1]
  refine h2.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  have e : TwistedCoordinates j ι (γ t) = fun ι' => eU D ((t : ℂ) • rl D j Y ι') := by
    funext ι'
    rw [TwistedCoordinates, hc, ArtinGaloisProofs.DeRhamAugmentation₂.twistedCoord_eq_twistedCoordHom, ArtinGaloisProofs.DeRhamAugmentation₂.twistedCoordHom_ex, ArtinGaloisProofs.DeRhamAugmentation₂.lieComponent_smul]
  simp only [e]

variable (hev : Function.Bijective ev) {χ : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n → ℂ}
  (hχ : ∀ g v, ev (ρi (TwistedCoordinates j ι g) v) = χ g • (M.u.w.W g *ᵥ ev v))
include hev hχ

theorem chi_one (b : ArtinGalois.ArchimedeanStandardDatum.δN M.l) : χ 1 = 1 := by
  obtain ⟨v, hv⟩ := hev.2 (Pi.single b 1)
  have h := congrFun (hχ 1 v) b
  rw [Gc_one, map_one, Module.End.one_apply, map_one, Matrix.one_mulVec, hv] at h
  simpa using h.symm

theorem chi_mul (b : ArtinGalois.ArchimedeanStandardDatum.δN M.l) (g h : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n) : χ (g * h) = χ g * χ h := by
  obtain ⟨v, hv⟩ := hev.2 (M.u.w.W (g * h)⁻¹ *ᵥ Pi.single b 1)
  have e : M.u.w.W (g * h) *ᵥ ev v = Pi.single b 1 := by
    rw [hv, Matrix.mulVec_mulVec, ← map_mul, mul_inv_cancel, map_one, Matrix.one_mulVec]
  have h1 := hχ (g * h) v
  rw [Gc_mul, map_mul, Module.End.mul_apply, hχ, hχ, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← map_mul, e,
    smul_smul] at h1
  have h2 := congrFun h1 b
  simpa using h2.symm

theorem chi_diff {σ : Representation ℂ (GL (Fin D.N) D.K) V} (hE : IsArchimedeanExtension D j σ ρi) (b : ArtinGalois.ArchimedeanStandardDatum.δN M.l)
    (γ : ℝ → ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n) (h0 : γ 0 = 1) (Y : RealLieAlgebraCoordinates D j) (hc : ∀ t, ι (γ t, 1) = ex D j (t • Y)) (w : ℂ)
    (hW : HasDerivAt (fun t => M.u.w.W (γ t) b b) w 0) : DifferentiableAt ℝ (fun t => χ (γ t)) 0 := by
  obtain ⟨v, hv⟩ := hev.2 (Pi.single b 1)
  let ℓ : Module.Dual ℂ V := (LinearMap.proj b).comp ev
  have hf := rho_curve (ι := ι) hE γ Y hc v ℓ
  have hne : M.u.w.W (γ 0) b b ≠ 0 := by rw [h0, map_one, Matrix.one_apply_eq]; exact one_ne_zero
  refine (hf.differentiableAt.div hW.differentiableAt hne).congr_of_eventuallyEq ?_
  filter_upwards [hW.continuousAt.eventually_ne hne] with t ht
  have e := congrFun (hχ (γ t) v) b
  rw [hv] at e
  simp only [Pi.smul_apply, Matrix.mulVec_single_one, smul_eq_mul, Matrix.col_apply] at e
  show χ (γ t) = ℓ (ρi (TwistedCoordinates j ι (γ t)) v) / M.u.w.W (γ t) b b
  rw [show ℓ (ρi (TwistedCoordinates j ι (γ t)) v) = χ (γ t) * M.u.w.W (γ t) b b from e, mul_div_assoc, div_self ht, mul_one]

theorem dRho_eq {σ : Representation ℂ (GL (Fin D.N) D.K) V} (hE : IsArchimedeanExtension D j σ ρi) (b : ArtinGalois.ArchimedeanStandardDatum.δN M.l)
    (Z : (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).g) (Y : RealLieAlgebraCoordinates D j)
    (hc : ∀ t, ι ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).ex Z t, 1) = ex D j (t • Y)) (c : ℂ)
    (hd : HasDerivAt (fun t => χ ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).ex Z t)) c 0) (v : V) :
    dRho D ρi (fun ι' => rl D j Y ι') v ((LinearMap.proj b).comp ev) = c * ev v b + (M.u.w.dW Z *ᵥ ev v) b := by
  have hf := rho_curve (ι := ι) hE (fun t => (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).ex Z t) Y hc v ((LinearMap.proj b).comp ev)
  have hW : HasDerivAt (fun t => (M.u.w.W ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).ex Z t) *ᵥ ev v) b) ((M.u.w.dW Z *ᵥ ev v) b) 0 := by
    simp only [Matrix.mulVec, dotProduct]
    exact HasDerivAt.fun_sum fun b' _ => (M.u.w.hasDerivAtCoefficient Z b b').mul_const _
  have h0 : (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).ex Z 0 = 1 := UnitaryBaseChange.SP.ex_zero' (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).toLG Z
  have hp := hd.mul hW
  simp only [h0, map_one, Matrix.one_mulVec, chi_one hev hχ b, one_mul] at hp
  refine hf.unique (hp.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_))
  have e := congrFun (hχ ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).ex Z t) v) b
  exact e

end ArtinGaloisProofs.DeterminantTwistForms
end
