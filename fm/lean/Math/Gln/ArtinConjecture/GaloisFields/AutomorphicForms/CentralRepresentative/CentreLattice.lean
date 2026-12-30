import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CentralRepresentative.DeterminantNorm
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ParabolicCohomology.ParabolicSubgroups
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeterminantTwist.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FormTransport.CoefficientIsomorphism
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGaloisProofs.CentralOneFormRepresentative
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
open ArtinGaloisProofs.StandardAdelicIdentification (iota toAdelicGroup)
open ArtinGaloisProofs.DeterminantTwistForms (determinantNormTwist₃)

variable {B : Base} {D : Datum B} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
  {S : Set (RamanujanSelberg.Pl D.K)} {A : RamanujanSelberg.Pl D.K → Multiset ℂ}
variable (M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A) {j : DworkFamily.St.Qb →+* ℂ}
variable {V : Type} [AddCommGroup V] [Module ℂ V] {wt : (D.K →+* ℂ) → Fin D.N → ℤ}
  {σ : Representation ℂ (GL (Fin D.N) D.K) V} {ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V}

theorem rho_cK_eq_determinantAbsoluteValue_smul (hwt : ArtinGalois.RCt.IsWt wt σ) (hE : IsArchimedeanExtension D j σ ρi)
    (ha : ∀ τ k, M.l.a τ k = wt τ (Fin.cast M.hN.symm k)) (t : ℝ) (v : V) :
    ρi (cK D j t) v = ((DeterminantAbsoluteValue M (cA D j t) ^ (M.l.ex / 2) : ℝ) : ℂ) • v := by
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun ℓ => ?_)
  rw [map_sub, map_smul, ArtinGaloisProofs.DeterminantTwistForms.rho_scal hwt hE (fun _ => Real.exp t) (fun _ => Real.exp_pos t) v ℓ (cK D j t) ?_,
    smul_eq_mul, sub_eq_zero]
  · congr 1
    rw [detNorm_cA_eq_exp, ← Real.exp_mul, ArtinGaloisProofs.DeterminantTwistForms.WeightScalarValue]
    have e : ∀ τ : D.K →+* ℂ, ((Real.exp t : ℝ) : ℂ) ^ (∑ k, wt τ k) = ((Real.exp (t * ∑ k, (M.l.a τ k : ℝ)) : ℝ) : ℂ) := fun τ => by
      have h1 : (∑ k, (M.l.a τ k : ℝ)) = ((∑ k, wt τ k : ℤ) : ℝ) := by
        push_cast
        refine Fintype.sum_equiv (finCongr M.hN.symm) _ _ fun k => ?_
        rw [ha]; rfl
      rw [h1, Real.exp_mul, Real.rpow_intCast, Complex.ofReal_zpow]
    simp only [e, ← Complex.ofReal_mul, ← Complex.ofReal_prod]
    congr 1
    simp only [← Real.exp_add, ← Real.exp_sum]
    congr 1
    rw [← ArtinGaloisProofs.cohn.sum_emb (fun τ => t * ∑ k, (M.l.a τ k : ℝ)), ← Finset.mul_sum]
    have hc : (Fintype.card (AutomorphicRepresentationsGL.CP D.K) : ℝ) ≠ 0 := by
      intro h
      have := den_pos M
      simp [h] at this
    have hn : ((M.n : ℝ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero M.n
    have hN : (D.N : ℝ) = (M.n : ℝ) + 1 := by rw [M.hN]; push_cast; ring
    rw [ArtinGalois.RCt.WeightWithModels.ex, hN]
    push_cast
    field_simp
  · intro τ
    rw [cK_val_eq_exp, zV]
    have hd : ∀ c : ℂ, NormedSpace.exp (c • (1 : Matrix (Fin D.N) (Fin D.N) ℂ)) = Complex.exp c • 1 := fun c => by
      rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.exp_diagonal, ← Matrix.diagonal_smul]
      congr 1; funext a; simp [Complex.exp_eq_exp_ℂ]
    split_ifs
    · rw [hd, Complex.ofReal_exp]
    · rw [smul_neg, ← neg_smul, hd, Complex.exp_neg, Complex.ofReal_exp]

theorem finitePart_centralElement (t : ℝ) : adelicFinitePart D (cA D j t) = 1 := ArtinGaloisProofs.DeRhamAugmentation₂.finitePart_archExp D j _

theorem lattice_exists_iota_eq_rationalPoints_mul_cA (x : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n) (hx : x ∈ M.u.Γ) :
    ∃ (γ : GL (Fin D.N) D.K) (t : ℝ), iota M x = rationalPointsToAdelic D γ * cA D j t := by
  obtain ⟨h, hh, rfl⟩ := hx
  set zc : AutomorphicRepresentationsGL.GA D.K (Fin (M.n + 1)) := AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI (Real.log 2)) with hzc
  have hn : (Subgroup.zpowers zc).Normal := ⟨fun a ha g => by
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 ha
    have hc : Commute zc g := ArtinGaloisProofs.StandardAdelicIdentification.scA_mul_comm _ g
    have : g * zc ^ m * g⁻¹ = zc ^ m := by rw [(hc.zpow_left m).symm.eq, mul_inv_cancel_right]
    rw [this]; exact ha⟩
  obtain ⟨a, ⟨γ, rfl⟩, b, hb, rfl⟩ := Subgroup.mem_sup_of_normal_right.1
    (show h ∈ (AutomorphicRepresentationsGL.rationalToAdelicGL₄ D.K (Fin (M.n + 1))).range ⊔ Subgroup.zpowers zc from hh)
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 hb
  obtain ⟨γ0, rfl⟩ := (ArtinGaloisProofs.StandardAdelicIdentification.cE M.hN D.K).surjective γ
  set E := ArtinGalois.ArchimedeanStandardDatum.eH D.K M.n
  have h2 : (E zc).2 = 1 :=
    (congrArg (UnitaryTraceFormula.e0 D.K (M.n + 1)).symm (map_one (Matrix.GeneralLinearGroup.scalar (Fin (M.n + 1))))).trans
      (map_one (UnitaryTraceFormula.e0 D.K (M.n + 1)).symm)
  have hz : iota M (E zc) = cA D j (Real.log 2) := by
    rw [show E zc = ((E zc).1, 1) from Prod.ext rfl h2]
    have hF : ∀ h : RamanujanSelberg.G D.K D.N, adelicFinitePart D h = 1 → ArtinGaloisProofs.drd.FinOne D h := fun h hf =>
      (ArtinGaloisProofs.drd.finOne_iff D h).2 fun a b => (congrArg (fun u : FiniteAdelicGL₁₁ D => u.val a b) hf).trans Matrix.one_apply
    refine ArtinGaloisProofs.drd.eq_of_twistedCoord_eq_on_cmType D j (hF _ (ArtinGaloisProofs.StandardAdelicIdentification.fin1 M _)) (hF _ (finitePart_centralElement _)) fun τ hP => ?_
    rw [show twistedInfiniteCoordinate D j τ (cA D j _) = cK D j _ τ from (ArtinGaloisProofs.drd.kap_inf D j (Z1 D j) _).2 τ]
    apply (ArtinGaloisProofs.StandardAdelicIdentification.cE M.hN ℂ).injective
    rw [ArtinGaloisProofs.StandardAdelicIdentification.generalLinearMap_apply, ArtinGaloisProofs.StandardAdelicIdentification.generalLinearMap_apply, ArtinGaloisProofs.StandardAdelicIdentification.infinite_component_eq M j _ τ hP]
    have hg : (E zc).1 (plQ τ) = Matrix.GeneralLinearGroup.scalar (Fin (M.n + 1))
        (Units.mk0 (Complex.exp (Real.log 2 : ℂ)) (Complex.exp_ne_zero _)) :=
      ((ArtinGaloisProofs.StandardAdelicIdentification.eH_symm_archimedean_component M.n (E zc) (plQ τ)).symm.trans
        (congrArg (fun y : AutomorphicRepresentationsGL.GA D.K (Fin (M.n + 1)) => y.1.2 (plQ τ)) (E.symm_apply_apply zc)))
    ext a b
    have hr : ((cK D j (Real.log 2) τ).val) = Matrix.diagonal (fun _ => Complex.exp (Real.log 2 : ℂ)) := by
      rw [cK_val_eq_exp, zV, if_pos hP, ← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
      congr 1; funext a; simp [Complex.exp_eq_exp_ℂ]
    show _ = (cK D j (Real.log 2) τ).val _ _
    rw [hr, Matrix.diagonal_apply]
    have h2' : Complex.exp (Real.log 2 : ℂ) = ((2 : ℝ) : ℂ) := by rw [← Complex.ofReal_exp, Real.exp_log two_pos]
    have hv : ((E zc).1 (plQ τ)).val a b = if a = b then ((2 : ℝ) : ℂ) else 0 := by
      rw [hg]
      show (Matrix.scalar (Fin (M.n + 1)) (Complex.exp (Real.log 2 : ℂ))) a b = _
      rw [h2', Matrix.scalar_apply, Matrix.diagonal_apply]
    simp only [(finCongr M.hN).symm.injective.eq_iff, h2']
    by_cases h1 : AutomorphicRepresentationsGL.coE (plQ τ) = τ
    · rw [if_pos (decide_eq_true h1)]; exact hv
    · rw [if_neg (by simpa using h1)]
      show (starRingEnd ℂ) (((E zc).1 (plQ τ)).val a b) = _
      rw [hv]
      split_ifs <;> simp [map_ofNat]
  let cH : Multiplicative ℝ →* RamanujanSelberg.G D.K D.N := MonoidHom.mk' (fun t => cA D j t.toAdd) fun s t => (auxiliaryMap_add D j _ _).symm
  refine ⟨γ0, m * Real.log 2, ?_⟩
  show iota M (E (AutomorphicRepresentationsGL.rationalToAdelicGL₄ D.K (Fin (M.n + 1)) (ArtinGalois.HarmonicCochainModel.cG M.hN D.K γ0) * zc ^ m)) = _
  rw [map_mul, map_mul, map_zpow, map_zpow, hz, ← ArtinGaloisProofs.StandardAdelicIdentification.symm_rat, MulEquiv.apply_symm_apply,
    show cA D j (Real.log 2) ^ m = cH (Multiplicative.ofAdd (Real.log 2) ^ m) from (map_zpow cH _ m).symm]
  congr 1
  show cA D j ((Multiplicative.ofAdd (Real.log 2) ^ m).toAdd) = _
  rw [toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul]

end ArtinGaloisProofs.CentralOneFormRepresentative
