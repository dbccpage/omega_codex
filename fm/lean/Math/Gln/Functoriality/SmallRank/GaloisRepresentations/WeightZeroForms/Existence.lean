import Gln.Functoriality.SmallRank.GaloisRepresentations.WeightZeroForms.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingOverCMFields.SphericalHeckePolynomial
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingOverCMFields.BaseLevel
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingOverCMFields.TameEquations
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingOverCMFields.LiftingTheorem
import Gln.Functoriality.SmallRank.NumberFields.Towers.QuadraticSteps
import Gln.Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.KhareWintenberger
import Gln.Functoriality.SmallRank.HomologicalAlgebra.DerivedPatching.InjectiveModulesPID
import Gln.Functoriality.SmallRank.GaloisRepresentations.TaylorWilesCM.TraceOneIdempotents
import Gln.Functoriality.SmallRank.GaloisRepresentations.TaylorWilesCM.FrobeniusDensityDiscreteLogarithms
import Gln.Functoriality.SmallRank.AutomorphicForms.PGL2Cohomology.SystemExistence
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalCM.PowerSeriesFramings
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing NumberField MvPolynomial PolarisedDeformation PolarisedDeformation.th1

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace DerivedPatching.GaloisRepresentationBaseField
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F : Fld} [NumberField F]

section occ
variable {D : Finset (TameTaylorWilesSystems.Pl F)} {I : Set (TameTaylorWilesSystems.Pl F)} {ϖ : ∀ w : TameTaylorWilesSystems.Pl F, (TameTaylorWilesSystems.Fv w)ˣ}
  {Y : PGL2IwahoriSystem (OE E) D 1 I ϖ} {m : Ideal (MvPolynomial I (OE E))} {u : I → Ql l} {j : ℕ}

theorem exists_norm_aeval_le_pow_of_occurs (h : EigensystemOccursBounded (fun j r => Y.PrimaryCohomologyAnnihilator₂ m (OE E ⧸ maximalIdealExtension₂ E (OE E) ^ r) j) u j) :
    ∃ b < (1 : ℝ), 0 ≤ b ∧ ∀ r, ∀ f ∈ Y.PrimaryCohomologyAnnihilator₂ m (OE E ⧸ maximalIdealExtension₂ E (OE E) ^ r) j, ‖aeval u f‖ ≤ b ^ r := by
  obtain ⟨b, b1, hb⟩ := h
  refine ⟨b, b1, ?_, hb⟩
  have := hb 1 0 fun x _ => zero_smul _ x
  simpa using this

theorem primaryPart_ne_bot_of_occurs (h : EigensystemOccursBounded (fun j r => Y.PrimaryCohomologyAnnihilator₂ m (OE E ⧸ maximalIdealExtension₂ E (OE E) ^ r) j) u j) (r : ℕ) :
    PrimaryPart m (Y.H (OE E ⧸ maximalIdealExtension₂ E (OE E) ^ (r + 1)) j) ≠ ⊥ := fun hb => by
  obtain ⟨b, b1, b0, hb'⟩ := exists_norm_aeval_le_pow_of_occurs h
  have := hb' (r + 1) 1 fun x hx => by
    rw [hb] at hx
    rw [(Submodule.mem_bot _).1 hx, smul_zero]
  have h2 := pow_lt_one₀ b0 b1 (Nat.succ_ne_zero r)
  simp at this
  exact absurd this (not_le.2 h2)

theorem eigensystemOccursBounded_succ (h : EigensystemOccursBounded (fun j r => Y.PrimaryCohomologyAnnihilator₂ m (OE E ⧸ maximalIdealExtension₂ E (OE E) ^ r) j) u j) :
    EigensystemOccursBounded (fun j r => Y.PrimaryCohomologyAnnihilator₂ m (OE E ⧸ maximalIdealExtension₂ E (OE E) ^ (r + 1)) j) u j := by
  obtain ⟨b, b1, b0, hb⟩ := exists_norm_aeval_le_pow_of_occurs h
  exact ⟨b, b1, fun r f hf => (hb (r + 1) f hf).trans (pow_le_pow_of_le_one b0 b1.le (Nat.le_succ r))⟩
end occ

theorem unr_red {H : Subgroup G} {ρb : Rep 2 (kl l)} {A : CompleteNoetherianLocalAlgebra E} {ρ : Rep 2 A.R}
    (L : IsLift E H ρb (maximalIdeal A.R) ρ) {g : G} (hg : g ∈ H) (e : ρ g = 1) : ρb g = 1 := by
  refine Units.ext (Matrix.ext fun i k => ?_)
  obtain ⟨o, ho, eo⟩ := L.red g hg i k
  rw [← eo, ← (residueMap_eq_iff_sub_mem_maximalIdeal A).2 ho, e]
  simp [Matrix.one_apply, apply_ite (rr A)]

theorem pt_val {R₀ : CompleteNoetherianLocalAlgebra E} {z : Pt R₀} {r₀ : Rep 2 R₀.R} {R : Rep 2 (Ol l)} {H : Subgroup G}
    (ip : IsPt H r₀ (z : R₀.R →+* Ql l) R) {g : G} (hg : g ∈ H) : (gen R g).val = (r₀ g).val.map z := by
  rw [← ip g hg]; rfl

theorem pt_tr {R₀ : CompleteNoetherianLocalAlgebra E} {z : Pt R₀} {r₀ : Rep 2 R₀.R} {R : Rep 2 (Ol l)} {H : Subgroup G}
    (ip : IsPt H r₀ (z : R₀.R →+* Ql l) R) {g : G} (hg : g ∈ H) : (gen R g).val.trace = z (r₀ g).val.trace := by
  rw [pt_val ip hg]
  simp [Matrix.trace_fin_two]

theorem pt_det {R₀ : CompleteNoetherianLocalAlgebra E} {z : Pt R₀} {r₀ : Rep 2 R₀.R} {R : Rep 2 (Ol l)} {H : Subgroup G}
    (ip : IsPt H r₀ (z : R₀.R →+* Ql l) R) {g : G} (hg : g ∈ H)
    (h : algebraMap _ R₀.R (integralCyclotomicChar E g) * (r₀ g).val.det = 1) : eps l g * (gen R g).val.det = 1 := by
  have e := congrArg z h
  rw [map_mul, map_one, AlgHom.commutes, show algebraMap (OE E) (Ql l) (integralCyclotomicChar E g) = eps l g from rfl] at e
  rw [pt_val ip hg]
  simp only [Matrix.det_fin_two, Matrix.map_apply] at e ⊢
  simpa using e

theorem pt_unr {R₀ : CompleteNoetherianLocalAlgebra E} {z : Pt R₀} {r₀ : Rep 2 R₀.R} {R : Rep 2 (Ol l)} {H : Subgroup G}
    (ip : IsPt H r₀ (z : R₀.R →+* Ql l) R) {g : G} (hg : g ∈ H) (e : r₀ g = 1) : R g = 1 :=
  hu.gen_eq_one (by rw [← ip g hg]; simp [push, e])

variable {B : Finset ℕ} {U : Set (Ideal Zb)} {T : Finset (Ideal Zb)} {ρb : Rep 2 (kl l)}

theorem dn_t (hU : G.Univ) (hD : G.Dens) (bs : ModularityOverCMFields.IsAdmissibleCMField F) (lv : ModularityOverCMFields.IsAuxiliaryLevelPlaceSet l F U) (residualCondition : Rsi F T E ρb)
    (cov : ∀ P : Ideal Zb, P.IsMaximal → (GreenbergWilesCohomology.Out F T P ↔ P ∉ U ∧ (l : Zb) ∉ P)) {R₀ : CompleteNoetherianLocalAlgebra E} {r₀ : Rep 2 R₀.R}
    (hn : UnG F T ρb emptyPrimeFamily 0 R₀ r₀) {t : HeckePolynomialComparisonPlaces l F B U → R₀.R}
    (ht : ∀ w, ∃ P φ, TameTaylorWilesSystems.Ov w.1 P ∧ IsFrob F P φ ∧ t w = (r₀ φ⁻¹).val.trace) : IsTopologicallyGeneratedBy R₀ (Set.range t) := by
  obtain ⟨B₁, hB₁⟩ := lv.fin
  have h1 := (hU l E F T ρb 0 0 emptyPrimeFamily residualCondition (fun i => i.elim0) (fun i => i.elim0)).2 R₀ r₀ hn
  have h2 := hD l E F (insert l (B ∪ B₁)) ρb R₀ r₀ residualCondition.cm hn.1.lift h1
  refine PowerSeriesFramings.dn_mono h2 ?_
  rintro _ ⟨P, φ, hP, hO, hs, hφ, rfl⟩
  have hl : (l : Zb) ∉ P := hO l (by simp) Fact.out
  have hc : ModularityOverCMFields.Cmp l F B U P := ⟨fun p hp => hO p (by simp [hp]), fun hu => hB₁ P hu fun p hp => hO p (by simp [hp]),
    hl, hs⟩
  obtain ⟨w, o⟩ : ∃ w : TameTaylorWilesSystems.Pl F, TameTaylorWilesSystems.Ov w P := ⟨_, TameTaylorWilesSystems.UnitaryFormTowers.liesOver_place₂ hP⟩
  obtain ⟨P', φ', o', hφ', e⟩ := ht ⟨w, PowerSeriesFramings.mem_heckePolynomialComparisonPlaces bs.1 lv o hc⟩
  exact ⟨_, e.trans (PowerSeriesFramings.tr_ind hn.1 o' o hφ' hφ ((cov P hP).2 ⟨hc.2.1, hl⟩))⟩

theorem step {D : Finset (TameTaylorWilesSystems.Pl F)} {ϖ : ∀ w : TameTaylorWilesSystems.Pl F, (TameTaylorWilesSystems.Fv w)ˣ} {Y : PGL2IwahoriSystem (OE E) D 1 (HeckePolynomialComparisonPlaces l F B U) ϖ}
    {𝔪 : Ideal (MvPolynomial (HeckePolynomialComparisonPlaces l F B U) (OE E))} {N : Type} [AddCommGroup N] [Module (OE E) N] {δ : ℕ}
    (cov : ∀ P : Ideal Zb, P.IsMaximal → (GreenbergWilesCohomology.Out F T P ↔ P ∉ U ∧ (l : Zb) ∉ P)) {R₀ : CompleteNoetherianLocalAlgebra E} {r₀ : Rep 2 R₀.R}
    (hn : UnG F T ρb emptyPrimeFamily 0 R₀ r₀) {t : HeckePolynomialComparisonPlaces l F B U → R₀.R}
    (ht : ∀ w, ∃ P φ, TameTaylorWilesSystems.Ov w.1 P ∧ IsFrob F P φ ∧ t w = (r₀ φ⁻¹).val.trace)
    (h : ∃ (A : CompleteNoetherianLocalAlgebra E) (ev : MvPolynomial (HeckePolynomialComparisonPlaces l F B U) (OE E) →ₐ[OE E] A.R) (ρ : Rep 2 A.R), Finite A.R ∧
      IsLift E (Gal F) ρb (maximalIdeal A.R) ρ ∧ (∀ g ∈ Gal F, algebraMap _ A.R (integralCyclotomicChar E g) * (ρ g).val.det = 1) ∧
      (∀ P : Ideal Zb, P.IsMaximal → P ∉ U → (l : Zb) ∉ P → Unram F P ρ) ∧
      (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → LocalGlobalTorsion.Cov (loc F P) ρb (TameTaylorWilesSystems.Box 2 1 F P) A ρ) ∧
      (∀ w P φ, TameTaylorWilesSystems.Ov w.1 P → IsFrob F P φ → ev (X w) = (ρ φ⁻¹).val.trace) ∧
      ∀ j, ∀ f ∈ RingHom.ker ev ^ δ, f ∈ Y.PrimaryCohomologyAnnihilator₂ 𝔪 N j) :
    ∃ (A : CompleteNoetherianLocalAlgebra E) (b : R₀.R →ₐ[OE E] A.R) (ρ : Rep 2 A.R) (β : GL (Fin 2) A.R), Finite A.R ∧ One A β ∧
      (∀ g ∈ Gal F, push (b : R₀.R →+* A.R) r₀ g = cj β ρ g) ∧
      (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → LocalGlobalTorsion.Cov (loc F P) ρb (TameTaylorWilesSystems.Box 2 1 F P) A ρ) ∧
      ∀ j f, aeval t f ∈ RingHom.ker (b : R₀.R →+* A.R) → f ^ δ ∈ Y.PrimaryCohomologyAnnihilator₂ 𝔪 N j := by
  obtain ⟨A, ev, ρ, hf, L, det, unr, cv, hX, hK⟩ := h
  have g : IsTaylorWilesLift F T ρb emptyPrimeFamily 0 A ρ := ⟨L, det, fun P hP hO _ =>
    unr P hP ((cov P hP).1 hO).1 ((cov P hP).1 hO).2, fun i => i.elim0, fun i => i.elim0⟩
  obtain ⟨b, ⟨β, hβ, hb⟩, -⟩ := hn.2 A ρ g
  have e0 : ev = b.comp (aeval t) := MvPolynomial.algHom_ext fun w => by
    obtain ⟨P, φ, o, hφ, e⟩ := ht w
    rw [AlgHom.comp_apply, aeval_X, e, hX w P φ o hφ, PowerSeriesFramings.b_tr (hb _ (inv_mem hφ.1))]
  refine ⟨A, b, ρ, β, hf, hβ, hb, cv, fun j f hk => hK j _ (Ideal.pow_mem_pow ?_ δ)⟩
  rw [RingHom.mem_ker, e0]
  exact hk

theorem box_of (hF : G.FrmEx) {R₀ : CompleteNoetherianLocalAlgebra E} {r₀ : Rep 2 R₀.R} (fF : FiniteDimensional ℚ F)
    (fE : FiniteDimensional ℚ_[l] E) (ovr : Over E (Gal F) ρb) (L₀ : IsLift E (Gal F) ρb (maximalIdeal R₀.R) r₀)
    {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) (lar : Large E F P) (hle : loc F P ≤ Gal F)
    {z : Pt R₀} {𝔧 : ℕ → Ideal R₀.R} (hz : ∀ x, (∀ r, x ∈ 𝔧 r) → z x = 0)
    (hc : ∀ r, ∃ (A : CompleteNoetherianLocalAlgebra E) (b : R₀.R →ₐ[OE E] A.R) (ρ : Rep 2 A.R) (β : GL (Fin 2) A.R),
      𝔧 r = RingHom.ker (b : R₀.R →+* A.R) ∧ One A β ∧ (∀ g ∈ Gal F, push (b : R₀.R →+* A.R) r₀ g = cj β ρ g) ∧
      LocalGlobalTorsion.Cov (loc F P) ρb (TameTaylorWilesSystems.Box 2 1 F P) A ρ) {R : Rep 2 (Ol l)}
    (ip : IsPt (Gal F) r₀ (z : R₀.R →+* Ql l) R) : TameTaylorWilesSystems.Box 2 1 F P R := by
  obtain ⟨Rv, ρv, u⟩ := LocalLiftingRing.univ_exists l 2 E F P ρb fE fF hP (LiftingTheoremHelpers.over_mono hle ovr)
  have t : At l F P := ⟨fF, hP, hl⟩
  have sit : PerfectRingCohomology.UniversalLiftingRingData F P E ρb Rv ρv := ⟨t, fE, lar, u⟩
  obtain ⟨J, qJ, -⟩ := PerfectRingCohomology.boxCrystallineQuotientExists_holds 2 l F P E ρb Rv ρv 1 sit
  have hpt : ∀ (x : Pt Rv) σ, IsPt (loc F P) ρv (x : Rv.R →+* Ql l) σ →
      (x ∈ V Rv J ↔ TameTaylorWilesSystems.Box 2 1 F P σ) := fun x σ hx => qJ.pts x σ hx
  obtain ⟨gm, hg, -⟩ := u.2 R₀ r₀ (df4.lift_mono L₀ hle)
  have hJ : J ≤ RingHom.ker (z.comp gm) := fun c hc' => hz _ fun r => by
    obtain ⟨A, b, ρ, β, e, hβ, hb, cv⟩ := hc r
    rw [e]
    have h1 := TameEquationsCharpoly.cov_le hF fF fE t u hpt (j := AlgHom.id (OE E) A.R) (f := b.comp gm) (t := 1) cv hβ (by simp)
      ⟨fun _ => 1, TameEquationsCharpoly.unr_one fF A, fun g hg' => by
        rw [one_smul, AlgHom.comp_toRingHom, th3.push_comp]
        show Matrix.GeneralLinearGroup.map _ (push (gm : Rv.R →+* R₀.R) ρv g) = _
        rw [hg g hg']
        refine (hb g (hle hg')).trans ?_
        simp [cj, push]⟩
    exact h1 (ca1.mem_van.2 fun y hy => hy hc')
  refine (hpt (z.comp gm) R fun g hg' => ?_).1 hJ
  rw [AlgHom.comp_toRingHom, th3.push_comp, ← ip g (hle hg')]
  show Matrix.GeneralLinearGroup.map _ (push (gm : Rv.R →+* R₀.R) ρv g) = _
  rw [hg g hg']
  rfl

end DerivedPatching.GaloisRepresentationBaseField
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing NumberField MvPolynomial PolarisedDeformation PolarisedDeformation.th1

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace DerivedPatching

theorem Q.galois_representation_base_field_aux (hf : A1f) (hb : A1b) (hi : A2i) (h0 : Q.LiftingTheoremBaseLevel) (hz : Q.PointKillsIntersection) (hr : Q.ResidualSetAndFieldExist) (hres : ModularityOverCMFields.Q.ResidualHypothesesHold) :
    Q.WeightZeroCrystallineGaloisRep := by
  obtain ⟨C₀, h0⟩ := h0
  obtain ⟨C₃, hres⟩ := hres
  refine ⟨C₀ + C₃ + 11, ?_⟩
  intro l _ F _ ι B U π ρb bs lrg lv rb gn lev cg
  obtain ⟨_, -⟩ := PolarisedDeformation.fd_cm F bs.1
  obtain ⟨δ, h0⟩ := h0 F
  have l0 := RankTwoModularityLifting.UnitaryGaloisTrace.large_mono₂ (by omega : C₀ ≤ _) lrg
  have l3 := RankTwoModularityLifting.UnitaryGaloisTrace.large_mono₂ (by omega : C₃ ≤ _) lrg
  have l11 := RankTwoModularityLifting.UnitaryGaloisTrace.large_mono₂ (by omega : 11 ≤ _) lrg
  have l5 := RankTwoModularityLifting.UnitaryGaloisTrace.large_mono₂ (by omega : 5 ≤ _) lrg
  have fF : FiniteDimensional ℚ F := inferInstance
  obtain ⟨D, und⟩ := PrimesOverSamePlace.ex_D lv
  obtain ⟨ϖ, hϖ⟩ := PrimesOverSamePlace.ex_unif (F := F)
  obtain ⟨u₀, hu₀, hr₀⟩ := PrimesOverSamePlace.ex_u cg
  have hnD : ∀ w : HeckePolynomialComparisonPlaces l F B U, w.1 ∉ D := fun w => PrimesOverSamePlace.not_D und w.2
  have hke : Hke D π fun w => ι (u₀ w : Ql l) := fun w P h => by
    rw [if_neg (hnD w)]; show _ = -ι (u₀ w : Ql l); rw [hu₀ w P h, neg_neg]
  obtain ⟨Y'⟩ := pglTwo_system_exists F ℂ D 1 (HeckePolynomialComparisonPlaces l F B U) ϖ (PrimesOverSamePlace.tame_characters_one_of_uniformizer D hϖ)
  obtain ⟨j₀, e₀⟩ := hi F U D _ ϖ Y' π _ bs lv.max (fun P h g hg => lv.inv P h g (CharactersWithLocalConditions.Gal_anti inf_le_left hg)) und hϖ lev hke
  obtain ⟨E₂, f₂, i₂⟩ := DerivedPatching.B.eigensystem_integral_of_pgl2System hb pglTwo_system_exists l ι F D _ ϖ Y' _ j₀ bs l5 hϖ e₀
  obtain ⟨E, T, hle, fE, ovr, lar, cov, rsiOf⟩ := hr l F U ρb E₂ bs l11 lv rb gn f₂
  have ma : ∀ w, (u₀ w : Ql l) ∈ OE E := fun w => mem_coefficientRing_iff.2 ⟨hle (by
    have h := (mem_coefficientRing_iff.1 (i₂ w)).1
    simpa only [RingEquiv.symm_apply_apply] using h), (u₀ w).2⟩
  let a : HeckePolynomialComparisonPlaces l F B U → OE E := fun w => ⟨u₀ w, ma w⟩
  have trc : ∀ w, Trc ρb w.1 (a w) := fun w P φ o f => hr₀ w P φ o f
  obtain ⟨Y⟩ := pglTwo_system_exists F (OE E) D 1 (HeckePolynomialComparisonPlaces l F B U) ϖ (PrimesOverSamePlace.tame_characters_one_of_uniformizer D hϖ)
  have occ := (DerivedPatching.B.occurrenceTorsionToComplex_of_proFree hf hb DerivedPatching.B.complexProFree_holds DerivedPatching.B.cohomology_base_change l E ι F D _ ϖ Y Y' a (fun w => (a w : Ql l)) j₀ fE bs l5
    (fun w => by simp)).2 e₀
  have res : LocalGlobalTorsion.Res F E ρb := hres l F E ρb bs l3 rb gn ovr
  have T0 := fun m => h0 l E B U D ρb ϖ a Y m bs l0 lv und fE res hϖ trc
  obtain ⟨A₁, -, ρ₁, -, L₁, -, U₁, -⟩ := T0 1 ⟨j₀, GaloisRepresentationBaseField.primaryPart_ne_bot_of_occurs occ 0⟩
  have residualCondition := rsiOf fun P hP h1 h2 g hg => GaloisRepresentationBaseField.unr_red L₁ hg.2 (U₁ P hP h1 h2 g hg)
  obtain ⟨⟨R₀, r₀, un⟩, -⟩ := G.universal_deformation_ring_holds l E F T ρb 0 0 emptyPrimeFamily residualCondition (fun i => i.elim0) (fun i => i.elim0)
  have fr : ∀ w : HeckePolynomialComparisonPlaces l F B U, ∃ P φ, TameTaylorWilesSystems.Ov w.1 P ∧ IsFrob F P φ := fun w => by
    obtain ⟨P, o⟩ := TameTaylorWilesSystems.S1.exists_liesOver₂ w.1
    have := o.1
    obtain ⟨φ, f⟩ := CharactersWithLocalConditions.exists_frob F P
    exact ⟨P, φ, o, f⟩
  choose Pw φw ow fw using fr
  let t : HeckePolynomialComparisonPlaces l F B U → R₀.R := fun w => (r₀ (φw w)⁻¹).val.trace
  have ht : ∀ w, ∃ P φ, TameTaylorWilesSystems.Ov w.1 P ∧ IsFrob F P φ ∧ t w = (r₀ φ⁻¹).val.trace := fun w =>
    ⟨_, _, ow w, fw w, rfl⟩
  have dn := GaloisRepresentationBaseField.dn_t G.universal_deformation_ring_holds G.densM bs lv residualCondition cov un ht
  choose A b ρ β fA hβ hbr cv hK using fun r => GaloisRepresentationBaseField.step cov un ht (T0 (r + 1) ⟨j₀, GaloisRepresentationBaseField.primaryPart_ne_bot_of_occurs occ r⟩)
  let 𝔧 : ℕ → Ideal R₀.R := fun r => RingHom.ker (b r : R₀.R →+* (A r).R)
  obtain ⟨z, hzt, hz0⟩ := hz l E R₀ (HeckePolynomialComparisonPlaces l F B U) t δ j₀ _ (fun w => (a w : Ql l)) 𝔧 fE dn
    (fun w => (mem_coefficientRing_iff.1 (a w).2).1) (fun r => ⟨by
      have := fA r
      exact Finite.of_injective _ (RingHom.kerLift_injective _), fun f h => hK r j₀ f h⟩) (GaloisRepresentationBaseField.eigensystemOccursBounded_succ occ)
  obtain ⟨⟨R, ip⟩, il⟩ := (LocalLiftingRing.A.alg.ptInt l E R₀ z fE).2.2 2 _ ρb r₀ un.1.lift
  have Rl := il R ip
  have det : ∀ g ∈ Gal F, eps l g * (gen R g).val.det = 1 := fun g hg => GaloisRepresentationBaseField.pt_det ip hg (un.1.det g hg)
  have unr : ∀ P : Ideal Zb, P.IsMaximal → P ∉ U → (l : Zb) ∉ P → Unram F P R := fun P hP h1 h2 g hg =>
    GaloisRepresentationBaseField.pt_unr ip hg.2 (un.1.unr P hP ((cov P hP).2 ⟨h1, h2⟩) (fun i => i.elim0) g hg)
  refine ⟨R, ⟨Rl.1, det, fun g hg => by rw [Rl.2 g hg]⟩, Rl.2, unr, fun P hP hl => ?_, fun P hP c => ⟨unr P hP c.2.1 c.2.2.1, fun φ f => ?_⟩⟩
  · exact GaloisRepresentationBaseField.box_of G.frmExM fF fE ovr un.1.lift hP hl (lar P hP hl) inf_le_right hz0
      (fun r => ⟨A r, b r, ρ r, β r, rfl, hβ r, hbr r, cv r P hP hl⟩) ip
  · have o : TameTaylorWilesSystems.Ov (PolarisedDeformation.pt F P hP).v P := ⟨hP, rfl⟩
    have hw := PrimesOverSamePlace.mem_heckePolynomialComparisonPlaces bs lv o c
    refine PrimesOverSamePlace.frob_poly lev.1.2.2 hP (lev.2.1 P hP c.2.1) c.2.2.1 det f ?_
    have e1 : (gen R φ⁻¹).val.trace = (u₀ ⟨_, hw⟩ : Ql l) := by
      rw [GaloisRepresentationBaseField.pt_tr ip ((Gal F).inv_mem f.1), ← PowerSeriesFramings.tr_ind un.1 (ow ⟨_, hw⟩) o (fw ⟨_, hw⟩) f
        ((cov P hP).2 ⟨c.2.1, c.2.2.1⟩)]
      exact hzt ⟨_, hw⟩
    rw [e1, hu₀ ⟨_, hw⟩ P o]

theorem Q.galois_representation_base_field (h : Q.WeightZeroCrystallineGaloisRep) : ModularityOverCMFields.Q.GaloisRepOverBaseField := by
  obtain ⟨C, h⟩ := h
  refine ⟨C, fun l _ F _ ι B U π ρb bs lrg lv rb gn lev cg => ?_⟩
  obtain ⟨R, h1, -, -, -, h2⟩ := h l F ι B U π ρb bs lrg lv rb gn lev cg
  exact ⟨R, h1, h2⟩

end DerivedPatching
end
end
