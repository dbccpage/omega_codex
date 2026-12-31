import Gln.ArtinConjecture.GaloisFields.Statements.HarmonicForms.Transport
import Gln.Functoriality.SmallRank.Assembly.CuspForms.FunctionsAndRepresentations
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGaloisProofs.StandardAdelicIdentification
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI

def cE {N n : ℕ} (h : N = n + 1) (R : Type) [CommRing R] : GL (Fin N) R ≃* GL (Fin (n + 1)) R :=
  Units.mapEquiv (Matrix.reindexAlgEquiv R R (finCongr h)).toMulEquiv

theorem generalLinearMap_apply {N n : ℕ} (h : N = n + 1) (R : Type) [CommRing R] (g : GL (Fin N) R) :
    cE h R g = ArtinGalois.HarmonicCochainModel.cG h R g := rfl

theorem cG_map {N n : ℕ} (h : N = n + 1) {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (g : GL (Fin N) R) :
    ArtinGalois.HarmonicCochainModel.cG h R' (Matrix.GeneralLinearGroup.map f g) = Matrix.GeneralLinearGroup.map f (ArtinGalois.HarmonicCochainModel.cG h R g) :=
  Units.ext (Matrix.ext fun _ _ => rfl)

theorem continuous_cE_and_symm {N n : ℕ} (h : N = n + 1) (R : Type) [CommRing R] [TopologicalSpace R] :
    Continuous (cE h R) ∧ Continuous (cE h R).symm := by
  refine ⟨Continuous.units_map (Matrix.reindexAlgEquiv R R (finCongr h)).toMulEquiv.toMonoidHom ?_,
    Continuous.units_map (Matrix.reindexAlgEquiv R R (finCongr h)).symm.toMulEquiv.toMonoidHom ?_⟩ <;>
    exact continuous_pi fun a => continuous_pi fun b => Continuous.matrix_elem continuous_id _ _

theorem scalar_comm {m : ℕ} {R : Type} [CommRing R] (r : Rˣ) (g : GL (Fin m) R) :
    Matrix.GeneralLinearGroup.scalar (Fin m) r * g = g * Matrix.GeneralLinearGroup.scalar (Fin m) r :=
  Units.ext (Matrix.scalar_commute (r : R) (fun r' => Commute.all _ r') g.val).eq

theorem scA_mul_comm {K : Type} [Field K] [NumberField K] {m : ℕ} (z : AutomorphicRepresentationsGL.IdeleGroup₃ K) (g : AutomorphicRepresentationsGL.GA K (Fin m)) :
    AutomorphicRepresentationsGL.scA z * g = g * AutomorphicRepresentationsGL.scA z :=
  Prod.ext (Prod.ext (funext fun _ => scalar_comm _ _) (funext fun _ => scalar_comm _ _)) (scalar_comm _ _)

theorem archimedeanEquiv_gen {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] {N : ℕ}
    (A : ArtinGalois.ArchimedeanStandardDatum.Arc (E := E) 𝔅 N) (x : SimpleTraceFormula.ArchimedeanGL₄ E N) (i : A.I) (hi : A.φ i = AutomorphicRepresentationsGL.coE (ArtinGalois.ArchimedeanStandardDatum.wI A i)) :
    ArtinGalois.ArchimedeanStandardDatum.eI A 1 x i = x.2 (ArtinGalois.ArchimedeanStandardDatum.wI A i) := by
  rw [ArtinGalois.ArchimedeanStandardDatum.archimedeanConjugation_apply, Pi.one_apply, one_mul, inv_one, mul_one, ArtinGalois.ArchimedeanStandardDatum.conjAtIndex, if_pos hi]
  rfl

theorem eI_A0_one_apply {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] (n : ℕ) (x : SimpleTraceFormula.ArchimedeanGL₄ E (n + 1))
    (w : AutomorphicRepresentationsGL.CP E) : ArtinGalois.ArchimedeanStandardDatum.eI (ArtinGalois.ArchimedeanStandardDatum.A0 E n) 1 x w = x.2 w := by
  have hw : ArtinGalois.ArchimedeanStandardDatum.wI (ArtinGalois.ArchimedeanStandardDatum.A0 E n) w = w := Subtype.ext (InfinitePlace.mk_embedding w.1)
  exact (archimedeanEquiv_gen (ArtinGalois.ArchimedeanStandardDatum.A0 E n) x w (congrArg AutomorphicRepresentationsGL.coE hw.symm)).trans (congrArg x.2 hw)

theorem eH_symm_archimedean_component {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] (n : ℕ)
    (x : (ArtinGalois.ArchimedeanStandardDatum.A0 E n).ArchGeneralLinear × UnitaryBaseChange.FiniteAdelicUnits₃ E (UnitaryTraceFormula.StandardMatrixAlgebra E (n + 1))) (w : AutomorphicRepresentationsGL.CP E) :
    ((ArtinGalois.ArchimedeanStandardDatum.eH E n).symm x).1.2 w = x.1 w :=
  (eI_A0_one_apply n _ w).symm.trans (congrFun ((ArtinGalois.ArchimedeanStandardDatum.eI (ArtinGalois.ArchimedeanStandardDatum.A0 E n) 1).apply_symm_apply x.1) w)

section main
variable {B : Base} {D : Datum B} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
  {S : Set (RamanujanSelberg.Pl D.K)} {A : RamanujanSelberg.Pl D.K → Multiset ℂ}

def toAdelicGroup {n : ℕ} (h : D.N = n + 1) : RamanujanSelberg.G D.K D.N ≃* AutomorphicRepresentationsGL.GA D.K (Fin (n + 1)) :=
  (cE h _).trans (RamanujanSelberg.AdelicModelIsomorphism.e (K := D.K) (n := n + 1)).toMulEquiv

def iota (M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A) : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n ≃* RamanujanSelberg.G D.K D.N :=
  (ArtinGalois.ArchimedeanStandardDatum.eH D.K M.n).symm.toMulEquiv.trans (toAdelicGroup M.hN).symm

variable (M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A)

theorem toGA_iota_eq_eH_symm (x : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n) :
    toAdelicGroup M.hN (iota M x) = (ArtinGalois.ArchimedeanStandardDatum.eH D.K M.n).symm x := (toAdelicGroup M.hN).apply_symm_apply _

theorem key_fin (x : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n) :
    ArtinGalois.HarmonicCochainModel.cG M.hN _ (adelicFinitePart D (iota M x)) = UnitaryTraceFormula.e0 D.K (M.n + 1) x.2 :=
  (cG_map M.hN _ _).trans (congrArg Prod.snd (toGA_iota_eq_eH_symm M x))

theorem key_inf (x : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n) (w : AutomorphicRepresentationsGL.CP D.K) :
    ArtinGalois.HarmonicCochainModel.cG M.hN ℂ (Matrix.GeneralLinearGroup.map (RamanujanSelberg.AdelicModelIsomorphism.co w) (iota M x)) = x.1 w :=
  (cG_map M.hN _ _).trans ((congrArg (fun y => y.1.2 w) (toGA_iota_eq_eH_symm M x)).trans (eH_symm_archimedean_component M.n x w))

theorem twc_eq_ite_map_co (ι' : D.K →+* ℂ) (y : RamanujanSelberg.G D.K D.N) :
    Matrix.GeneralLinearGroup.map
        ((ext D ι').comp ((Pi.evalRingHom _ (InfinitePlace.mk ι')).comp (RingHom.fst _ _))) y =
      if AutomorphicRepresentationsGL.coE (plQ ι') = ι' then Matrix.GeneralLinearGroup.map (RamanujanSelberg.AdelicModelIsomorphism.co (plQ ι')) y
      else Matrix.GeneralLinearGroup.map (starRingEnd ℂ) (Matrix.GeneralLinearGroup.map (RamanujanSelberg.AdelicModelIsomorphism.co (plQ ι')) y) := by
  by_cases h : (InfinitePlace.mk ι').embedding = ι'
  · rw [if_pos (show AutomorphicRepresentationsGL.coE (plQ ι') = ι' from h), ArtinGalois.HarmonicFormComparison.ext, if_pos h]
    rfl
  · rw [if_neg (show ¬ AutomorphicRepresentationsGL.coE (plQ ι') = ι' from h), ArtinGalois.HarmonicFormComparison.ext, if_neg h]
    rfl

theorem twc_iota_one_eq_one (j : DworkFamily.St.Qb →+* ℂ) (gf : AutomorphicCohomology.GfN D.K M.n) (ι' : D.K →+* ℂ) : twistedInfiniteCoordinate D j ι' (iota M (1, gf)) = 1 := by
  have h : Matrix.GeneralLinearGroup.map (RamanujanSelberg.AdelicModelIsomorphism.co (plQ ι')) (iota M (1, gf)) = 1 :=
    (cE M.hN ℂ).injective ((key_inf M (1, gf) (plQ ι')).trans (map_one (cE M.hN ℂ)).symm)
  unfold twistedInfiniteCoordinate
  split_ifs <;> rw [twc_eq_ite_map_co] <;> split_ifs <;> simp only [h, map_one]

theorem infinite_component_eq (j : DworkFamily.St.Qb →+* ℂ) (g : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n) (ι' : D.K →+* ℂ) (hP : Phi D j ι') :
    ArtinGalois.HarmonicCochainModel.cG M.hN ℂ (twistedInfiniteCoordinate D j ι' (iota M (g, 1))) =
      if decide (AutomorphicRepresentationsGL.coE (plQ ι') = ι') then g (plQ ι')
      else Matrix.GeneralLinearGroup.map (starRingEnd ℂ) (g (plQ ι')) := by
  rw [twistedInfiniteCoordinate, if_pos hP, twc_eq_ite_map_co]
  by_cases h : AutomorphicRepresentationsGL.coE (plQ ι') = ι'
  · rw [if_pos h, if_pos (decide_eq_true h), key_inf]
  · rw [if_neg h, if_neg (by simpa using h), cG_map, key_inf]

theorem fin1 (g : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n) : adelicFinitePart D (iota M (g, 1)) = 1 :=
  (cE M.hN _).injective ((key_fin M (g, 1)).trans ((map_one (UnitaryTraceFormula.e0 D.K (M.n + 1))).trans (map_one (cE M.hN _)).symm))

theorem loc (w : RamanujanSelberg.Pl D.K) (t : GL (Fin D.N) (w.adicCompletion D.K)) :
    (∀ w', w' ≠ w → comp D (adelicFinitePart D (iota M (1, hwQ M w t))) w' = 1) ∧
      comp D (adelicFinitePart D (iota M (1, hwQ M w t))) w = t.val := by
  have h : ArtinGalois.HarmonicCochainModel.cG M.hN _ (adelicFinitePart D (iota M (1, hwQ M w t))) = ArithmeticGroupCohomology.localToAdelicGL w (ArtinGalois.HarmonicCochainModel.cG M.hN _ t) :=
    (key_fin M _).trans ((UnitaryTraceFormula.e0 D.K (M.n + 1)).toMulEquiv.apply_symm_apply _)
  have hv : ∀ a b, (adelicFinitePart D (iota M (1, hwQ M w t))).val a b =
      AutomorphicRepresentationsGL.upd w ((1 : Matrix (Fin (M.n + 1)) (Fin (M.n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ D.K)) (finCongr M.hN a) (finCongr M.hN b))
        (t.val a b) := by
    intro a b
    exact congrFun (congrFun (congrArg (fun u => u.val) h) (finCongr M.hN a)) (finCongr M.hN b)
  refine ⟨fun w' hw => Matrix.ext fun a b => ?_, Matrix.ext fun a b => ?_⟩
  · show AutomorphicRepresentationsGL.ev w' ((adelicFinitePart D (iota M (1, hwQ M w t))).val a b) = _
    rw [hv, AutomorphicRepresentationsGL.ev_update_ne hw]
    rcases eq_or_ne a b with e | e
    · subst e; simp
    · simp [Matrix.one_apply_ne e, Matrix.one_apply_ne ((finCongr M.hN).injective.ne e)]
  · show AutomorphicRepresentationsGL.ev w ((adelicFinitePart D (iota M (1, hwQ M w t))).val a b) = _
    rw [hv, AutomorphicRepresentationsGL.ev_update_self]

theorem symm_rat (γ0 : GL (Fin D.N) D.K) :
    (iota M).symm (rationalPointsToAdelic D γ0) = ArtinGalois.ArchimedeanStandardDatum.eH D.K M.n (AutomorphicRepresentationsGL.rationalToAdelicGL₄ D.K _ (ArtinGalois.HarmonicCochainModel.cG M.hN _ γ0)) := by
  show ArtinGalois.ArchimedeanStandardDatum.eH D.K M.n (RamanujanSelberg.AdelicModelIsomorphism.e (cE M.hN _ (rationalPointsToAdelic D γ0))) = _
  rw [generalLinearMap_apply]
  refine congrArg _ ?_
  rw [← RamanujanSelberg.AdelicModelIsomorphism.e_rat RamanujanSelberg.AdelicModelIsomorphism.isAdelicModelComparison_productModelEquiv]
  exact congrArg _ (cG_map M.hN _ _)

theorem lat : ∃ z : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n, (∀ g, z * g = g * z) ∧
    ∀ x, x ∈ M.u.Γ ↔ ∃ (γ0 : GL (Fin D.N) D.K) (m : ℤ), x = (iota M).symm (rationalPointsToAdelic D γ0) * (z ^ m, 1) := by
  set zc : AutomorphicRepresentationsGL.GA D.K (Fin (M.n + 1)) := AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI (Real.log 2)) with hzc
  set E := ArtinGalois.ArchimedeanStandardDatum.eH D.K M.n with hE
  have h2 : (E zc).2 = 1 := by
    refine (congrArg (UnitaryTraceFormula.e0 D.K (M.n + 1)).symm ?_).trans (map_one (UnitaryTraceFormula.e0 D.K (M.n + 1)).symm)
    exact map_one (Matrix.GeneralLinearGroup.scalar (Fin (M.n + 1)))
  have hz : ∀ m : ℤ, E (zc ^ m) = ((E zc).1 ^ m, 1) := fun m => by
    rw [map_zpow]
    refine Prod.ext rfl ?_
    show (E zc).2 ^ m = 1
    rw [h2, one_zpow]
  refine ⟨(E zc).1, fun g => ?_, fun x => ?_⟩
  · have := congrArg E (scA_mul_comm (AutomorphicRepresentationsGL.aI (Real.log 2)) (E.symm (g, 1)))
    rw [map_mul, map_mul, E.apply_symm_apply] at this
    exact congrArg Prod.fst this
  have hn : (Subgroup.zpowers zc).Normal := ⟨fun a ha g => by
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 ha
    have hc : Commute zc g := scA_mul_comm _ g
    have : g * zc ^ m * g⁻¹ = zc ^ m := by rw [(hc.zpow_left m).symm.eq, mul_inv_cancel_right]
    rw [this]
    exact ha⟩
  constructor
  · rintro ⟨h, hh, rfl⟩
    obtain ⟨a, ⟨γ, rfl⟩, b, hb, rfl⟩ := Subgroup.mem_sup_of_normal_right.1
      (show h ∈ (AutomorphicRepresentationsGL.rationalToAdelicGL₄ D.K (Fin (M.n + 1))).range ⊔ Subgroup.zpowers zc from hh)
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 hb
    obtain ⟨γ0, rfl⟩ := (cE M.hN D.K).surjective γ
    refine ⟨γ0, m, ?_⟩
    rw [symm_rat, ← hz, ← map_mul]
    rfl
  · rintro ⟨γ0, m, rfl⟩
    refine ⟨AutomorphicRepresentationsGL.rationalToAdelicGL₄ D.K _ (ArtinGalois.HarmonicCochainModel.cG M.hN _ γ0) * zc ^ m, ?_, ?_⟩
    · exact Subgroup.mul_mem_sup ⟨_, rfl⟩ (Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) m)
    · rw [symm_rat, ← hz, ← map_mul]
      rfl

theorem cont : Continuous (iota M) ∧ Continuous (iota M).symm :=
  ⟨(continuous_cE_and_symm M.hN _).2.comp ((RamanujanSelberg.AdelicModelIsomorphism.e (K := D.K) (n := M.n + 1)).symm.continuous.comp
      (ArtinGalois.ArchimedeanStandardDatum.eH D.K M.n).symm.continuous),
    (ArtinGalois.ArchimedeanStandardDatum.eH D.K M.n).continuous.comp ((RamanujanSelberg.AdelicModelIsomorphism.e (K := D.K) (n := M.n + 1)).continuous.comp
      (continuous_cE_and_symm M.hN _).1)⟩

end main
end ArtinGaloisProofs.StandardAdelicIdentification

theorem ArtinGalois.HarmonicFormComparison.standardIdentificationExists_holds : ArtinGalois.HarmonicFormComparison.StandardIdentificationExists := by
  unfold ArtinGalois.HarmonicFormComparison.StandardIdentificationExists
  intro B D j Uw S A M
  exact ⟨ArtinGaloisProofs.StandardAdelicIdentification.iota M, ArtinGaloisProofs.StandardAdelicIdentification.cont M, ArtinGaloisProofs.StandardAdelicIdentification.fin1 M, ArtinGaloisProofs.StandardAdelicIdentification.twc_iota_one_eq_one M j,
    ⟨fun ι' => decide (AutomorphicRepresentationsGL.coE (ArtinGalois.HarmonicFormComparison.plQ ι') = ι'), fun g ι' hP => ArtinGaloisProofs.StandardAdelicIdentification.infinite_component_eq M j g ι' hP⟩,
    ArtinGaloisProofs.StandardAdelicIdentification.lat M, ArtinGaloisProofs.StandardAdelicIdentification.loc M⟩
