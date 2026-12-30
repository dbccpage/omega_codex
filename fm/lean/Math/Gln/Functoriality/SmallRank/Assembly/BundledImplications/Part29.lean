import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part01
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part01
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part13
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part23
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part26
import Gln.Functoriality.SmallRank.Assembly.ClosedImplications.Part27
import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part04
import Gln.Functoriality.SmallRank.Assembly.BundledImplications.Part22
set_option linter.unusedSectionVars false
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)
noncomputable section
namespace DworkFamily.X.T.RegularAlgebraicTwist₂
open DworkFamily.X.T
include hGA1 in
theorem _root_.BundledImplications.L.DworkTwistAndDescent.X.T.RegularAlgebraicTwist₂.regularAlgebraic_twist_finiteOrder₄ {n : ℕ} {F : Type} [Field F] [NumberField F] {π : Cusp F (Fin n)} (h : π.IsRegularAlgebraic) {η : AutomorphicRepresentationsGL.Hecke F}
    {N : ℕ} (hN : 0 < N) (e : ∀ x, η.χ x ^ N = 1) : (π.tw η).IsRegularAlgebraic := by
  have W := AutomorphicRepresentationsGL.GaloisRepresentationBasics.wtOps (TotallyRealFunctoriality.CentralCharacterParameters.bas (BundledImplications.K.LL.LocalLanglandsResults.supercuspidalCorrespondenceExists_of_bundle hGA1))
  rw [(W F n _).2.2.2.1] at h ⊢
  intro τ
  rw [((W F n _).1 τ).1, (W F n π).2.2.2.2 η N hN e, ← ((W F n π).1 _).1]
  exact h _
end DworkFamily.X.T.RegularAlgebraicTwist₂
namespace DworkFamily.X.T
include hGA1 htwistedSpectral in
theorem _root_.BundledImplications.L.DworkTwistAndDescent.X.T.quadDesc (ds : QuadDescent) (sg : QuadSign) : QuadDesc := by
  intro n hn hn2 p _ F F' _ _ _ ι r π' hTR hle hkp hr _ hirr hcsd hra hatt
  have : IsTotallyReal F := hTR.2
  have hn0 : 0 < n := hn.pos
  obtain ⟨π, hu, hπ, hd, hbc⟩ := ds n hn hn2 p F F' ι r π' hTR hle hkp hr hcsd hra hatt
  obtain ⟨r₀, a₀, -⟩ := AutomorphyLifting.X.AttachedRepRestriction.exists_att_semisimple_of_selfDual (BundledImplications.L.BundledGaloisRepImplications.Top.galoisTotallyRealSelfDual_holds₆ hGA1 htwistedSpectral) ι hn0 π hπ hd
  obtain ⟨hbcA, htw, -, -, hiso, -⟩ := (AutomorphyLifting.E.at' p n F ι π (AutomorphyLifting.E.hf n) r₀).2 hn0 hu a₀
  have a₀' : AutomorphyLifting.E.IsAttachedHalfExponent π' ι (AutomorphyLifting.E.hf n) r₀ := (hbcA F' π' hle).1 hbc
  have a' : AutomorphyLifting.E.IsAttachedHalfExponent π' ι (AutomorphyLifting.E.hf n) r :=
    ((AutomorphyLifting.E.at' p n F' ι π' (AutomorphyLifting.E.hf n) r).1 (PolarisedDeformation.hf n) (RegularAlgebraicTwist₂.hf_two (hn.odd_of_ne_two hn2))).2 hatt
  obtain ⟨-, -, -, h5, -⟩ := (AutomorphyLifting.E.at' p n F' ι π' (AutomorphyLifting.E.hf n) r).2 hn0 hcsd.1 a'
  have iso' : Iso (Gal F') (gen r) (gen r₀) := (h5 r₀ a₀').2.1 hirr
  obtain ⟨two, c, hc, hcH⟩ := RegularAlgebraicTwist₂.idx_two hkp
  rcases CliffordIndexTwo.cliff2 (Gal_anti hle) two hn0 hr.1 a₀.1.1 hirr iso' hc hcH (quadSgn p F')
    (fun g hg => if_pos hg) (fun g _ hg => if_neg hg) with h | h
  · exact ⟨π, AutomorphyLifting.E.hf n, hu, hπ, hiso r hr h⟩
  · obtain ⟨η, e', hηu, hη2, hηa⟩ := sg p F F' ι hTR hle hkp
    have a1 := htw η e' _ hηa
    have u1 : (π.tw η).Unitary := hu.tw hηu
    obtain ⟨-, -, -, -, hiso1, -⟩ := (AutomorphyLifting.E.at' p n F ι (π.tw η) _ _).2 hn0 u1 a1
    exact ⟨π.tw η, _, u1, (BundledImplications.L.DworkTwistAndDescent.X.T.RegularAlgebraicTwist₂.regularAlgebraic_twist_finiteOrder₄ hGA1) hπ two_pos hη2, hiso1 r hr h⟩
end DworkFamily.X.T
end
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open NonSolubleDescent AutomorphicTensorProduct
open AutomorphicRepresentationsGL (Cusp)
noncomputable section
namespace DworkFamily.X.QuadraticBaseChangeTrace
variable {l n : ℕ} [Fact l.Prime] {F F' : Fld} [NumberField F] [NumberField F'] {ι : Ql l ≃+* ℂ}
  {r : Rep n (Ol l)} {π' : Cusp F' (Fin n)}
include hGA1 in
theorem _root_.BundledImplications.L.DworkTwistAndDescent.X.QuadraticBaseChangeTrace.st_ae [IsCMField F'] (hn : 0 < n) (od : Odd n) (gal : GalOver F F') (hr : IsRep (Gal F) r)
    (att : PolarisedDeformation.IsAttachedIntegerExponent π' ι (PolarisedDeformation.hf n) r) (conjSelfDual₂ : PolarisedDeformation.IsUnitaryConjSelfDual π') {c : G} (hc : c ∈ Gal F) (hcc : c * c = 1)
    (hca : ∀ a : F', c (a : Qb) = ((IsCMField.complexConj F' a : F') : Qb)) :
    AgreeAtAlmostAllPrimes F (stF (tf F' {cf π' hn})) (tf F' {cf π' hn}) := by
  obtain ⟨σ, hσ, hT⟩ := (fsR F F' F' gal.1 (satI {cf π' hn})).2 c hc (GaloisInvariantCharacters.ck gal hc)
  have ci : c⁻¹ = c := inv_eq_of_mul_eq_one_right hcc
  have eσ : σ = (IsCMField.complexConj F').toRingEquiv := by
    ext a
    rw [hσ a, ci, hca]
    rfl
  obtain ⟨_, _, hcj⟩ := conjSelfDual₂
  have cjd : π'.cj σ = π'.dual := by rw [eσ]; convert hcj
  have e1 : AgreeAtAlmostAllPrimes F (tf F' {cf π'.dual hn}) (cjF c (tf F' {cf π' hn})) := by
    refine hT _ ?_
    have := (((BundledImplications.L.BundledAuxiliaryAutomorphy.B.au hGA1) F').2.2.2.2.2 σ (cf π' hn)).2
    filter_upwards [this] with v hv
    rw [← hv]
    simp [BaseChangeAndInduction.cjI, cjd]
  have e2 := TraceFunctionModel.ae_trans e1 (inv_ae hn od gal hr att c hc)
  have e3 : AgreeAtAlmostAllPrimes F (tf F' {cf π'.dual hn}) (stF (tf F' {cf π' hn})) := by
    refine TraceFunctionModel.ae_trans (TraceFunctionAlmostEqual.traceFunction_ae_eq_of_eventually_eq fsA gal.1 _ (fun v => (satI {cf π' hn} v).map (·⁻¹)) ?_)
      ((fsA F F' gal.1).2.2.2.2.2 _ 0).2.2.1
    have := (((BundledImplications.L.BundledAuxiliaryAutomorphy.B.au hGA1) F').1 {cf π' hn}).2.2.1
    filter_upwards [this] with v hv
    rw [← hv]
    simp [AutomorphicTensorProduct.dualI]
  exact TraceFunctionModel.ae_trans (TraceFunctionModel.ae_symm e3) e2
end DworkFamily.X.QuadraticBaseChangeTrace
end
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open NonSolubleDescent AutomorphicTensorProduct
open AutomorphicRepresentationsGL (Cusp)
noncomputable section
namespace DworkFamily.X.QuadraticDescentTwist
variable {n : ℕ} {F F' : Fld} [NumberField F] [NumberField F']
include hGA1 in
theorem _root_.BundledImplications.L.DworkTwistAndDescent.X.QuadraticDescentTwist.descent [IsCMField F'] (hn : 0 < n) (gal : GalOver F F') (cop : n.Coprime (F.relfinrank F'))
    (π' : Cusp F' (Fin n)) (u : π'.Unitary) (hI : ∀ s ∈ Gal F, AgreeAtAlmostAllPrimes F (cjF s (NonSolubleDescent.tf F' {cf π' hn})) (NonSolubleDescent.tf F' {cf π' hn})) :
    ∃ (χ : Gal F' →* ℂˣ) (π₀ : Cusp F (Fin n)), SolubleTowers.HasFiniteLevel₅ χ ∧ IsConjInvariantGaloisChar F χ ∧ π₀.Unitary ∧
      AgreeAtAlmostAllPrimes F (inF F' * NonSolubleDescent.tf F {cf π₀ hn}) (exF (fun g => (χ g : ℂ)) * NonSolubleDescent.tf F' {cf π' hn}) := by
  obtain ⟨χ, π₀, fl, iv, u0, rk, ae⟩ :=
    (BundledImplications.L.BundledAuxiliaryAutomorphy.B.desc hGA1) (BundledImplications.L.BundledAuxiliaryAutomorphy.C.tf hGA1) F F' (cf π' hn) gal (Or.inr inferInstance) u hI (Or.inr cop)
  obtain ⟨⟨m, ρ⟩, hm⟩ := π₀
  have e : m = n := rk
  subst e
  exact ⟨χ, ρ, fl, iv, u0, ae⟩
include hGA1 in
theorem _root_.BundledImplications.L.DworkTwistAndDescent.X.QuadraticDescentTwist.twist (hn : 0 < n) (gal : GalOver F F') {c : G} (hc : c ∈ Gal F) (hcn : c ∉ Gal F') (hcc : c * c = 1)
    (hprod : ∀ g ∈ Gal F, ∀ h ∈ Gal F, g ∉ Gal F' → h ∉ Gal F' → g * h ∈ Gal F') (π' : Cusp F' (Fin n))
    (χ : Gal F' →* ℂˣ) (π₀ : Cusp F (Fin n)) (fl : SolubleTowers.HasFiniteLevel₅ χ) (iv : IsConjInvariantGaloisChar F χ) (u0 : π₀.Unitary)
    (ae : AgreeAtAlmostAllPrimes F (inF F' * tf F {cf π₀ hn}) (exF (fun g => (χ g : ℂ)) * tf F' {cf π' hn})) :
    ∃ π : Cusp F (Fin n), π.Unitary ∧ AgreeAtAlmostAllPrimes F (inF F' * tf F {cf π hn}) (tf F' {cf π' hn}) := by
  obtain ⟨θ, flθ, hθ⟩ := QuadraticConjugationData.ext_inv hc hcn hcc hprod gal χ fl iv
  obtain ⟨η, uη, eη⟩ := (NonSolubleDescent.B.ag F F le_rfl).1 θ flθ
  refine ⟨π₀.tw η, (((BundledImplications.L.BundledAuxiliaryAutomorphy.B.au hGA1) F).2.2.2.1 (cf π₀ hn) u0).2.2.1 η uη, ?_⟩
  have e1 : AgreeAtAlmostAllPrimes F (tf F {cf (π₀.tw η) hn}) (exF (fun g => (θ g : ℂ)) * tf F {cf π₀ hn}) :=
    TraceFunctionModel.ae_trans (GaloisInvariantCharacters.tw_ae fsA (BundledImplications.L.BundledAuxiliaryAutomorphy.B.au hGA1) η (cf π₀ hn)) (TraceFunctionModel.ae_mul eη (TraceFunctionModel.ae_refl _))
  have e2 := TraceFunctionModel.ae_mul (TraceFunctionModel.ae_refl (inF F')) e1
  have e3 := TraceFunctionModel.ae_mul (TraceFunctionModel.ae_refl (exF (fun g => (θ g : ℂ)))) ae
  have inv : inF F' * tf F' {cf π' hn} = tf F' {cf π' hn} :=
    ((fsA F F' gal.1).2.2.2.2.2 (satI {cf π' hn}) 0).2.2.2.1
  have key : exF (fun g => (θ g : ℂ)) * exF (fun g => (χ g : ℂ)) * inF F' = inF F' := by
    funext P g
    simp only [Pi.mul_apply, NonSolubleDescent.exF, NonSolubleDescent.inF, WeilDeligneTheory.subgroupExtendByZero₃]
    by_cases h : g ∈ Gal F'
    · have hF : g ∈ Gal F := QuadraticConjugationData.gal_le gal.1 h
      rw [dif_pos hF, dif_pos h, if_pos h, hθ ⟨g, h⟩ ⟨g, hF⟩ rfl]
      simp
    · rw [if_neg h, mul_zero]
  have fin : exF (fun g => (θ g : ℂ)) * (exF (fun g => (χ g : ℂ)) * tf F' {cf π' hn}) = tf F' {cf π' hn} := by
    calc _ = exF (fun g => (θ g : ℂ)) * exF (fun g => (χ g : ℂ)) * inF F' * tf F' {cf π' hn} := by
            rw [mul_assoc (exF (fun g => (θ g : ℂ)) * exF (fun g => (χ g : ℂ))), inv, mul_assoc]
      _ = _ := by rw [key, inv]
  refine TraceFunctionModel.ae_trans e2 ?_
  rw [show inF F' * (exF (fun g => (θ g : ℂ)) * tf F {cf π₀ hn}) =
    exF (fun g => (θ g : ℂ)) * (inF F' * tf F {cf π₀ hn}) by ring]
  rw [← fin]
  exact e3
include hGA1 in
theorem _root_.BundledImplications.L.DworkTwistAndDescent.X.QuadraticDescentTwist.baseChange_of_almostEverywhere (hn : 0 < n) (hle : F ≤ F') (π : Cusp F (Fin n)) (π' : Cusp F' (Fin n))
    (ae : AgreeAtAlmostAllPrimes F (inF F' * tf F {cf π hn}) (tf F' {cf π' hn})) : PolarisedDeformation.IsWeakBaseChangeOf π π' := by
  refine ⟨hle, hn, ?_⟩
  have e := TraceFunctionModel.ae_trans ((fsR F F F' le_rfl (satI {cf π hn})).1 hle) ae
  have nz : EventuallyNonzeroParameters fun w => (satI {cf π hn} (und hle w)).map (· ^ fd hle w) := by
    have h0 := TraceFunctionAlmostEqual.nz (BundledImplications.L.BundledAuxiliaryAutomorphy.B.au hGA1) ({cf π hn} : Isob F)
    have h1 : ∀ᶠ w : AutomorphicTensorProduct.Pl F' in cofinite, 0 ∉ satI {cf π hn} (und hle w) :=
      BaseChangeAndInduction.ev_ov'.2 (h0.mono fun v hv w e => e ▸ hv)
    filter_upwards [h1] with w hw
    intro m
    obtain ⟨a, ha, h⟩ := Multiset.mem_map.1 m
    have a0 : a = 0 := by first | exact pow_eq_zero h | exact pow_eq_zero_iff'.1 h |>.1
    exact hw (a0 ▸ ha)
  have := TraceFunctionAlmostEqual.t_inj fsA hle _ _ nz (TraceFunctionAlmostEqual.nz (BundledImplications.L.BundledAuxiliaryAutomorphy.B.au hGA1) _) e
  filter_upwards [this] with w hw using hw.symm
end DworkFamily.X.QuadraticDescentTwist
end
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open NonSolubleDescent AutomorphicTensorProduct
open AutomorphicRepresentationsGL (Cusp)
noncomputable section
namespace DworkFamily.X.QuadraticBaseChangeFibre
variable {n : ℕ} {F F' : Fld} [NumberField F] [NumberField F']
include hGA1 in
theorem _root_.BundledImplications.L.DworkTwistAndDescent.X.QuadraticBaseChangeFibre.fibre [IsCMField F'] (hn : 0 < n) (gal : GalOver F F') {c : G} (hc : c ∈ Gal F) (hcn : c ∉ Gal F')
    (hcc : c * c = 1) (hprod : ∀ g ∈ Gal F, ∀ h ∈ Gal F, g ∉ Gal F' → h ∉ Gal F' → g * h ∈ Gal F')
    (π' : Cusp F' (Fin n)) (u' : π'.Unitary) (χ : Gal F' →* ℂˣ) (π₀ : Cusp F (Fin n)) (fl : SolubleTowers.HasFiniteLevel₅ χ) (iv : IsConjInvariantGaloisChar F χ)
    (u0 : π₀.Unitary) (ae0 : AgreeAtAlmostAllPrimes F (inF F' * tf F {cf π₀ hn}) (exF (fun g => (χ g : ℂ)) * tf F' {cf π' hn}))
    (σ : CF F) (uσ : σ.f.Unitary) (aeσ : AgreeAtAlmostAllPrimes F (inF F' * tf F {σ}) (tf F' {cf π' hn})) :
    ∃ θ : Gal F →* ℂˣ, SolubleTowers.HasFiniteLevel₅ θ ∧ (∀ (x : Gal F') (y : Gal F), (y : G) = x → θ y = (χ x)⁻¹) ∧
      AgreeAtAlmostAllPrimes F (tf F {σ}) (exF (fun g => (θ g : ℂ)) * tf F {cf π₀ hn}) := by
  have fb := ((BundledImplications.L.BundledAuxiliaryAutomorphy.B.fib hGA1) F F F' (cf π' hn) (cf π₀ hn) χ le_rfl gal.1 gal (Or.inr inferInstance) u' u0
    (fun s hs _ => hs) fl iv ae0).2 σ 0 uσ (fun _ h => absurd h (Multiset.notMem_zero _)) (by simpa using aeσ)
  obtain ⟨m, θm, flm, irr, sc, aeL⟩ := fb
  obtain rfl : m = 1 := dim_one θm irr χ sc hc hcn hprod hcc
  let θ : Gal F →* ℂˣ := (Matrix.detMonoidHom.comp θm).toHomUnits
  have tr : ∀ g, (θm g).trace = (θ g : ℂ) := fun g => by
    simp [θ, Matrix.trace_fin_one, Matrix.det_fin_one]
  refine ⟨θ, ?_, fun x y e => ?_, ?_⟩
  · obtain ⟨N, fdN, hN⟩ := flm
    exact ⟨N, fdN, fun g hg => Units.ext (by simp [θ, hN g hg])⟩
  · apply Units.ext
    rw [← tr, sc x y e]
    simp [Matrix.trace_fin_one]
  · have e1 : lift F (cf π₀ hn) θm = exF (fun g => (θm g).trace) * tf F {cf π₀ hn} := by
      unfold lift
      refine ind_self _ fun s hs => ?_
      rw [GaloisInvariantCharacters.conjFn_mul_distrib, trace_function_conj_invariant θm s hs]
      exact congrArg _ (TraceFunctionAlmostEqual.conjFn_multisetTrace fsA le_rfl (satI {cf π₀ hn}) s hs)
    rw [e1] at aeL
    convert aeL using 3
    funext g
    exact (tr g).symm
end DworkFamily.X.QuadraticBaseChangeFibre
end
end
section
variable (hGA1 : _root_.BundledImplications.A2) (hCoh : _root_.UnitarySimilitudeShimura.HasCoh) (hSBg : _root_.HilbertGaloisRepresentation.A.GaloisRepSupercuspidalPlace ∧ _root_.HilbertGaloisRepresentation.A.GaloisRepSteinbergPlace) (hCRe : _root_.Crystallinity.GaloisRepAtSplitPlaces) (htwistedSpectral : _root_.TwistedTraceFormula.TwistedTraceIdentityCMField)
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open NonSolubleDescent AutomorphicTensorProduct
open AutomorphicRepresentationsGL (Cusp)
noncomputable section
namespace DworkFamily.X.QuadraticBaseChangeDual
variable {n : ℕ} {F F' : Fld} [NumberField F] [NumberField F']
include hGA1 in
theorem _root_.BundledImplications.L.DworkTwistAndDescent.X.QuadraticBaseChangeDual.dual_st (hn : 0 < n) (π : Cusp F (Fin n)) : AgreeAtAlmostAllPrimes F (tf F {cf π.dual hn}) (stF (tf F {cf π hn})) := by
  refine TraceFunctionModel.ae_trans (TraceFunctionAlmostEqual.traceFunction_ae_eq_of_eventually_eq fsA le_rfl _ (fun v => (satI {cf π hn} v).map (·⁻¹)) ?_)
    ((fsA F F le_rfl).2.2.2.2.2 _ 0).2.2.1
  have := (((BundledImplications.L.BundledAuxiliaryAutomorphy.B.au hGA1) F).1 {cf π hn}).2.2.1
  filter_upwards [this] with v hv
  rw [← hv]
  simp [AutomorphicTensorProduct.dualI]
include hGA1 in
theorem _root_.BundledImplications.L.DworkTwistAndDescent.X.QuadraticBaseChangeDual.dual_weak_baseChange (hn : 0 < n) (π : Cusp F (Fin n)) (π' : Cusp F' (Fin n))
    (ae : AgreeAtAlmostAllPrimes F (inF F' * tf F {cf π hn}) (tf F' {cf π' hn}))
    (st : AgreeAtAlmostAllPrimes F (stF (tf F' {cf π' hn})) (tf F' {cf π' hn})) :
    AgreeAtAlmostAllPrimes F (inF F' * tf F {cf π.dual hn}) (tf F' {cf π' hn}) := by
  have e1 := TraceFunctionModel.ae_mul (TraceFunctionModel.ae_refl (inF F')) ((BundledImplications.L.DworkTwistAndDescent.X.QuadraticBaseChangeDual.dual_st hGA1) hn π)
  rw [in_st] at e1
  exact TraceFunctionModel.ae_trans e1 (TraceFunctionModel.ae_trans ((fsA F F le_rfl).2.2.2.1 _ _ ae) st)
end DworkFamily.X.QuadraticBaseChangeDual
end
end
