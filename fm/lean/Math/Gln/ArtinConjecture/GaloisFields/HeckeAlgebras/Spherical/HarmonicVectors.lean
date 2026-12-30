import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicModule.VectorExistence
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.WeightReduction
set_option autoImplicit false
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter Matrix
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange UnitaryBaseChange.UnitaryDescentAscent
open UnitaryTraceFormula (StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL IsLev)
open LocallySymmetricDeRham (IsIsotypicVector pullLev)
open LocallySymmetricDeRham.LevelFixedVectors (iso_congr mem_of_phi alg_eqv alg_eqv')
open ArtinGalois.ArchimedeanStandardDatum (LatticeDatumChoices₃ GeneralLinearDatum₂ GiN loI)
open scoped ArtinGalois.ArchimedeanStandardDatum
open AutomorphicCohomology (GfN eN KfN pulledBackGeneralLinearLevel)
open AutomorphicCohomology.TwistCharacterVanishing (nuH OperatorCoefficientsRelated)
open AutomorphicCohomology.CharacterTwistCohomology (twist twist_ideal)
open AutomorphicCohomology.GroupAlgebraIdealTwist (twist_map)
open ArtinGaloisProofs.HarmonicModuleConstituents ArtinGaloisProofs.t5_a2i
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGaloisProofs.HarmonicUnramifiedEigenvectors
attribute [local instance] loI
attribute [-instance] AutomorphicCohomology.IntegralHermitianFactorization.dCP LocallySymmetricDeRham.AdelicUnitaryGroupFour.dCP
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsTotallyComplex E] {n : ℕ} [LG (ArtinGalois.ArchimedeanStandardDatum.GiN E n)] [LG (GfN E n)] {l : ArtinGalois.RCt.WeightWithModels E (n + 1)}

theorem alg_mem {G : Type} [Group G] {M : Rp G} {N : Submodule ℂ M.Y} (h : IsInvariantSubmodule M N) (r : MonoidAlgebra ℂ G) {y : M.Y}
    (hy : y ∈ N) : M.π.asAlgebraHom r y ∈ N := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add]; exact N.add_mem ha hb
  | single g c => rw [Representation.asAlgebraHom_single]; exact N.smul_mem _ (h g y hy)

theorem map_asAlgebraHom_comm_of_eqv {G : Type} [Group G] {M : Rp G} {e : Module.End ℂ M.Y} (h : Eqv M e) (r : MonoidAlgebra ℂ G) (y : M.Y) :
    e (M.π.asAlgebraHom r y) = M.π.asAlgebraHom r (e y) := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | single g c => simp only [Representation.asAlgebraHom_single, LinearMap.smul_apply, map_smul, h g y]

theorem lev_unr {L : Level ℂ (GLa E (n + 1))} {S : Finset (Pl E)} (hL : ArtinGalois.RCt.IsLevelOutsideGL L S) {v : Pl E} (hv : v ∉ S)
    {k} (hk : k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin (n + 1))) : ∃ h : localToAdelicGL v k ∈ L.K, L.χ ⟨localToAdelicGL v k, h⟩ = 1 := by
  obtain ⟨J, -, hK, hJS⟩ := hL.prod
  obtain ⟨J', -, hJS', hχ⟩ := hL.ker
  refine ⟨by rw [hK]; exact loc_mem (J := J) (by rw [hJS v hv]; exact hk), ?_⟩
  exact hχ ⟨_, _⟩ (loc_mem (J := J') (by rw [hJS' v hv]; exact hk))

theorem eig_irr (u : GeneralLinearDatum₂ l) {L : Level ℂ (GLa E (n + 1))} {S : Finset (Pl E)} (hL : ArtinGalois.RCt.IsLevelOutsideGL L S)
    {Pi : Cusp E (Fin (n + 1))} {N} (hN : IsIrreducibleSubrepresentation u.M N) (hLJ : HasLocalIntertwiners u Pi N) {Y} (hY : Y ∈ N) (hI : IsIsotypicVector (pulledBackGeneralLinearLevel L) u.M Y)
    {v : Pl E} (hv : v ∉ S) {z : (Pi.loc v).Y} (z0 : z ≠ 0) (hz : ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin (n + 1)), (Pi.loc v).π k z = z)
    {r : MonoidAlgebra ℂ (GLv (Fin (n + 1)) v)} {s : ℂ} (hr : (Pi.loc v).π.asAlgebraHom r z = s • z) :
    u.M.π.asAlgebraHom (MonoidAlgebra.mapDomain (inc v) r) Y = s • Y := by
  obtain ⟨m, ι, q, h1, h2, h3⟩ := split_of_hasLocalIntertwiners u hN hLJ v ⟨Y, hY⟩
  have key : ((LocA.invariantSubrepresentation₂ u.M N hN.2.1).asAlgebraHom (MonoidAlgebra.mapDomain (inc v) r)) ⟨Y, hY⟩ = s • (⟨Y, hY⟩ : N) := by
    conv_lhs => rw [← h3]
    conv_rhs => rw [← h3]
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    obtain ⟨c, hc⟩ := UnitaryBaseChange.UQ.sph_line (Pi.loc v) (LocalHarmonicAnalysis.locAll.1 E (n + 1) Pi v).1.1 z (q a ⟨Y, hY⟩) z0 hz fun k hk => by
      obtain ⟨h, e⟩ := lev_unr hL hv hk
      rw [← h2]
      congr 1
      refine Subtype.ext ((hI ⟨inc v k, inc_mem h⟩).trans ?_)
      rw [chi_inc h, e, Units.val_one, one_smul]
    rw [← alg_eqv (h1 a), hc, map_smul ((Pi.loc v).π.asAlgebraHom r), hr, smul_comm c s z, map_smul]
  exact (LocallySymmetricDeRham.LevelFixedVectors.sub_alg _ _ _ _ _).symm.trans (congrArg Subtype.val key)

theorem eig_part (u : GeneralLinearDatum₂ l) {L : Level ℂ (GLa E (n + 1))} {S : Finset (Pl E)} (hL : ArtinGalois.RCt.IsLevelOutsideGL L S)
    {Zs} {Pi : Cusp E (Fin (n + 1))} (hc : u.d.cor Zs Pi) {y : u.M.Y} (hy : ∀ p, u.i y p ∈ Zs) (hI : IsIsotypicVector (pulledBackGeneralLinearLevel L) u.M y)
    {v : Pl E} (hv : v ∉ S) {z : (Pi.loc v).Y} (z0 : z ≠ 0) (hz : ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin (n + 1)), (Pi.loc v).π k z = z)
    {r : MonoidAlgebra ℂ (GLv (Fin (n + 1)) v)} {s : ℂ} (hr : (Pi.loc v).π.asAlgebraHom r z = s • z) :
    u.M.π.asAlgebraHom (MonoidAlgebra.mapDomain (inc v) r) y = s • y := by
  have hP := inv_part u (u.spectralCorrespondence₂.irr Zs Pi hc).1
  have hyP : y ∈ part u.d.g u.i Zs := fun p _ => hy p
  by_contra hne
  obtain ⟨d, hd⟩ : ∃ d, d = u.M.π.asAlgebraHom (MonoidAlgebra.mapDomain (inc v) r) y - s • y := ⟨_, rfl⟩
  have d0 : d ≠ 0 := fun e => hne (sub_eq_zero.1 (hd ▸ e))
  have hdP : d ∈ part u.d.g u.i Zs := hd ▸ Submodule.sub_mem _ (alg_mem hP _ hyP) (Submodule.smul_mem _ _ hyP)
  have hle : orb u.M d ≤ part u.d.g u.i Zs := Submodule.span_le.2 (by
    rintro _ ⟨x, rfl⟩
    exact hP x d hdP)
  obtain ⟨N, hNY, hN⟩ := (semisimple_harmonicModule u).2 (orb u.M d) (inv_orb _ _) fun e => d0 (by
    have := mem_orb u.M d
    rw [e, Submodule.mem_bot] at this; exact this)
  obtain ⟨p, pa, pb, pc⟩ := (semisimple_harmonicModule u).1 _ hN.2.1
  have hI' : IsIsotypicVector (pulledBackGeneralLinearLevel L) u.M (p y) := fun k => by rw [← pa, hI k, map_smul]
  have e0 : p d = 0 := by
    rw [hd, map_sub, map_smul, map_asAlgebraHom_comm_of_eqv pa,
      eig_irr u hL hN (hasLocalIntertwiners_of_le_part u hc hN (hNY.trans hle)) (pb y) hI' hv z0 hz hr, sub_self]
  have ho : orb u.M d ≤ LinearMap.ker p := Submodule.span_le.2 (by
    rintro _ ⟨x, rfl⟩
    show p (u.M.π x d) = 0
    rw [pa, e0, map_zero])
  obtain ⟨m, hm, m0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN.1
  exact m0 ((pc m hm).symm.trans (ho (hNY hm)))

theorem dbl_map {G H : Type} [Group G] [Group H] (j : H →* G) (hj : Function.Injective j) (K : Subgroup H) (x : H) :
    ArithmeticGroupCohomology.dbl ℂ j K x = MonoidAlgebra.mapDomain j (ArithmeticGroupCohomology.dbl ℂ (MonoidHom.id H) K x) := by
  let f : MonoidAlgebra ℂ H →+ MonoidAlgebra ℂ G :=
    { toFun := MonoidAlgebra.mapDomain j
      map_zero' := by simp [MonoidAlgebra.mapDomain]
      map_add' := fun a b => MonoidAlgebra.mapDomain_add _ a b }
  have hf : Function.Injective f := MonoidAlgebra.mapDomain_injective hj
  show _ = f _
  rw [ArithmeticGroupCohomology.dbl, ArithmeticGroupCohomology.dbl, AddMonoidHom.map_finsum_of_injective f hf]
  refine finsum_congr fun h => ?_
  rw [AddMonoidHom.map_finsum_of_injective f hf]
  refine finsum_congr fun _ => ?_
  exact (MonoidAlgebra.mapDomain_single).symm

theorem loc_inj (v : Pl E) : Function.Injective (localToAdelicGL v : GLv (Fin (n + 1)) v → GLa E (n + 1)) := fun a b h => by
  rw [← equiv_placeInclusion_eq_localGL (n := n), ← equiv_placeInclusion_eq_localGL (n := n)] at h
  have := congrArg (cpt v) (eN_injective₂ h)
  rwa [cpt_inc, cpt_inc] at this

theorem eig_all (u : GeneralLinearDatum₂ l) {L : Level ℂ (GLa E (n + 1))} {S : Finset (Pl E)} (hL : ArtinGalois.RCt.IsLevelOutsideGL L S)
    {a : L.Act (AutomorphicCohomology.TS S (n + 1))} (sph : AutomorphicCohomology.IsSph a) {a' : (pulledBackGeneralLinearLevel L).Act (AutomorphicCohomology.TS S (n + 1))} {x : ℝ}
    (hc' : OperatorCoefficientsRelated (-x) a a') {θ : AutomorphicCohomology.TS S (n + 1) →ₐ[ℂ] ℂ} {Pi : Cusp E (Fin (n + 1))} (he : ArtinGalois.RCt.LocEig a θ Pi)
    {Zs} (hc : u.d.cor Zs (Pi.twAbs (x : ℂ))) {y : u.M.Y} (hy : ∀ p, u.i y p ∈ Zs) (hI : IsIsotypicVector (pulledBackGeneralLinearLevel L) u.M y)
    (t : AutomorphicCohomology.TS S (n + 1)) : u.M.π.asAlgebraHom (a'.op t) y = θ t • y := by
  induction t using MvPolynomial.induction_on with
  | C c =>
    rw [show (MvPolynomial.C c : AutomorphicCohomology.TS S (n + 1)) = algebraMap ℂ _ c from rfl, iso_congr hI (a'.alg c), AlgHom.commutes,
      AlgHom.commutes]
    simp
  | add p q hp hq => rw [iso_congr hI (a'.add p q), map_add, LinearMap.add_apply, hp, hq, map_add, add_smul]
  | mul_X p i hp =>
    rw [mul_comm p, iso_congr hI (a'.mul _ p), map_mul, Module.End.mul_apply, hp, map_smul, map_mul, mul_smul,
      smul_comm]
    congr 1
    obtain ⟨z, z0, zK, zE⟩ := he i.1.1
    obtain ⟨e, e1, e2⟩ := tw_iso Pi i.1.1 x
    obtain ⟨r, hr⟩ : ∃ r, r = ArithmeticGroupCohomology.dbl ℂ (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup i.1.1 (Fin (n + 1))) (UnitaryTraceFormula.tk i.1.1 (n + 1) (i.2 + 1)) := ⟨_, rfl⟩
    have hr' : a.op (MvPolynomial.X i) - MonoidAlgebra.mapDomain (localToAdelicGL i.1.1) r ∈ L.ideal := by
      rw [hr, ← dbl_map _ (loc_inj _)]
      exact sph i
    have hinv : (nuH E (n + 1) (-x)).comp (localToAdelicGL i.1.1) = ((nuH E (n + 1) x).comp (localToAdelicGL i.1.1))⁻¹ := by
      ext g
      rw [nu_neg]; rfl
    have hm : MonoidAlgebra.mapDomain (eN E n) (a'.op (MvPolynomial.X i)) -
        MonoidAlgebra.mapDomain (localToAdelicGL i.1.1) (twist ((nuH E (n + 1) (-x)).comp (localToAdelicGL i.1.1)) r) ∈ L.ideal := by
      rw [map_op hc', ← twist_map, ← map_sub]
      exact twist_ideal L _ (nu_lev hL _) hr'
    rw [iso_congr hI (x := a'.op (MvPolynomial.X i))
      (x' := MonoidAlgebra.mapDomain (inc i.1.1) (twist ((nuH E (n + 1) (-x)).comp (localToAdelicGL i.1.1)) r))
      (mem_of_phi (p := eN E n) _ (UnitaryTraceFormula.e0 E (n + 1)).surjective (by rw [map_sub, phi_inc, LocallySymmetricDeRham.LevelFixedVectors.phi_eq]; exact hm))]
    refine eig_part u hL hc hy hI i.1.2 (z := e z) (fun h => z0 (by simpa using h)) (fun k hk => ?_) ?_
    · obtain ⟨h, h'⟩ := lev_unr hL i.1.2 hk
      rw [e2, nu_lev hL x _ h, zK k h, h']
      simp
    · rw [e1, hinv, AutomorphicCohomology.CharacterTwistCohomology.twist_inv, zE _ _ hr', map_smul]

end ArtinGaloisProofs.HarmonicUnramifiedEigenvectors
