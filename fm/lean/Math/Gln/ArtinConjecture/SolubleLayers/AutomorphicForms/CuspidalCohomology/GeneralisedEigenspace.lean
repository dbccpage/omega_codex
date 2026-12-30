import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CuspidalCohomology.SatakeHeckeMultiplicityOne
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CuspidalCohomology.HeckeTwistAlgebra
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CuspidalCohomology.HarmonicSurjectivity
noncomputable section
namespace ArtinSoluble.X.CuspidalCohomology
open NumberField Filter
open AdelicSymplecticBasics (Pl)
open AutomorphicComparison (Rp GLv)
open ArithmeticGroupCohomology (Level LocalisationVanishes GLa GLq rationalToAdelicGL₅ localToAdelicGL)
open LocallySymmetricDeRham (IsIsotypicVector OpenLev latticeImage)
open ArtinGalois.RCt (IsLevelOutsideGL IsSphericalHeckeOperatorGL)
open AutomorphicCohomology.TwistCharacterVanishing (nuH OperatorCoefficientsRelated)
open ArtinGaloisProofs.t5_top ArtinGaloisProofs.t5_a2i ArtinGaloisProofs.HarmonicModuleConstituents ArtinGaloisProofs.HarmonicUnramifiedEigenvectors
open MvPolynomial (aeval)
attribute [-instance] AutomorphicCohomology.IntegralHermitianFactorization.dCP LocallySymmetricDeRham.AdelicUnitaryGroupFour.dCP

theorem mem_of_inherit {G : Type} [Group G] {M : Rp G} {A N : Submodule ℂ M.Y} {p e : Module.End ℂ M.Y} (hp : UnitaryBaseChange.UnitaryDescentAscent.Eqv M p) (pb : ∀ y, p y ∈ A)
    (pc : ∀ y ∈ A, p y = y) (irr : UnitaryBaseChange.IsIrreducibleSubrepresentation M N) {y z} (le : N ≤ Submodule.span ℂ (.range fun x => M.π x (y - p y))) (he : UnitaryBaseChange.UnitaryDescentAscent.Eqv M e) (m : z ∈ N) (eq : e z = e (y - p y))
    (inj : ∀ v ∈ N, e v = 0 → v = 0) {L} (I : IsIsotypicVector L M y) :
    (z ∈ A → z = 0) ∧ IsIsotypicVector L M z ∧ ∀ r, M.π.asAlgebraHom r y = 0 → M.π.asAlgebraHom r z = 0 := by
  have k (r) (h : M.π.asAlgebraHom r y = 0) := inj _ (alg_mem irr.2.1 r m) (by
    rw [map_asAlgebraHom_comm_of_eqv he, eq, ← map_asAlgebraHom_comm_of_eqv he, map_sub, ← map_asAlgebraHom_comm_of_eqv hp, h]; simp)
  have : Submodule.span ℂ (.range fun x => M.π x (y - p y)) ≤ LinearMap.ker p := Submodule.span_le.2 (by
    rintro _ ⟨x, rfl⟩
    change p (M.π x _) = 0
    rw [hp, map_sub p, pc _ (pb y), sub_self, map_zero])
  refine ⟨fun a => (pc z a).symm.trans (this (le m)), fun u => ?_, k⟩
  simpa [sub_eq_zero, I u] using k (.single u.1 1 - .single 1 (L.χ u).val)

theorem bij_of {G T X V ι δ : Type} [Group G] [CommRing T] [Algebra ℂ T] [AddCommGroup X] [Module T X] [AddCommGroup V] [Module ℂ V] {M : Rp G}
    {E : CharactersWithLocalConditions.Fld} [NumberField E] {N k : ℕ} {P : AutomorphicRepresentationsGL.Cusp E (Fin N)} {s : Pl E → ℕ → T} {Zs : Submodule ℂ V} {L : Level ℂ G}
    (i : M.Y →ₗ[ℂ] (Finset ι × δ → V)) (a : L.Act T) (f : M.Y → X)
    (hf : ∀ y ∈ isotypicSubmodule M L ⊓ harm i ⊤ k, (f y = 0 ↔ y = 0) ∧ (∀ z ∈ isotypicSubmodule M L ⊓ harm i ⊤ k, ∀ r : ℂ, f (r • y + z) = algebraMap ℂ T r • f y + f z) ∧
      ∀ t, M.π.asAlgebraHom (a.op t) y ∈ isotypicSubmodule M L ⊓ harm i ⊤ k ∧ f (M.π.asAlgebraHom (a.op t) y) = t • f y)
    (mem : ∀ y, IsIsotypicVector L M y → ((∀ p, i y p ∈ Zs) ↔ ∀ᶠ v in cofinite, ∀ j ∈ Finset.Icc 1 N, ∃ m : ℕ,
      M.π.asAlgebraHom (a.op ((s v j - algebraMap ℂ T (UnitaryTraceFormula.ev v N j (RamanujanSelberg.satR P v))) ^ m)) y = 0))
    (surj : ∀ x, IsEig P s x → ∃ y ∈ isotypicSubmodule M L ⊓ harm i ⊤ k, f y = x) : ∃ f : harm i Zs k → X,
    f 0 = 0 ∧ Set.BijOn f {y | IsIsotypicVector L M y.1} {x | IsEig P s x} ∧ ∀ y z : harm i Zs k, IsIsotypicVector L M y.1 →
      (IsIsotypicVector L M z.1 → ∀ r : ℂ, f (r • y + z) = algebraMap ℂ T r • f y + f z) ∧ ∀ t, z.1 = M.π.asAlgebraHom (a.op t) y.1 → f z = t • f y := by
  have V (y : harm i Zs k) (I : IsIsotypicVector L M y.1) : y.1 ∈ isotypicSubmodule M L ⊓ harm i ⊤ k := ⟨I, fun _ => trivial, y.2.2⟩
  have key {y} (m : y ∈ isotypicSubmodule M L ⊓ harm i ⊤ k) : (∀ p, i y p ∈ Zs) ↔ IsEig P s (f y) :=
    (mem _ m.1).trans <| eventually_congr <| .of_forall fun v => forall₂_congr fun j _ => exists_congr fun _ =>
      (hf _ ((hf y m).2.2 _).1).1.symm.trans ((hf y m).2.2 _).2.congr_left
  refine ⟨fun y => f y.1, (hf 0 (zero_mem _)).1.2 rfl, ⟨fun y I => (key (V y I)).1 y.2.1, fun y I z J (e : f y = f z) => ?_, fun x hx => ?_⟩, fun y z I =>
    ⟨fun J => (hf _ (V y I)).2.1 _ (V z J), fun t e => (congrArg f e).trans ((hf _ (V y I)).2.2 t).2⟩⟩
  · have := (hf _ (add_mem (Submodule.smul_mem _ (-1) (V y I)) (V z J))).1.1 (by
      rw [(hf _ (V y I)).2.1 _ (V z J), e, RingHom.map_neg, RingHom.map_one, neg_one_smul, neg_add_cancel])
    rw [neg_one_smul, neg_add_eq_zero] at this
    exact Subtype.ext this
  obtain ⟨y, m, rfl⟩ := surj x hx
  exact ⟨⟨y, (key m).2 hx, m.2.2⟩, m.1, rfl⟩

open ArtinGalois.ArchimedeanStandardDatum (GeneralLinearDatum₂ GiN)
open AutomorphicCohomology (GfN eN pulledBackGeneralLinearLevel cohomologyBottomDegree)
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
open scoped ArtinGalois.ArchimedeanStandardDatum UnitaryBaseChange Classical Matrix.Norms.Operator
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsTotallyComplex E] {n : ℕ} [SimpleTraceFormula.LG (GiN E n)] [SimpleTraceFormula.LG (GfN E n)] {l : ArtinGalois.RCt.WeightWithModels E (n + 1)} (u : GeneralLinearDatum₂ l)
  {Zs : Submodule ℂ u.d.g.π.E} {P : AutomorphicRepresentationsGL.Cusp E (Fin (n + 1))}
  {L : Level ℂ (GLa E (n + 1))} {S : Finset (Pl E)} {T : Type} [CommRing T] [Algebra ℂ T] {a : L.Act T} {a' : (pulledBackGeneralLinearLevel L).Act T} {s : Pl E → ℕ → T}
  (hL : IsLevelOutsideGL L S) (hc : OperatorCoefficientsRelated (-l.ex / 2) a a') (hs : ∀ v ∉ S, ∀ j ∈ Finset.Icc 1 (n + 1), IsSphericalHeckeOperatorGL a v j (s v j))

theorem tw_back (P : AutomorphicRepresentationsGL.Cusp E (Fin (n + 1))) (x : ℝ) : (P.twAbs (x / 2)).twAbs (-x / 2 : ℝ) = P := by
  simp [AutomorphicRepresentationsGL.twAbs_add, neg_div, AutomorphicRepresentationsGL.twAbs_zero]

include hL hc hs

theorem eigen (cor : u.d.cor Zs P) {y} (m : ∀ p, u.i y p ∈ Zs) (I : IsIsotypicVector (pulledBackGeneralLinearLevel L) u.M y) : ∀ᶠ v in cofinite, ∀ j ∈ Finset.Icc 1 (n + 1),
    u.M.π.asAlgebraHom (a'.op (s v j)) y = UnitaryTraceFormula.ev v (n + 1) j (RamanujanSelberg.satR (P.twAbs (-l.ex / 2 : ℝ)) v) • y := by
  have sph : ∀ᶠ v in cofinite, (P.loc v).Sph := AutomorphicTensorProduct.glob_sph CyclicBaseChange.Top.inn ⟨⟨_, P⟩, n.succ_pos⟩
  filter_upwards [S.eventually_cofinite_notMem, sph] with v hv ⟨z, z0, hz⟩ j hj
  obtain ⟨e, e1, e2⟩ := tw_iso P v (-l.ex / 2)
  have := dbl_eq (e.map_ne_zero_iff.2 z0) (fun k m => by rw [e2, nu_integralGLSubgroup _ _ m, hz k m, Units.val_one, one_smul]) (Finset.mem_Icc.1 hj).2
  rw [e1, ← e.map_smul] at this
  refine (LocallySymmetricDeRham.LevelFixedVectors.iso_congr I (mem_level_ideal_of_mapDomain_mem ?_)).trans (eig_part u hL cor m I hv z0 hz (e.injective this))
  rw [AutomorphicCohomology.TwistCharacterVanishing.map_sub', map_op hc, ← LocallySymmetricDeRham.LevelFixedVectors.phi_eq (eN E n), phi_inc, ← AutomorphicCohomology.GroupAlgebraIdealTwist.twist_map, ← map_sub, ← dbl_map _ (loc_inj v)]
  exact AutomorphicCohomology.CharacterTwistCohomology.twist_ideal L _ (nu_lev hL _) (hs v hv j hj)

theorem mem_iff (cor : u.d.cor Zs (P.twAbs (l.ex / 2))) {y} (I : IsIsotypicVector (pulledBackGeneralLinearLevel L) u.M y) : (∀ p, u.i y p ∈ Zs) ↔
    ∀ᶠ v in cofinite, ∀ j ∈ Finset.Icc 1 (n + 1), ∃ m : ℕ,
      u.M.π.asAlgebraHom (a'.op ((s v j - algebraMap ℂ T (UnitaryTraceFormula.ev v (n + 1) j (RamanujanSelberg.satR P v))) ^ m)) y = 0 := by
  refine ⟨fun m => (eigen u hL hc hs cor m I).mono fun v h j m => ⟨1, by rw [op_pow I (h j m), tw_back, sub_self, pow_one, zero_smul]⟩, fun h => ?_⟩
  obtain ⟨p, pa, pb, pc⟩ := (semisimple_harmonicModule u).1 _ (inv_part u (u.spectralCorrespondence₂.irr _ _ cor).1)
  suffices e : y = p y by rw [e]; exact fun q => pb y q trivial
  by_contra ne
  obtain ⟨Z, hZ, N, irr, le, lo, e, he, z, m, z0, eq, inj⟩ := ex_N u (sub_ne_zero.2 ne)
  obtain ⟨Q, cQ⟩ := u.spectralCorrespondence₂.ex Z hZ
  obtain ⟨zero, J, k⟩ := mem_of_inherit pa pb pc irr lo he m eq inj I
  obtain rfl : Q.twAbs (-l.ex / 2 : ℝ) = P := eq_of_ev n.succ_pos (by
    filter_upwards [h, eigen u hL hc hs cQ (fun q => le m q trivial) J] with v h e j m
    obtain ⟨i, h⟩ := h j m
    exact sub_eq_zero.1 (eq_zero_of_pow_eq_zero ((smul_eq_zero.1 ((op_pow J (e j m) _ i).symm.trans (k _ h))).resolve_right z0)))
  rw [show (Q.twAbs (-l.ex / 2 : ℝ)).twAbs (l.ex / 2) = Q by simp [AutomorphicRepresentationsGL.twAbs_add, neg_div, AutomorphicRepresentationsGL.twAbs_zero]] at cor
  obtain rfl := cQ.2.trans cor.2.symm
  exact z0 (zero (le m))

variable {W : GLq E (n + 1) →* Matrix l.δ l.δ ℂ} (hWa : ArtinGalois.RCt.IsAlgebraicRepresentationGL W)
  (hWe : ∀ γ, W γ = Matrix.of (l.ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ))
include hWa hWe

theorem cuspidal {C F} (cu : ArtinGalois.ArchimedeanStandardDatum.IsStandardCuspSystem₂ u.d C F) (le : (pulledBackGeneralLinearLevel L).K ≤ AutomorphicCohomology.KfN E n) {θ : T →ₐ[ℂ] ℂ}
    (no : ¬ ArtinGalois.RCt.IsIsobaricSystem (n + 1) 2 S fun v j => θ (s v j)) : Cuspidal (g := u.d.g) u.w F a' θ := by
  obtain ⟨EP, FT, CA, -, SM, -⟩ := AutomorphicCohomology.deRhamInputs_holds
  refine ⟨le, fun σ ⟨j, m⟩ => dies_cohomology_parabolicSubgroup FT CA AutomorphicCohomology.deRhamIsomorphism_holds AutomorphicCohomology.cohIso_holds AutomorphicCohomology.zSplit_holds AutomorphicCohomology.twChar_holds ArtinGalois.ArchimedeanStandardDatum.cohN_holds u W hWa hWe hL a a' hc θ s hs no _
    ((parD E _ n.succ_pos).2 _ ⟨j.val + 1, Finset.mem_image.2 ⟨j, m, rfl⟩, by omega, by omega⟩) (mem_par u cu σ ⟨j, m⟩), fun ψ f d c sq pe Φ ev => ?_⟩
  by_contra ne
  have q0 (v : Pl E) (z : ℂ) : (SymplecticTransfer.qv v : ℂ) ^ z ≠ 0 := by simp [(SymplecticTransfer.residueCard_pos₃ v).ne']
  refine no (iso_congr (fun v _ k _ => div_mul_cancel₀ _ (q0 v _)) (ArtinGalois.ArchimedeanStandardDatum.psiN_holds AutomorphicCohomology.eigToDat_holds AutomorphicCohomology.dataComp_holds ArtinGalois.ArchimedeanStandardDatum.wignerLemmaHarmonicForms_holds EP CA SM E n l u L S ψ
    (fun v k => θ (s v k) / (SymplecticTransfer.qv v : ℂ) ^ ((k : ℂ) * l.ex / 2)) hL f d c sq pe Φ ne fun v hv k hk => ?_))
  have e := AutomorphicCohomology.PrimitiveOfKilling.f_ideal u.w CA u.groupStructure₃ (op_sub_smul_heckeElement_rel hc (nu_lev hL _) (hs v hv k hk)) f
  rw [AutomorphicCohomology.HeckeLevelKilling.heckeActionForm_sub_left, AutomorphicCohomology.HeckeLevelKilling.heckeActionForm_smul_left₂, sub_eq_zero, ev, normCharacter_heckeElement _ _ (Finset.mem_Icc.1 hk).2, Complex.ofReal_cpow (SymplecticTransfer.residueCard_pos₃ v).le,
    show ((-(k : ℝ) * (-l.ex / 2) : ℝ) : ℂ) = k * l.ex / 2 by push_cast; ring] at e
  rw [div_eq_inv_mul, mul_smul, e, inv_smul_smul₀ (q0 _ _)]

set_option maxHeartbeats 400000 in
theorem exists_bij (cor : u.d.cor Zs (P.twAbs (l.ex / 2))) (k : ℕ) : ∃ f : harm u.i Zs k → AutomorphicCohomology.latticeCoefficientCohomology u.w u.Γ a' k,
    f 0 = 0 ∧ Set.BijOn f {y | IsIsotypicVector (pulledBackGeneralLinearLevel L) u.M y.1} {x | IsEig P s x} ∧ ∀ y z : harm u.i Zs k, IsIsotypicVector (pulledBackGeneralLinearLevel L) u.M y.1 →
      (IsIsotypicVector (pulledBackGeneralLinearLevel L) u.M z.1 → ∀ r : ℂ, f (r • y + z) = algebraMap ℂ T r • f y + f z) ∧
      ∀ t, z.1 = u.M.π.asAlgebraHom (a'.op t) y.1 → f z = t • f y := by
  have tmp := ArtinGalois.ArchimedeanStandardDatum.cohN_holds AutomorphicCohomology.cohIso_holds AutomorphicCohomology.zSplit_holds AutomorphicCohomology.twChar_holds E n l u L S hL
  obtain ⟨o, c, le, -⟩ := tmp
  have tmp := ArtinGalois.ArchimedeanStandardDatum.cuspN_holds AutomorphicCohomology.graysonHeightProperties_holds TwistedTraceFormula.C.deg1 TwistedTraceFormula.C.deg2 E n u.d u.lie
  obtain ⟨C, F, cu⟩ := tmp
  have tmp := exists_full (w := u.w) (g := u.d.g) u.groupStructure₃ u.symmetricSpaceStructure u.lie.star u.harm cu.dec o c le
  obtain ⟨h, full⟩ := tmp
  have tmp := full.exists_class F a' k
  obtain ⟨f, hf, surj⟩ := tmp
  refine bij_of u.i a' f hf (fun _ => mem_iff u hL hc hs cor) fun x hx => ?_
  let S' := S ∪ (eventually_cofinite.1 hx).toFinset
  let σ := {p : Pl E × ℕ // p.1 ∉ S' ∧ p.2 ∈ Finset.Icc 1 (n + 1)}
  let t (p : σ) := s p.1.1 p.1.2
  exact surj t (fun p => UnitaryTraceFormula.ev p.1.1 (n + 1) p.1.2 (RamanujanSelberg.satR P p.1.1))
    (cuspidal u (S := S') (a := comp a (aeval t)) (a' := comp a' (aeval t)) (s := fun v j => if h : v ∉ S' ∧ j ∈ Finset.Icc 1 (n + 1) then .X ⟨(v, j), h⟩ else 0)
      (level_mono_places hL Finset.subset_union_left) (fun r => hc (aeval t r))
      (fun v a j b => by rw [dif_pos ⟨a, b⟩]; simp only [IsSphericalHeckeOperatorGL, comp, MvPolynomial.aeval_X]; exact hs v (Finset.notMem_union.1 a).1 j b)
      hWa hWe cu le (not_isobaricSum_of_satake (P := P) n.succ_pos fun v a j b => by rw [dif_pos ⟨a, b⟩, MvPolynomial.aeval_X])) x fun p =>
    not_not.1 (mt (eventually_cofinite.1 hx).mem_toFinset.2 (Finset.notMem_union.1 p.2.1).2) _ p.2.2

end ArtinSoluble.X.CuspidalCohomology
