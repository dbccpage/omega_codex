import Gln.ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.DeRhamHypotheses
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.IsobaricEigensystems.SystemsAreIsobaric
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.ParameterInduction
import Gln.ArtinConjecture.GaloisFields.Families.CohomologyFiniteness.StabilizerResolutionOpenLevel
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.FiniteType.ChainComplexComparison
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.Defs
import Gln.Functoriality.SmallRank.Assembly.CuspForms.FunctionsAndRepresentations
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Weights.CoefficientWeight
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Weights.CohomologyEmbedding
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open scoped NumberField Matrix Classical
open NumberField Filter
open ArithmeticGroupCohomology (localToAdelicGL localComponentGL prodGL dbl)
open AutomorphicCohomology (TS principalLevel₂ IsSph ActsAsSphericalHeckeOperator heckeEigensystemOfHom)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinGaloisProofs.WeightConventionPairing
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.CuspidalCohomologyInputs
open ArtinGaloisProofs.l1a (auxComplex)

theorem exists_card_eq_and_satake_of_isobaric {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsTotallyComplex E] (B : AutomorphicTensorProduct.Isob E) :
    ∃ S : RamanujanSelberg.RealIsobaricSum E, S.r = Multiset.card B ∧ ∀ v, AutomorphicTensorProduct.SphI B v → S.HasIsobaricSatakeParameters v (AutomorphicTensorProduct.satI B v) := by
  have hx : ∀ π : AutomorphicTensorProduct.CF E, ∃ x : ℝ, (π.f.twAbs x).Unitary := fun π => by
    haveI : Nonempty (Fin π.rk) := ⟨⟨0, π.2⟩⟩
    exact AutomorphicRepresentationsGL.Cusp.exists_unitary π.f
  choose x hx using hx
  let R : RamanujanSelberg.IsobaricMultiset E := B.map fun π => ((⟨⟨π.rk, π.f.twAbs (x π)⟩, π.2, hx π⟩ : AutomorphicRepresentationsGL.UC E), -x π)
  choose F hFn hFs hFi using RamanujanSelberg.up E
  refine ⟨⟨R.toList.length, fun i => F R.toList[i.1].1, fun i => R.toList[i.1].2⟩,
    by simp [R], fun v hv => ?_⟩
  have h2 : RamanujanSelberg.HasIsobaricSatake R v (AutomorphicTensorProduct.satI B v) := by
    refine ⟨fun p hp => ?_, ?_⟩
    · obtain ⟨π, hπ, rfl⟩ := Multiset.mem_map.1 hp
      exact AutomorphicTensorProduct.Sl.sph_abs _ (hv π hπ)
    · rw [AutomorphicTensorProduct.satI, Multiset.bind_map]
      refine Multiset.bind_congr fun π hπ => ?_
      have e := BaseChangeAndInduction.SupportCharacterSeparation.sat_abs BaseChangeAndInduction.Main.glob π.f π.2 (x π : ℂ) (hv π hπ) (AutomorphicTensorProduct.Sl.sph_abs _ (hv π hπ))
      show AutomorphicTensorProduct.sat (π.f.loc v) = (AutomorphicTensorProduct.sat ((π.f.twAbs (x π)).loc v)).map _
      rw [e, Multiset.map_map]
      conv_lhs => rw [← Multiset.map_id (AutomorphicTensorProduct.sat (π.f.loc v))]
      refine Multiset.map_congr rfl fun z _ => ?_
      have q0 : (0 : ℝ) < SymplecticTransfer.qv v := SymplecticTransfer.residueCard_pos₃ v
      show z = z * (SymplecticTransfer.qv v : ℂ) ^ (-(x π : ℂ)) * (((SymplecticTransfer.qv v : ℝ) ^ (- -x π) : ℝ) : ℂ)
      rw [neg_neg, Complex.ofReal_cpow q0.le, mul_assoc,
        ← Complex.cpow_add _ _ (by exact_mod_cast q0.ne'), neg_add_cancel, Complex.cpow_zero, mul_one]
  obtain ⟨h1, h2⟩ := h2
  refine ⟨fun i => RamanujanSelberg.sat R.toList[i.1].1 v,
    fun i => hFs _ v (h1 _ (Multiset.mem_toList.1 (List.getElem_mem _))), ?_⟩
  rw [h2]
  exact RamanujanSelberg.FunctionRepresentationPassage.bind_sum R _

theorem loc_sat {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsTotallyComplex E] {N : ℕ} (hN : 0 < N) {L : ArithmeticGroupCohomology.Level ℂ (ArithmeticGroupCohomology.GLa E N)}
    {S : Finset (RamanujanSelberg.Pl E)} {T : Type} [CommRing T] [Algebra ℂ T] (a : L.Act T) (θ : T →ₐ[ℂ] ℂ) (s : RamanujanSelberg.Pl E → ℕ → T)
    (hL : ArtinGalois.RCt.IsLevelOutsideGL L S) (hs : ∀ v ∉ S, ∀ j ∈ Finset.Icc 1 N, ArtinGalois.RCt.IsSphericalHeckeOperatorGL a v j (s v j)) {Pi : AutomorphicRepresentationsGL.Cusp E (Fin N)}
    {wt : (E →+* ℂ) → Fin N → ℤ} (hw : Pi.Wt wt) (hloc : ArtinGalois.RCt.LocEig a θ Pi) :
    ∀ v ∉ S, AutomorphicTensorProduct.SphI ({AutomorphicTensorProduct.cf Pi hN} : AutomorphicTensorProduct.Isob E) v ∧
      ∀ k ∈ Finset.Icc 1 N, θ (s v k) = UnitaryTraceFormula.ev v N k (AutomorphicTensorProduct.satI ({AutomorphicTensorProduct.cf Pi hN} : AutomorphicTensorProduct.Isob E) v) := by
  intro v hv
  obtain ⟨y, y0, hfix, heig⟩ := hloc v
  obtain ⟨J, -, hK, hJ⟩ := hL.prod
  obtain ⟨J', -, hJ', hχ⟩ := hL.ker
  have hy : ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin N), (Pi.loc v).π k y = y := by
    intro k hk
    have m1 : localToAdelicGL v k ∈ L.K := by
      rw [hK]; exact AutomorphicCohomology.DoubleCosetOrbitIsotypic.loc_mem J (by rw [hJ v hv]; exact hk)
    have m2 : localToAdelicGL v k ∈ prodGL J' := AutomorphicCohomology.DoubleCosetOrbitIsotypic.loc_mem J' (by rw [hJ' v hv]; exact hk)
    rw [hfix k m1, hχ ⟨_, m1⟩ m2]
    simp
  have good : (Pi.loc v).Good := (LocalHarmonicAnalysis.locAll.1 E N Pi v).1.1
  have sph : (Pi.loc v).Sph := ⟨y, y0, hy⟩
  refine ⟨?_, fun k hk => ?_⟩
  · intro π hπ
    rw [Multiset.mem_singleton] at hπ
    subst hπ
    exact sph
  have hf : (UnitaryTraceComparison.dc (SymplecticTransfer.IntegralGLSubgroup v (Fin N)) (UnitaryTraceFormula.tk v N k)).Finite := (UnitaryTraceFormula.hL0 UnitaryTraceFormula.os0 E v N (UnitaryTraceFormula.tk v N k)).1
  have e1 := heig (s v k) (ArithmeticGroupCohomology.dbl ℂ (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup v (Fin N)) (UnitaryTraceFormula.tk v N k))
    (by rw [← AutomorphicCohomology.DoubleCosetOrbitIsotypic.dbl_map _ _ _ hf]; exact hs v hv k hk)
  rw [AutomorphicCohomology.DoubleCosetOrbitIsotypic.act_dbl _ _ _ hf] at e1
  have Lc := (UnitaryTraceFormula.localTraceProperties_holds UnitaryTraceFormula.os0 UnitaryTraceFormula.hL0 E N v hN (Pi.loc v) good).2.2.2.2.2.2.2 sph
  have e2 := Lc.2.2.2.2.1 y ((Representation.mem_invariants _ _).2 fun u => hy u u.2) k (Finset.mem_Icc.1 hk).2
  have e3 : AutomorphicTensorProduct.satI {AutomorphicTensorProduct.cf Pi hN} v = AutomorphicTensorProduct.sat (Pi.loc v) := by simp [AutomorphicTensorProduct.satI]
  rw [e3]
  exact smul_left_injective ℂ y0 (e1.symm.trans e2)

variable {B : Base} (D : Datum B)

theorem fin_V {lam : RegularWeightTuple D} {V : Type} [AddCommGroup V] [Module ℂ V] {σ : Representation ℂ (GL (Fin D.N) D.K) V}
    (h : ArtinGalois.RCt.IsWt (E := D.K) (N := D.N) (coefficientHighestWeight lam) σ) : Module.Finite ℂ V := by
  obtain ⟨δ, _, _, W, e, -, -⟩ := ArtinGaloisProofs.l1a.alg_of σ h
  exact Module.Finite.equiv e.symm

theorem cusp (h2 : CuspidalCohomologyHypothesesFlath) (lam : RegularWeightTuple D) {V : Type} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ (GL (Fin D.N) D.K) V) (hσ : ArtinGalois.RCt.IsWt (E := D.K) (N := D.N) (coefficientHighestWeight lam) σ)
    {U : Subgroup (FiniteAdelicGL₁₁ D)} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
    {S : Set (RamanujanSelberg.Pl D.K)} (hLev : Lev D U Uw S) (f : RamanujanSelberg.Form D.K) (hn : f.n = D.N) (hf : ArtinGalois.Aut.Sph f.φ)
    (A : RamanujanSelberg.Pl D.K → Multiset ℂ) (hA : ∀ w ∉ S, RamanujanSelberg.Sat w f.φ (A w)) (i : ℕ) (hGE : GeneralisedHeckeEigenspace₂ D U σ S A i ≠ ⊥) :
    ∃ Pi : AutomorphicRepresentationsGL.Cusp D.K (Fin D.N), Pi.Wt (coefficientHighestWeight lam) ∧ ∀ᶠ v in cofinite, AutomorphicTensorProduct.sat (Pi.loc v) = A v := by
  obtain ⟨⟨hmem, -⟩, hSf, hKO, hoc, wt0, hwt0⟩ := hLev
  let S0 : Finset (RamanujanSelberg.Pl D.K) := hSf.toFinset
  have hS0 : ∀ v, v ∉ S0 ↔ v ∉ S := fun v => by simp [S0]
  have hJ : ∀ v ∉ S0, Uw v = SymplecticTransfer.IntegralGLSubgroup v (Fin D.N) := fun v hv => (hKO v ((hS0 v).1 hv)).trans RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL
  have hU : ∀ g, g ∈ U ↔ g ∈ prodGL Uw := fun g => by
    rw [hmem, ArtinGaloisProofs.l1a.mem_prod]
    refine forall_congr' fun w => ⟨?_, fun h => ⟨_, h, rfl⟩⟩
    rintro ⟨h, hh, e⟩
    rwa [show localComponentGL w g = h from Units.ext e.symm]
  have hU' : U = prodGL Uw := SetLike.ext hU
  obtain ⟨m, hm, hle, hfin⟩ := ArtinGaloisProofs.l1a.exists_principal_sublevel Uw S0 hJ (fun w => (hoc w).1) (fun w => (hoc w).2)
  obtain ⟨a, ha⟩ := ArtinGaloisProofs.l1a.act_ex (N := D.N) m S0 hm
  let c : {v : RamanujanSelberg.Pl D.K // v ∉ S0} × Fin D.N → ℂ := fun p => ev D p.1.1 (p.2.val + 1) (A p.1.1)
  let θ : TS S0 D.N →ₐ[ℂ] ℂ := MvPolynomial.aeval c
  let s : RamanujanSelberg.Pl D.K → ℕ → TS S0 D.N := fun v j =>
    if h : v ∉ S0 ∧ 1 ≤ j ∧ j ≤ D.N then MvPolynomial.X (⟨v, h.1⟩, ⟨j - 1, by omega⟩) else 0
  have hs : ∀ v ∉ S0, ∀ j ∈ Finset.Icc 1 D.N, ArtinGalois.RCt.IsSphericalHeckeOperatorGL a v j (s v j) := fun v hv j hj => by
    obtain ⟨j1, j2⟩ := Finset.mem_Icc.1 hj
    have := ha (⟨v, hv⟩, ⟨j - 1, by omega⟩)
    simp only [Nat.sub_add_cancel j1] at this
    simp only [s, dif_pos (show v ∉ S0 ∧ 1 ≤ j ∧ j ≤ D.N from ⟨hv, j1, j2⟩)]
    exact this
  have hθs : (fun v j => θ (s v j)) = heckeEigensystemOfHom θ := by
    funext v j
    by_cases h : v ∉ S0 ∧ 1 ≤ j ∧ j ≤ D.N
    · simp only [s, AutomorphicCohomology.heckeEigensystemOfHom, dif_pos h]
    · simp only [s, AutomorphicCohomology.heckeEigensystemOfHom, dif_neg h, map_zero]
  have hN : 0 < D.N := by show 0 < B.p; exact B.fp.out.pos
  have hcard : ∀ w ∉ S, (A w).card = D.N := fun w hw => (hA w hw).1.trans hn
  have hsys : ∀ (Bi : AutomorphicTensorProduct.Isob D.K), AutomorphicTensorProduct.rank Bi = D.N →
      (∀ v ∉ S0, AutomorphicTensorProduct.SphI Bi v ∧ ∀ k ∈ Finset.Icc 1 D.N, heckeEigensystemOfHom θ v k = UnitaryTraceFormula.ev v D.N k (AutomorphicTensorProduct.satI Bi v)) →
      ∀ w ∉ S, AutomorphicTensorProduct.satI Bi w = A w := fun Bi hrk hB w hw => by
    obtain ⟨hsp, hev⟩ := hB w ((hS0 w).2 hw)
    refine ArtinGaloisProofs.l1a.eq_esymm ((ArtinGaloisProofs.l1a.card_satake_eq_rank Bi hsp).trans hrk) (hcard w hw) fun k hk => ?_
    have h1 := hev k hk
    obtain ⟨k1, k2⟩ := Finset.mem_Icc.1 hk
    rw [ArtinGaloisProofs.l1a.ev_eq, AutomorphicCohomology.heckeEigensystemOfHom, dif_pos ⟨(hS0 w).2 hw, k1, k2⟩] at h1
    simp only [θ, MvPolynomial.aeval_X, c, Nat.sub_add_cancel k1] at h1
    unfold ArtinGalois.CohomologicalHeckeSystems.ev at h1
    refine (mul_left_cancel₀ (pow_ne_zero _ ?_) h1).symm
    exact Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (SymplecticTransfer.residueCard_pos₃ w))
  obtain ⟨⟨⟨hA2o, -, -, hL1b, -⟩, -⟩, -⟩ := h2
  have hNI : ¬ ArtinGalois.RCt.IsIsobaricSystem D.N 2 S0 (fun v j => θ (s v j)) := by
    rw [hθs]
    rintro ⟨Bi, hr, hrk, -, hB⟩
    obtain ⟨Sb, hSb, hsat⟩ := exists_card_eq_and_satake_of_isobaric Bi
    refine hL1b D.K f Sb hf (fun j => ?_) (hSb.symm ▸ hr) ?_
    · refine (hSf.eventually_cofinite_notMem).mono fun v hv => ?_
      obtain ⟨b, hb, -⟩ := hsat v (hB v ((hS0 v).2 hv)).1
      exact ⟨b j, hb j⟩
    · obtain ⟨π, hu, hl⟩ := RamanujanSelberg.down D.K f
      refine (hSf.eventually_cofinite_notMem).mono fun w hw a' ha' => ?_
      have e1 := ((RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds D.K f.n f.φ π w hl).1 a' ha').2
      have e2 := ((RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds D.K f.n f.φ π w hl).1 _ (hA w hw)).2
      rw [← e1, e2, ← hsys Bi hrk hB w hw]
      exact hsat w (hB w ((hS0 w).2 hw)).1
  have hLK : (principalLevel₂ (E := D.K) D.N m).K ≤ U := hle.trans hU'.ge
  obtain ⟨E, hEi, hEc, hEφ⟩ := emb D σ U (principalLevel₂ D.N m) a rfl hLK (hU' ▸ hfin) i
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hGE
  let J : Ideal (TS S0 D.N) := Ideal.torsionOf (TS S0 D.N) _ (E x)
  have hX : ∀ p, MvPolynomial.X p - algebraMap ℂ (TS S0 D.N) (c p) ∈ J.radical := fun p => by
    have hv : p.1.1 ∉ S := (hS0 _).1 p.1.2
    let d := dbl ℂ (localToAdelicGL p.1.1) (SymplecticTransfer.IntegralGLSubgroup p.1.1 (Fin D.N)) (UnitaryTraceFormula.tk p.1.1 D.N (p.2.val + 1))
    have hd : d ∈ (ArithmeticGroupCohomology.Level.triv ℂ U).hecke := by
      rw [hU']; exact (ArtinGaloisProofs.l1a.place Uw p.1.1 (hJ _ p.1.2) _ (p.2.val + 1)).1
    let t0 : FiniteAdelicGL₁₁ D := localToAdelicGL p.1.1 (UnitaryTraceFormula.tk p.1.1 D.N (p.2.val + 1))
    have hsum : ∀ (f : LevelInvariantFunctions₂ D (R := ℂ) (M := V) U) g, ArithmeticGroupCohomology.transl V d f.1 g =
        ∑ᶠ h ∈ MulAction.orbit U (t0 : FiniteAdelicGL₁₁ D ⧸ U), f.1 (g * Quotient.out h) := fun f g =>
      ArtinGaloisProofs.l1a.sum_doubleCoset_eq_sum_orbit Uw p.1.1 (hJ _ p.1.2) _ (ArtinGaloisProofs.l1a.orb_fin _ _ (ArtinGaloisProofs.l1a.heckeElement_offDiag_eq_zero _ _)) U hU f.1 f.2 g
    have inv : ∀ f : LevelInvariantFunctions₂ D (R := ℂ) (M := V) U, ∀ u ∈ U, ∀ g, ArithmeticGroupCohomology.transl V d f.1 (g * u) = ArithmeticGroupCohomology.transl V d f.1 g := fun f u hu g => by
      have h1 : f.1 ∈ (ArithmeticGroupCohomology.Level.triv ℂ U).sub V := fun k g' => by simpa [ArithmeticGroupCohomology.Level.triv] using f.2 k.1 k.2 g'
      have h2 := (ArithmeticGroupCohomology.Level.triv ℂ U).transl_mem hd h1 ⟨u, hu⟩ g
      simpa [ArithmeticGroupCohomology.Level.triv] using h2
    let L0 : LevelInvariantFunctions₂ D (R := ℂ) (M := V) U →ₗ[ℂ] LevelInvariantFunctions₂ D (R := ℂ) (M := V) U :=
      ((ArithmeticGroupCohomology.transl V d).comp (LevelInvariantFunctions₂ D U).subtype).codRestrict _ fun f => inv f
    let φ : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ) := Rep.ofHom ⟨L0, fun γ => LinearMap.ext fun f => Subtype.ext (funext fun g => by
      show ArithmeticGroupCohomology.transl V d (fun y => σ γ (f.1 ((iK D γ)⁻¹ * y))) g = σ γ (ArithmeticGroupCohomology.transl V d f.1 ((iK D γ)⁻¹ * g))
      rw [ArtinGaloisProofs.l1a.transl_lin]
      congr 1
      exact ArithmeticGroupCohomology.transl_left V d f.1 _ g)⟩
    have hHk : IsDoubleCosetHeckeOperator₃ D U σ t0 φ := fun f g => hsum f g
    simp only [GeneralisedHeckeEigenspace₂, Submodule.mem_iInf] at hx
    have hxp := hx p.1.1 hv ⟨p.2.val + 1, by omega⟩ (SymplecticTransfer.unif p.1.1) (ArtinGaloisProofs.l1a.unif_isUniformizer D _) t0 (ArtinGaloisProofs.l1a.loc_is D _ _) φ hHk
    obtain ⟨n, hn⟩ := (Submodule.mem_iSup_of_directed _ (Monotone.directed_le fun a b hab y hy => by
      rw [LinearMap.mem_ker] at hy ⊢
      rw [← Nat.sub_add_cancel hab, pow_add, Module.End.mul_apply, hy, map_zero])).1 hxp
    refine ⟨n, ?_⟩
    have key : ∀ f g, (φ.hom f).1 g = ArithmeticGroupCohomology.transl V (a.op (MvPolynomial.X p)) f.1 g := fun f g => by
      have hf : f.1 ∈ (principalLevel₂ D.N m).sub V := fun k g' => by
        show f.1 (g' * k.1) = (1 : ℂ) • f.1 g'
        rw [one_smul]; exact f.2 k.1 (hLK k.2) g'
      exact (congrFun (ArithmeticGroupCohomology.Level.Act.congr V (ha p) hf) g).symm
    have step : ∀ y, E ((CohomologyEndomorphism₂ D U σ φ i - c p • 1) y) = (MvPolynomial.X p - algebraMap ℂ (TS S0 D.N) (c p)) • E y := fun y => by
      rw [LinearMap.sub_apply, LinearMap.smul_apply, map_sub, hEc, hEφ φ _ key, sub_smul]
      rfl
    have pw : ∀ k y, E (((CohomologyEndomorphism₂ D U σ φ i - c p • 1) ^ k) y) = (MvPolynomial.X p - algebraMap ℂ (TS S0 D.N) (c p)) ^ k • E y := by
      intro k
      induction k with
      | zero => intro y; simp
      | succ k ih => intro y; rw [pow_succ, pow_succ, Module.End.mul_apply, ih, step, mul_smul]
    refine (Ideal.mem_torsionOf_iff _ _).2 ?_
    rw [← pw]
    rw [show ((CohomologyEndomorphism₂ D U σ φ i - c p • 1) ^ n) x = 0 from hn, map_zero]
  have hker : RingHom.ker θ ≤ J.radical := ArtinGaloisProofs.l1a.ker_le c _ hX
  have hnd : ∀ t : TS S0 D.N, t • E x = 0 → θ t = 0 := fun t ht => by
    by_contra h0
    have hmax : (RingHom.ker θ).IsMaximal :=
      RingHom.ker_isMaximal_of_surjective θ fun z => ⟨algebraMap ℂ _ z, θ.commutes z⟩
    have top : J.radical = ⊤ := hmax.out.2 _ (lt_of_le_not_ge hker fun h =>
      h0 (RingHom.mem_ker.1 (h (Ideal.le_radical ((Ideal.mem_torsionOf_iff _ _).2 ht)))))
    rw [Ideal.radical_eq_top] at top
    have h1 : (1 : TS S0 D.N) ∈ J := by rw [top]; trivial
    exact hx0 (hEi (((one_smul _ _).symm.trans h1).trans (map_zero E).symm))
  have hKle : (principalLevel₂ (E := D.K) D.N m).K ≤ prodGL fun w => SymplecticTransfer.IntegralGLSubgroup w (Fin D.N) := fun g hg =>
    ArtinGaloisProofs.l1a.mem_prod.2 fun w => ((Subgroup.closure_le _).2 fun g hg => hg.1) (ArtinGaloisProofs.l1a.mem_prod.1 hg w)
  have hL := ArtinGaloisProofs.ParameterInduction.principalLevel_isLevel (E := D.K) (N := D.N) UnitaryTraceFormula.os0 hm
  have hLev' : IntegralDuality.IsGeneralLinearLevel (principalLevel₂ (E := D.K) D.N m).K := by
    obtain ⟨J0, hJ0, e, -⟩ := hL.prod
    exact ⟨hKle, J0, hJ0, e.ge⟩
  have hTF : HasTorsionFreeLocalFactor U := ⟨wt0, fun u hu k hk e => by
    obtain ⟨h, hh, he⟩ := (hmem u).1 hu wt0
    rw [show atW D wt0 u = h from Units.ext he.symm] at e ⊢
    exact hwt0 h hh k hk e⟩
  have hyp226 : ArithmeticGroupCohomology.IsTorsionFreeLevel (ArithmeticGroupCohomology.rationalToAdelicGL₅ D.K D.N) (principalLevel₂ (E := D.K) D.N m).K := fun g γ hg hfn =>
    ArtinGaloisProofs.ArithmeticGroupFiniteComplex.neat_of_hasTorsionFreeLocalFactor D U hTF g γ (hLK hg) hfn
  obtain ⟨geo⟩ : Nonempty _ := ⟨ArtinGaloisProofs.ArithmeticGroupFiniteComplex.geoGL' D.K D.N _ hN hLev' hyp226⟩
  haveI := fin_V D hσ
  let M0 := AutomorphicCohomology.coefficientCohomology a σ (ArithmeticGroupCohomology.rationalToAdelicGL₅ D.K D.N) i
  let W0 : Submodule (TS S0 D.N) M0 := Submodule.span _ {E x}
  letI : Module ℂ M0 := Module.compHom M0 (algebraMap ℂ (TS S0 D.N))
  haveI : IsScalarTower ℂ (TS S0 D.N) M0 := ⟨fun s t y => by
    show (s • t) • y = algebraMap ℂ (TS S0 D.N) s • t • y
    rw [Algebra.smul_def, mul_smul]⟩
  haveI : Module.Finite ℂ M0 := ((IntegralDuality.finTop_holds ℂ _ _ _ _ _ _ a σ _ _ _ geo rfl i).2.2
    (IntegralDuality.cohV.2 ℂ) inferInstance inferInstance).1
  haveI : FiniteDimensional ℂ W0 :=
    FiniteDimensional.of_injective (W0.subtype.restrictScalars ℂ) Subtype.val_injective
  have hW0 : ¬ ArithmeticGroupCohomology.LocalisationVanishes (RingHom.ker θ) W0 := by
    rintro ⟨t, ht, hk⟩
    exact ht (RingHom.mem_ker.2 (hnd t (congrArg Subtype.val (hk ⟨E x, Submodule.mem_span_singleton_self _⟩))))
  obtain ⟨⟨y, hy⟩, hy0, hye⟩ := AutomorphicCohomology.FiniteModuleEigenvector.eig θ hW0
  have hye' : ∀ t, t • y = algebraMap ℂ (TS S0 D.N) (θ t) • y := fun t => congrArg Subtype.val (hye t)
  obtain ⟨-, Pi, hW, hloc⟩ := hA2o D.K D.N (coefficientHighestWeight lam) V σ (principalLevel₂ D.N m) S0 (TS S0 D.N) a hN hσ hL θ s i y hs
    (fun e => hy0 (Subtype.ext e)) hye' hNI
  refine ⟨Pi, hW, ?_⟩
  have hB := loc_sat hN a θ s hL hs hW hloc
  simp only [fun v j => congrFun (congrFun hθs v) j] at hB
  refine (hSf.eventually_cofinite_notMem).mono fun v hv => ?_
  have := hsys {AutomorphicTensorProduct.cf Pi hN} (by simp [AutomorphicTensorProduct.rank]) hB v hv
  simpa [AutomorphicTensorProduct.satI] using this
end ArtinGaloisProofs.WeightConventionPairing
