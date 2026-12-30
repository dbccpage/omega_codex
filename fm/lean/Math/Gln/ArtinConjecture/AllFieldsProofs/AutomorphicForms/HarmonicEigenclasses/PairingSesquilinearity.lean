import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.HarmonicEigenclasses.CompactRepresentatives
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicPairing.CompactSupport
import Gln.Functoriality.SmallRank.Lattices.AdelicLatticeDegree.DegreeFunction
set_option autoImplicit false
open NumberField IsDedekindDomain Filter MeasureTheory
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.effective_pair_entry_bound_of_trace_le
open ArtinGaloisProofs.effective_pair_entry_bound_of_trace_le
open ArtinGalois.HarmonicCochainModel ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
section gen
set_option linter.unusedSectionVars false
variable {G Gf ι δ : Type} [Group G] [Group Gf] [TopologicalSpace G] [TopologicalSpace Gf]
theorem cpt_comb {Γ : Subgroup (G × Gf)} {a b : AutomorphicCohomology.Frm G Gf ι δ} (t : ℂ) (ha : AutomorphicCohomology.HasCompactSupportModLattice Γ a) (hb : AutomorphicCohomology.HasCompactSupportModLattice Γ b) :
    AutomorphicCohomology.HasCompactSupportModLattice Γ (t • a + b) := by
  obtain ⟨Q, hQ, sQ⟩ := ha
  obtain ⟨Q', hQ', sQ'⟩ := hb
  refine ⟨Q ∪ Q', hQ.union hQ', fun x hx => ?_⟩
  by_cases z : a x = 0
  · have : b x ≠ 0 := fun z' => hx (by simp [z, z'])
    obtain ⟨γ, hγ, q, hq, e⟩ := sQ' x this
    exact ⟨γ, hγ, q, Or.inr hq, e⟩
  · obtain ⟨γ, hγ, q, hq, e⟩ := sQ x z
    exact ⟨γ, hγ, q, Or.inl hq, e⟩
theorem phiModuleDegree_comb {a b : AutomorphicCohomology.Frm G Gf ι δ} {k : ℕ} (t : ℂ) (ha : AutomorphicCohomology.HasFormDegree k a) (hb : AutomorphicCohomology.HasFormDegree k b) : AutomorphicCohomology.HasFormDegree k (t • a + b) :=
  fun x p hp => by simp [ha x p hp, hb x p hp]
end gen
set_option maxHeartbeats 800000 in
theorem harmonic_pairing_sesquilinear_definite : CuspidalCohomologyHypothesesFlath → ∀ (Q : ThetaMeasures.NumberFieldWithRank) [IsTotallyComplex Q.K] Uw S A (M : ThetaMeasures.Z.WeightModel Q Uw S A) (i : ℕ) (cl : ThetaMeasures.Z.WeightModelForms M → AutomorphicCohomology.latticeCoefficientCohomology M.u.w M.u.Γ M.a' i)
  (hr : M.u.M.Y →ₗ[ℂ] ThetaMeasures.Z.WeightModelForms M), AutomorphicCohomology.ClMap M.u.w M.u.Γ M.a' i cl → AutomorphicCohomology.HarmonicRepresentatives M.u.w M.u.d.g M.u.i hr →
  (∀ c c' c'' (s : ℂ), ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.IsCompactClosedForm M i c → ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.IsCompactClosedForm M i c' → ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.IsCompactClosedForm M i c'' → cl c'' = algebraMap ℂ M.T s • cl c + cl c' → ∀ y ∈ ThetaMeasures.Z.X3L M i,
    AutomorphicCohomology.formInnerProduct M.u.d.g c'' (hr y) = s * AutomorphicCohomology.formInnerProduct M.u.d.g c (hr y) + AutomorphicCohomology.formInnerProduct M.u.d.g c' (hr y)) ∧
  (∀ c, ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.IsCompactClosedForm M i c → ∀ y ∈ ThetaMeasures.Z.X3L M i, cl c = cl (hr y) → ∀ y' ∈ ThetaMeasures.Z.X3L M i,
    AutomorphicCohomology.formInnerProduct M.u.d.g c (hr y') = AutomorphicCohomology.formInnerProduct M.u.d.g (hr y) (hr y')) ∧
  (∀ c, ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.IsCompactClosedForm M i c → ∀ y ∈ ThetaMeasures.Z.X3L M i, ∀ y' ∈ ThetaMeasures.Z.X3L M i, ∀ s : ℂ,
    AutomorphicCohomology.formInnerProduct M.u.d.g c (hr (s • y + y')) = (starRingEnd ℂ) s * AutomorphicCohomology.formInnerProduct M.u.d.g c (hr y) + AutomorphicCohomology.formInnerProduct M.u.d.g c (hr y')) ∧
  ∀ y ∈ ThetaMeasures.Z.X3L M i, AutomorphicCohomology.formInnerProduct M.u.d.g (hr y) (hr y) = 0 → y = 0 := by
  intro hIn Q _ Uw S A M i cl hr hcl hhr
  obtain ⟨⟨⟨-, -, -, -, -, hCohN, -⟩, -, hCusp, -⟩, -⟩ := hIn
  obtain ⟨hEP, hFl, hCalc, hFlow, hSmoo, hCut, hDec, hDual, hHR, hHo⟩ := id AutomorphicCohomology.deRhamInputs_holds
  obtain ⟨oL, cL, kL, -⟩ := hCohN AutomorphicCohomology.cohIso_holds AutomorphicCohomology.zSplit_holds AutomorphicCohomology.twChar_holds Q.K M.n M.l M.u M.L M.S0 M.hLev
  obtain ⟨C, F, hCu⟩ := hCusp AutomorphicCohomology.graysonHeightProperties_holds TwistedTraceFormula.C.deg1 TwistedTraceFormula.C.deg2 Q.K M.n M.u.d M.u.lie
  obtain ⟨h, hH, hbd, -, -, -, hIso, -, -⟩ := hHR hEP hCalc hSmoo _ _ _ _ _ _ (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ Q.K M.n) M.u.w M.u.groupStructure₃
    M.u.d.g M.u.M M.u.i M.u.symmetricSpaceStructure M.u.harm
  have hEq : hr = h := LinearMap.ext fun y => funext fun x => funext fun p =>
    congrFun (LocallySymmetricDeRham.ConjugateHodgeStar.repr_uniq M.u.d.g (hhr.rep y p) (hH.rep y p)) x
  subst hEq
  have hX : ∀ y ∈ ThetaMeasures.Z.X3L M i, LocallySymmetricDeRham.IsIsotypicVector (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L) M.u.M y ∧ AutomorphicCohomology.HasFormDegree i (hr y) := fun y hy => by
    simp only [ThetaMeasures.Z.X3L, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, Submodule.mem_comap,
      Submodule.mem_pi] at hy
    refine ⟨fun k => ?_, fun x p hp => ?_⟩
    · have e := hy.2 k
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at e
      exact e
    · have e2 : M.u.i y p = 0 := hy.1.2 p hp
      have r : LocallySymmetricDeRham.Repr M.u.d.g (M.u.i y p) fun _ => 0 := ⟨0, by rw [e2, map_zero], fun _ => rfl⟩
      exact congrFun (LocallySymmetricDeRham.ConjugateHodgeStar.repr_uniq M.u.d.g (hhr.rep y p) r) x
  have hF : ∀ y ∈ ThetaMeasures.Z.X3L M i, AutomorphicCohomology.Form M.u.w M.u.Γ (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L) (hr y) := fun y hy => (hIso _ y).1 (hX y hy).1
  have CA := hCalc _ _ _ _ _ _ (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ Q.K M.n) M.u.w M.u.groupStructure₃ M.u.Γ (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L)
  have ct : ∀ {c : ThetaMeasures.Z.WeightModelForms M}, AutomorphicCohomology.Form M.u.w M.u.Γ (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L) c → Continuous c := fun hc =>
    AutomorphicCohomology.FormInnerProductVanishing.cont_form hCalc M.u.groupStructure₃ oL hc
  have pc : ∀ {a b : ThetaMeasures.Z.WeightModelForms M}, AutomorphicCohomology.Form M.u.w M.u.Γ (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L) a → AutomorphicCohomology.Form M.u.w M.u.Γ (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L) b →
      AutomorphicCohomology.HasCompactSupportModLattice M.u.Γ a ∨ AutomorphicCohomology.HasCompactSupportModLattice M.u.Γ b → AutomorphicCohomology.FormInnerProductVanishing.HasBoundedPointwisePairing M.u.d.g a b := fun ha hb hab =>
    AutomorphicCohomology.FormInnerProductVanishing.pi2_cpt (ct ha) (ct hb) ha.1.inv hb.1.inv hab
  have KEY : ∀ y ∈ ThetaMeasures.Z.X3L M i, ∀ e : ThetaMeasures.Z.WeightModelForms M, AutomorphicCohomology.Form M.u.w M.u.Γ (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L) e → AutomorphicCohomology.HasCompactSupportModLattice M.u.Γ e →
      AutomorphicCohomology.IsExactForm M.u.w M.u.Γ (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L) e → AutomorphicCohomology.formInnerProduct M.u.d.g e (hr y) = 0 := fun y hy e fe ce xe =>
    key M.u.groupStructure₃ M.u.symmetricSpaceStructure M.u.harm hhr C hCu.dec oL kL (hF y hy) (hX y hy).2 fe ce xe
  refine ⟨fun c c' c'' s hc hc' hc'' e y hy => ?_, fun c hc y hy e y' hy' => ?_, fun c hc y hy y' hy' s => ?_,
    fun y hy h0 => ?_⟩
  · have l1 := CA.1 c c' s hc.1 hc'.1
    have fcs := l1.1
    have dcs : AutomorphicCohomology.HasFormDegree i (s • c + c') := phiModuleDegree_comb s hc.2.1 hc'.2.1
    have ecs : AutomorphicCohomology.dExt M.u.w (s • c + c') = 0 := by rw [l1.2.1, hc.2.2.1, hc'.2.2.1]; simp
    have ccs : AutomorphicCohomology.HasCompactSupportModLattice M.u.Γ (s • c + c') := cpt_comb s hc.2.2.2 hc'.2.2.2
    have e1 := hcl.lin c c' s hc.1 hc.2.1 hc.2.2.1 hc'.1 hc'.2.1 hc'.2.2.1
    have l2 := CA.1 _ c'' (-1) fcs hc''.1
    have d2 : AutomorphicCohomology.HasFormDegree i ((-1 : ℂ) • (s • c + c') + c'') := phiModuleDegree_comb _ dcs hc''.2.1
    have e2 : AutomorphicCohomology.dExt M.u.w ((-1 : ℂ) • (s • c + c') + c'') = 0 := by rw [l2.2.1, ecs, hc''.2.2.1]; simp
    have z : cl ((-1 : ℂ) • (s • c + c') + c'') = 0 := by
      rw [hcl.lin _ _ (-1) fcs dcs ecs hc''.1 hc''.2.1 hc''.2.2.1, e1, e, map_neg, map_one, neg_one_smul, neg_add_cancel]
    have x := (hcl.ker _ l2.1 d2 e2).1 z
    have k0 := KEY y hy _ l2.1 (cpt_comb _ ccs hc''.2.2.2) x
    rw [AutomorphicCohomology.FormInnerProductVanishing.formInnerProduct_smul_add_left_of_pointwisePairing _ (pc fcs (hF y hy) (Or.inl ccs)) (pc hc''.1 (hF y hy) (Or.inl hc''.2.2.2)),
      AutomorphicCohomology.FormInnerProductVanishing.formInnerProduct_smul_add_left_of_pointwisePairing _ (pc hc.1 (hF y hy) (Or.inl hc.2.2.2)) (pc hc'.1 (hF y hy) (Or.inl hc'.2.2.2))] at k0
    linear_combination k0
  · obtain ⟨β₀, fb, db, cb, clb, ⟨η2, fη2, eη2⟩, hip⟩ :=
      harm_cpt M.u.groupStructure₃ M.u.symmetricSpaceStructure M.u.harm hhr C hCu.dec oL kL (hF y hy) (hX y hy).2
    have hd : AutomorphicCohomology.dExt M.u.w (hr y) = 0 := (hhr.cl y).1
    have l1 := CA.1 (hr y) c (-1) (hF y hy) hc.1
    have d1 : AutomorphicCohomology.HasFormDegree i ((-1 : ℂ) • hr y + c) := phiModuleDegree_comb _ (hX y hy).2 hc.2.1
    have e1 : AutomorphicCohomology.dExt M.u.w ((-1 : ℂ) • hr y + c) = 0 := by rw [l1.2.1, hd, hc.2.2.1]; simp
    have z : cl ((-1 : ℂ) • hr y + c) = 0 := by
      rw [hcl.lin _ _ (-1) (hF y hy) (hX y hy).2 hd hc.1 hc.2.1 hc.2.2.1, e, map_neg, map_one, neg_one_smul, neg_add_cancel]
    obtain ⟨η1, fη1, eη1⟩ := (hcl.ker _ l1.1 d1 e1).1 z
    have l3 := CA.1 η1 η2 1 fη1 fη2
    have l4 := CA.1 β₀ c (-1) fb hc.1
    have xe : AutomorphicCohomology.IsExactForm M.u.w M.u.Γ (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L) ((-1 : ℂ) • β₀ + c) := by
      refine ⟨(1 : ℂ) • η1 + η2, l3.1, ?_⟩
      rw [l3.2.1, eη1, eη2]
      funext x p
      simp
      ring
    have k0 := KEY y' hy' _ l4.1 (cpt_comb _ cb hc.2.2.2) xe
    rw [AutomorphicCohomology.FormInnerProductVanishing.formInnerProduct_smul_add_left_of_pointwisePairing _ (pc fb (hF y' hy') (Or.inl cb)) (pc hc.1 (hF y' hy') (Or.inl hc.2.2.2))] at k0
    rw [hip y' (hF y' hy')]
    linear_combination k0
  · have p1 := pc (hF y hy) hc.1 (Or.inr hc.2.2.2)
    have p2 := pc (hF y' hy') hc.1 (Or.inr hc.2.2.2)
    rw [map_add, map_smul, AutomorphicCohomology.FormInnerProductVanishing.formInnerProduct_swap_eq_conj (s • hr y + hr y') c, AutomorphicCohomology.FormInnerProductVanishing.formInnerProduct_smul_add_left_of_pointwisePairing s p1 p2, map_add, map_mul,
      AutomorphicCohomology.FormInnerProductVanishing.formInnerProduct_swap_eq_conj c (hr y), AutomorphicCohomology.FormInnerProductVanishing.formInnerProduct_swap_eq_conj c (hr y')]
    simp
  · have := M.u.d.g.hG
    have fy := hF y hy
    have sq : AutomorphicCohomology.SqI M.u.d.g (hr y) := by
      have : IsFiniteMeasure (M.u.d.g.μ.restrict M.u.d.g.D) := ⟨by simpa using M.u.d.g.vol⟩
      obtain ⟨Bd, hB⟩ := (hbd y).1
      exact MemLp.of_bound ((ct fy).comp M.u.d.g.e.continuous).aestronglyMeasurable Bd (.of_forall fun x => hB _)
    have z := (CA.2.2.2.2 M.u.d.g rfl oL).2 (hr y) (AutomorphicCohomology.FormInnerProductVanishing.form_implies_isContinuousEquivariantForm fy) sq h0
    exact hhr.inj (by rw [z, map_zero])
end ArtinGaloisProofs.BettiCohomology.HarmonicClassRepresentation.effective_pair_entry_bound_of_trace_le
