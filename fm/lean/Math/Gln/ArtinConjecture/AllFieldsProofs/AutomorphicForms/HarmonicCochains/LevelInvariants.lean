import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.HarmonicCochains.IntertwinerStatement
import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.HarmonicCochains.Expansion
import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.HarmonicCochains.GelfandScalarAction
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.FlathDecomposition.LocalComponents
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.SubspaceProjections
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
import Gln.Functoriality.SmallRank.TraceFormula.OrbitalIntegrals.TransferInvariance
import Gln.Functoriality.SmallRank.GroupTheory.ArithmeticGroups.ReductionTheoryPGL2
set_option autoImplicit false
open scoped NumberField Matrix Topology Classical Kronecker Matrix.Norms.Operator InnerProductSpace
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL)
open AutomorphicCohomology (GfN eN pulledBackGeneralLinearLevel coefficientCohomology latticeCoefficientCohomology)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFieldsLemmas.JO3_d11_ClassLine
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange ThetaMeasures
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI

variable (E : CharactersWithLocalConditions.Fld) [NumberField E] (n : ℕ)

def jG (w : Pl E) : GL (Fin (n + 1)) (Fv E w) →* GfN E n :=
  (UnitaryTraceFormula.e0 E (n + 1)).toMulEquiv.symm.toMonoidHom.comp (localToAdelicGL w)

abbrev LocalCongruenceLevel (m : Pl E → ℕ) (w : Pl E) : Subgroup (GL (Fin (n + 1)) (Fv E w)) := UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (n + 1) (m w)

abbrev FiniteAdelicLevel (m : Pl E → ℕ) : Subgroup (GfN E n) := (pulledBackGeneralLinearLevel (principalCongruenceLevel₄ E (n + 1) m)).K

variable {E n}

theorem eN_localEmbedding (w : Pl E) (a : GL (Fin (n + 1)) (Fv E w)) : eN E n (jG E n w a) = localToAdelicGL w a :=
  (UnitaryTraceFormula.e0 E (n + 1)).toMulEquiv.apply_symm_apply _

theorem mem_finiteAdelicLevel (m : Pl E → ℕ) (k : GfN E n) : k ∈ FiniteAdelicLevel E n m ↔ ∀ w, ArithmeticGroupCohomology.localComponentGL w (eN E n k) ∈ LocalCongruenceLevel E n m w := by
  have : FiniteAdelicLevel E n m = (ArithmeticGroupCohomology.prodGL fun w => UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (n + 1) (m w)).comap (eN E n) := rfl
  rw [this, Subgroup.mem_comap, ArtinGaloisProofs.l1a.mem_prod]

theorem localLevel_isOpen_isCompact_le (m : Pl E → ℕ) (w : Pl E) : IsOpen (LocalCongruenceLevel E n m w : Set (GL (Fin (n + 1)) (Fv E w))) ∧
    IsCompact (LocalCongruenceLevel E n m w : Set (GL (Fin (n + 1)) (Fv E w))) ∧ LocalCongruenceLevel E n m w ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1)) := by
  have ho : IsOpen (LocalCongruenceLevel E n m w : Set (GL (Fin (n + 1)) (Fv E w))) := by
    rw [LocalCongruenceLevel, UnitaryTraceFormula.UltrametricIntegralMatrices.Km_eq_principalCongruenceSubgroupGL]; exact SymplecticTransfer.principalCongruenceSubgroupGL_open _
  have hle : LocalCongruenceLevel E n m w ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1)) := by
    rw [LocalCongruenceLevel, UnitaryTraceFormula.UltrametricIntegralMatrices.Km_eq_principalCongruenceSubgroupGL]; exact SymplecticTransfer.principalCongruenceSubgroupGL_le₄ _
  exact ⟨ho, SymplecticTransfer.integralGLSubgroup_compact.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ ho) hle, hle⟩

theorem localLevel_eq_integral_of_eq_zero {m : Pl E → ℕ} {w : Pl E} (h : m w = 0) : LocalCongruenceLevel E n m w = SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1)) := by
  rw [LocalCongruenceLevel, h, UnitaryTraceFormula.UltrametricIntegralMatrices.Km_eq_principalCongruenceSubgroupGL, SymplecticTransfer.principalCongruenceSubgroupGL_zero]

theorem isOpen_finiteAdelicLevel {m : Pl E → ℕ} (hm : {w | m w ≠ 0}.Finite) : IsOpen (FiniteAdelicLevel E n m : Set (GfN E n)) := by
  have : IsOpen (ArithmeticGroupCohomology.prodGL (fun w => LocalCongruenceLevel E n m w) : Set (GLa E (n + 1))) :=
    ModularityOverCMFields.PGLTwoReductionCM.prodGL_open ⟨fun w => ⟨(localLevel_isOpen_isCompact_le m w).1, (localLevel_isOpen_isCompact_le m w).2.2⟩, hm.subset fun w hw h0 => hw (localLevel_eq_integral_of_eq_zero h0)⟩
  exact this.preimage (UnitaryTraceFormula.e0 E (n + 1)).continuous

theorem localEmbedding_mem_level (m : Pl E → ℕ) (w : Pl E) (u : GL (Fin (n + 1)) (Fv E w)) (hu : u ∈ LocalCongruenceLevel E n m w) :
    jG E n w u ∈ FiniteAdelicLevel E n m := by
  refine (mem_finiteAdelicLevel m _).2 fun w' => ?_
  rw [eN_localEmbedding]
  by_cases h : w' = w
  · subst h; rwa [AutomorphicCohomology.DoubleCosetOrbitIsotypic.cmp_loc]
  · rw [AutomorphicCohomology.DoubleCosetOrbitIsotypic.cmp_loc_ne h]; exact one_mem _

theorem localEmbedding_commute (w w' : Pl E) (hne : w ≠ w') (a : GL (Fin (n + 1)) (Fv E w)) (b : GL (Fin (n + 1)) (Fv E w')) :
    Commute (jG E n w a) (jG E n w' b) :=
  (ArtinGaloisProofs.l1a.loc_comm (Ne.symm hne) a b).map (UnitaryTraceFormula.e0 E (n + 1)).toMulEquiv.symm.toMonoidHom

theorem localLevel_orbit_finite (m : Pl E → ℕ) (w : Pl E) (t : GL (Fin (n + 1)) (Fv E w)) :
    (MulAction.orbit (LocalCongruenceLevel E n m w) (t : _ ⧸ LocalCongruenceLevel E n m w)).Finite :=
  ArtinGaloisProofs.GlobalHeckeOperator.orbit_finite_loc _ (localLevel_isOpen_isCompact_le m w).1 (localLevel_isOpen_isCompact_le m w).2.1 t

theorem exists_localEmbedding_factor (m : Pl E → ℕ) (k : GfN E n) (hk : k ∈ FiniteAdelicLevel E n m) (w : Pl E) :
    ∃ u ∈ LocalCongruenceLevel E n m w, k * (jG E n w u)⁻¹ ∈ FiniteAdelicLevel E n m ∧ ∀ h, Commute (k * (jG E n w u)⁻¹) (jG E n w h) := by
  have hkp := ArtinGaloisProofs.l1a.mem_prod.2 ((mem_finiteAdelicLevel m k).1 hk)
  obtain ⟨kw, hkw, hc⟩ := ArtinGaloisProofs.l1a.fac (J := fun w => LocalCongruenceLevel E n m w) w _ hkp
  have hkwU : kw ∈ LocalCongruenceLevel E n m w := by
    have := ArtinGaloisProofs.l1a.mem_prod.1 hkw w
    rwa [AutomorphicCohomology.DoubleCosetOrbitIsotypic.cmp_loc] at this
  have e1 : k * (jG E n w kw)⁻¹ = (UnitaryTraceFormula.e0 E (n + 1)).toMulEquiv.symm (eN E n k * (localToAdelicGL w kw)⁻¹) := by
    rw [map_mul, map_inv]
    congr 1
    exact ((UnitaryTraceFormula.e0 E (n + 1)).toMulEquiv.symm_apply_apply k).symm
  refine ⟨kw, hkwU, ?_, fun h => ?_⟩
  · refine (mem_finiteAdelicLevel m _).2 fun w' => ?_
    rw [map_mul, map_inv, eN_localEmbedding]
    exact ArtinGaloisProofs.l1a.mem_prod.1 (mul_mem hkp (inv_mem hkw)) w'
  · rw [e1]
    exact (hc h).map (UnitaryTraceFormula.e0 E (n + 1)).toMulEquiv.symm.toMonoidHom

theorem exists_local_product_mul_level {m : Pl E → ℕ} (hm : {w | m w ≠ 0}.Finite) (g : GfN E n) :
    ∃ l : List (Σ w : Pl E, GL (Fin (n + 1)) (Fv E w)),
      l.Pairwise (fun p q => p.1 ≠ q.1) ∧ ∃ k ∈ FiniteAdelicLevel E n m, g = ArtinGaloisProofs.HeckeLocalProducts.prodL (jG E n) l * k := by
  have hT : {w | ArithmeticGroupCohomology.localComponentGL w (eN E n g) ∉ LocalCongruenceLevel E n m w}.Finite := by
    apply (hm.union (Filter.eventually_cofinite.1 (ArtinGaloisProofs.HeckeLocalProducts.eventually_cmpGL_mem_KO (eN E n g)))).subset
    intro w hw
    by_contra hc
    simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_not] at hc
    apply hw
    show _ ∈ LocalCongruenceLevel E n m w
    rw [localLevel_eq_integral_of_eq_zero hc.1, ← RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]
    exact hc.2
  let ws := hT.toFinset.toList
  let l : List (Σ w : Pl E, GL (Fin (n + 1)) (Fv E w)) := ws.map fun w => ⟨w, ArithmeticGroupCohomology.localComponentGL w (eN E n g)⟩
  have hp : eN E n (ArtinGaloisProofs.HeckeLocalProducts.prodL (jG E n) l) = (ws.map fun w => localToAdelicGL w (ArithmeticGroupCohomology.localComponentGL w (eN E n g))).prod := by
    unfold ArtinGaloisProofs.HeckeLocalProducts.prodL
    rw [List.map_map, map_list_prod, List.map_map]
    congr 1
    exact List.map_congr_left fun w _ => eN_localEmbedding w _
  refine ⟨l, List.pairwise_map.2 (Finset.nodup_toList _), (ArtinGaloisProofs.HeckeLocalProducts.prodL (jG E n) l)⁻¹ * g, ?_, by group⟩
  refine (mem_finiteAdelicLevel m _).2 fun u => ?_
  rw [map_mul, map_inv, map_mul, map_inv, hp,
    ArtinGaloisProofs.HeckeLocalProducts.cmp_prod (fun w => ArithmeticGroupCohomology.localComponentGL w (eN E n g)) u _ (Finset.nodup_toList _)]
  by_cases hu' : u ∈ ws
  · rw [if_pos hu', inv_mul_cancel]
    exact one_mem _
  · rw [if_neg hu', inv_one, one_mul]
    have : u ∉ hT.toFinset := fun h => hu' (Finset.mem_toList.2 h)
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at this
    exact this

variable [IsTotallyComplex E] [SimpleTraceFormula.LG (ArtinGalois.ArchimedeanStandardDatum.GiN E n)] [SimpleTraceFormula.LG (GfN E n)] {l : ArtinGalois.RCt.WeightWithModels E (n + 1)}

set_option maxHeartbeats 800000 in
theorem mk_dat (u : ArtinGalois.ArchimedeanStandardDatum.GeneralLinearDatum₂ l) {m : Pl E → ℕ} (hm : {w | m w ≠ 0}.Finite) (P Q : Submodule ℂ u.d.g.π.E)
    (PK : ∀ v ∈ P, ∀ k ∈ FiniteAdelicLevel E n m, finiteAdelicAutomorphicRep u k v = v) (PQ : P ≤ Q)
    (QP : ∀ v ∈ Q, (∀ k ∈ FiniteAdelicLevel E n m, finiteAdelicAutomorphicRep u k v = v) → v ∈ P) (Qs : ∀ g, ∀ v ∈ Q, finiteAdelicAutomorphicRep u g v ∈ Q)
    (irr : ∀ W ≤ Q, (∀ g, ∀ v ∈ W, finiteAdelicAutomorphicRep u g v ∈ W) → W = ⊥ ∨ W = Q) :
    Dat (finiteAdelicAutomorphicRep u) (jG E n) (LocalCongruenceLevel E n m) (FiniteAdelicLevel E n m) P Q := by
  refine Dat.mk ?_ PK PQ QP Qs irr ?_ ?_ ?_ ?_ ?_
  · exact fun g a b => LinearIsometryEquiv.inner_map_map (u.d.g.π.ρ (u.d.g.j2 g)) a b
  · exact localEmbedding_mem_level m
  · exact localEmbedding_commute
  · exact localLevel_orbit_finite m
  · exact exists_localEmbedding_factor m
  · exact exists_local_product_mul_level hm

set_option maxHeartbeats 800000 in
theorem exists_dat (u : ArtinGalois.ArchimedeanStandardDatum.GeneralLinearDatum₂ l) {Zs : Submodule ℂ u.d.g.π.E} (hZ : u.d.g.π.IrrSub Zs)
    {X : SymplecticTransfer.URep (ArtinGalois.ArchimedeanStandardDatum.GiN E n)} (o : IsArchComponent u.d.g X Zs) {m : Pl E → ℕ} (hm : {w | m w ≠ 0}.Finite) :
    ∃ (u₀ : X.E) (P Q : Submodule ℂ u.d.g.π.E), FiniteDimensional ℂ P ∧ Q ≤ Zs ∧
      Dat (finiteAdelicAutomorphicRep u) (jG E n) (LocalCongruenceLevel E n m) (FiniteAdelicLevel E n m) P Q ∧
      ∀ T ∈ BoundedIntertwiners X u.d.g.π u.d.g.j1, (∀ z, T z ∈ Zs) → (∀ z, ∀ k ∈ FiniteAdelicLevel E n m, finiteAdelicAutomorphicRep u k (T z) = T z) →
        T u₀ ∈ P ∧ (T u₀ = 0 → T = 0) := by
  have hp := UnitaryBaseChange.FlathDecompositionLemmas.pk' u.d.g u.groupStructure₃ hZ o
  have P := hp.choose_spec
  have := X.nontriv
  let u₀ : X.E := (exists_ne (0 : X.E)).choose
  have h0 : u₀ ≠ 0 := (exists_ne (0 : X.E)).choose_spec
  let ev := ArtinAllFieldsLemmas.JO3_d11_ClassExp.expansionLiftEvalAt (j1 := u.d.g.j1) (j2 := u.d.g.j2) hZ u₀
  let R := UnitaryMultiplicityRepresentation (UnitaryBaseChange.FlathDecompositionLemmas.fl u.d.g u.groupStructure₃).toGen2 X (ur hZ.irreducibleSubrep)
  have hR : ∀ h T, ev (R h T) = finiteAdelicAutomorphicRep u h (ev T) := fun h T => rfl
  have inj : Function.Injective ev := (injective_iff_map_eq_zero _).2 fun T hT => by
    by_contra hne
    exact h0 (UnitaryBaseChange.FlathDecompositionLemmas.eq_zero_of_lf_eq_zero hZ P hne hT)
  let fixK : Submodule ℂ u.d.g.π.E := ⨅ k : FiniteAdelicLevel E n m, LinearMap.ker (finiteAdelicAutomorphicRep u k.1 - LinearMap.id)
  have hfix : ∀ v, v ∈ fixK ↔ ∀ k ∈ FiniteAdelicLevel E n m, finiteAdelicAutomorphicRep u k v = v := fun v => by
    simp only [fixK, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero,
      Subtype.forall]
  let Q := LinearMap.range ev
  have hQZ : Q ≤ Zs := by
    rintro _ ⟨T, rfl⟩; exact UnitaryBaseChange.FlathDecompositionLemmas.lift_apply_mem hZ T u₀
  refine ⟨u₀, Q ⊓ fixK, Q, ?_, hQZ, ?_, fun T hT TZ TK => ?_⟩
  · obtain ⟨W, fd, hW⟩ := P.adm.2 (FiniteAdelicLevel E n m) (isOpen_finiteAdelicLevel hm)
    refine Submodule.finiteDimensional_of_le (S₂ := W.map ev) ?_
    rintro _ ⟨⟨T, rfl⟩, hv⟩
    exact Submodule.mem_map_of_mem (hW T fun k hk => inj ((hR k T).trans ((hfix (ev T)).1 hv k hk)))
  · refine mk_dat u hm _ _ (fun v hv => (hfix v).1 hv.2) inf_le_left (fun v hv h => ⟨hv, (hfix v).2 h⟩)
      (fun g v hv => by obtain ⟨T, rfl⟩ := hv; exact ⟨R g T, hR g T⟩) (fun W hW hs => ?_)
    rcases P.irr.2 (W.comap ev) (fun g T hT => by
      show ev (R g T) ∈ W
      rw [hR]; exact hs g _ hT) with h | h
    · refine Or.inl ((Submodule.eq_bot_iff _).2 fun v hv => ?_)
      obtain ⟨T, rfl⟩ := hW hv
      rw [(Submodule.eq_bot_iff _).1 h T hv, map_zero]
    · refine Or.inr (le_antisymm hW ?_)
      rintro _ ⟨T, rfl⟩
      exact Submodule.eq_top_iff'.1 h T
  · have hJ : T ∈ JSp X u.d.g.π u.d.g.j1 u.d.g.j2 :=
      ⟨hT, Filter.mem_of_superset ((isOpen_finiteAdelicLevel hm).mem_nhds (one_mem _)) fun k hk z => TK z k hk⟩
    let T' : JSp X (ur hZ.irreducibleSubrep) u.d.g.j1 u.d.g.j2 := UnitaryBaseChange.FlathDecompositionLemmas.dn hZ T hJ TZ
    have e : ev T' = T u₀ := rfl
    refine ⟨⟨⟨T', e⟩, (hfix _).2 (TK u₀)⟩, fun h => ?_⟩
    have h' : T' = 0 := inj ((e.trans h).trans (map_zero ev).symm)
    exact (congrArg (UnitaryBaseChange.FlathDecompositionLemmas.lf hZ) h').trans (ContinuousLinearMap.ext fun _ => rfl)

end ArtinAllFieldsLemmas.JO3_d11_ClassLine
