import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.UnitaryTraceFormula.CocompactLatticeForms
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.UnitaryTraceFormula.AdelicModel
import Gln.Functoriality.SmallRank.Adeles.ReductionTheory.ProductFormulaRings
import Gln.ArtinConjecture.GaloisFields.Statements.FamilySystems.Defs
noncomputable section
open Filter Topology NumberField MeasureTheory Submodule
set_option linter.unusedSectionVars false
namespace ArtinSoluble.X.A12.DefiniteUnitaryTraceFormula
open ArtinGalois.AutomorphicAnalyticInputs
open AutomorphicRepresentationsGL (FiniteAdeles₄ CP)

section
variable {G : Type} [Group G] (U : Subgroup G)
def ex : (U → ℂ) →ₗ[ℂ] G → ℂ := Function.ExtendByZero.linearMap ℂ Subtype.val
variable {U} (φ : U → ℂ)
theorem ex_val (g : U) : ex U φ g = φ g := Subtype.val_injective.extend_apply ..
theorem ex_not (g) (h : g ∉ U) : ex U φ g = 0 := Function.extend_apply' φ (0 : G → ℂ) g fun ⟨a, e⟩ => h (e ▸ a.2)
theorem ex_inj : Function.Injective (ex U) := fun a b e => funext fun g => by rw [← ex_val a, e, ex_val]
theorem ex_eq {ψ : G → ℂ} (h : ∀ g : U, ψ g = φ g) (z : ∀ g ∉ U, ψ g = 0) : ex U φ = ψ :=
  funext fun g => by_cases (fun m => (ex_val φ ⟨g, m⟩).trans (h _).symm) fun n => (ex_not φ g n).trans (z g n).symm
theorem extend_rightTranslate (u : U) : ex U (rt u φ) = fun g => ex U φ (g * u) :=
  ex_eq _ (fun g => ex_val φ (g * u)) fun _ n => ex_not _ _ (mt (U.mul_mem_cancel_right u.2).1 n)
end

variable {k : Type} [Field k] [NumberField k] [IsCMField k] {c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k} (N : ℕ) (hc : ArtinGalois.AutomorphicAnalyticInputs.IsConj c)
include hc

theorem exists_good : ∃ K, Good (UnitaryRationalPoints₂ c N) K := by
  let S : Submonoid (Matrix (Fin N) (Fin N) (FiniteAdeles₄ k)) := ((AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ k).matrix (n := Fin N)).toSubmonoid
  let K : Subgroup (UnitarySubgroup₂ N (FiniteAdeles₄ k)) := S.units.subgroupOf _
  have o : IsOpen (K : Set (UnitarySubgroup₂ N (FiniteAdeles₄ k))) := (Submonoid.isOpen_units (U := S) (AutomorphicRepresentationsGL.isOpen_integralFiniteAdeles₄ (K := k)).matrix).preimage continuous_subtype_val
  refine ⟨K.comap (fin N hc), o.preimage (fin_proper hc).continuous, (fin_proper hc).isCompact_preimage
    (((isClosedEmbedding_unitary_val _).isCompact_preimage (AutomorphicRepresentationsGL.isCompact_integralFiniteAdeles₄ (K := k)).matrix).of_isClosed_subset (K.isClosed_of_isOpen o) fun _ m => m.1), fun C h => ?_, cocompact N hc⟩
  refine (((AutomorphicRepresentationsGL.rat_finite ((h.image continuous_subtype_val).image RamanujanSelberg.AdelicModelIsomorphism.e.continuous)).image
    (Matrix.GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)))).preimage (f := fun γ : UnitaryRationalPoints₂ c N => γ.1.1) (Subtype.val_injective.comp Subtype.val_injective).injOn).subset ?_
  rintro ⟨g, γ, e⟩ m
  exact ⟨γ, ⟨_, ⟨g, m, e.symm⟩, RamanujanSelberg.AdelicModelIsomorphism.e_rat RamanujanSelberg.AdelicModelIsomorphism.isAdelicModelComparison_productModelEquiv γ⟩, e⟩

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem separates : Separates (AdelicUnitarySubgroup c N) := fun x y => not_imp_comm.1 fun h => by
  have : T2Space (AdelicUnitarySubgroup c N) := (model N hc).toHomeomorph.symm.t2Space
  push Not at h
  refine (model N hc).injective (Prod.ext (funext fun w => (isClosedEmbedding_unitary_val _).injective ?_) (by_contra fun n => ?_))
  · let ρ : AdelicUnitarySubgroup c N →* Matrix (Fin N) (Fin N) ℂ := ⟨⟨fun g => ((model N hc g).1 w).1.val, by simp⟩, by simp⟩
    have C : Continuous ρ := (isClosedEmbedding_unitary_val _).continuous.comp ((continuous_apply w).comp (model N hc).continuous.fst)
    exact Module.eval_apply_injective ℝ (LinearMap.ext fun l => h _ (matrixCoeff_mem_fins ρ l (l.continuous_of_finiteDimensional.comp C)))
  · obtain ⟨C, m, le, cC⟩ := local_compact_nhds (compl_singleton_mem_nhds (show fin N hc x ≠ fin N hc y from n))
    obtain ⟨S, o, xS, SC⟩ := loc_compact_Haus_tot_disc_of_zero_dim.mem_nhds_iff.1 m
    have e := h ((fin N hc ⁻¹' S).indicator 1) (by
      convert indicator_mem_fins ((fin_proper hc).isCompact_preimage (cC.of_isClosed_subset o.1 SC)) (o.2.preimage (fin_proper hc).continuous) using 1
      ext g; by_cases m : fin N hc g ∈ S <;> simp [m])
    simp [xS, show fin N hc y ∉ S from fun m => le (SC m) rfl] at e

theorem automorphicForms_eq_map_extend : UnitaryAutomorphicForms c N = (aut (UnitaryRationalPoints₂ c N)).map (ex (AdelicUnitarySubgroup c N)) := by
  refine (span_le.2 ?_).antisymm ?_
  · rintro φ ⟨z, C, inv, U, o, f⟩
    exact ⟨fun g => φ g, ⟨⟨C.restrict, fun γ g => inv γ g⟩, C.restrict, _, (Module.Finite.iff_fg.1 f).map (.funLeft ℂ ℂ Subtype.val),
      eventually_of_mem (o.mem_nhds U.one_mem) fun u m => ⟨_, subset_span ⟨⟨u, m⟩, rfl⟩, rfl⟩⟩, ex_eq _ (fun _ => rfl) z⟩
  · rintro _ ⟨φ, m, rfl⟩
    obtain ⟨K, H⟩ := exists_good N hc
    refine subset_span ⟨ex_not φ, continuousOn_iff_continuous_restrict.2 (m.1.1.congr fun g => (ex_val φ g).symm), fun γ => congrFun (Eq.symm ?_), K, H.isOpen,
      Module.Finite.iff_fg.2 (((fg_span_rt_of_isCompact m.2 H.compact).map (ex _)).of_le (span_le.2 (Set.range_subset_iff.2 fun u => ⟨_, subset_span ⟨u, rfl⟩, extend_rightTranslate φ u⟩)))⟩
    exact ex_eq φ (fun g => (ex_val φ (γ * g)).trans (m.1.2 γ g)) fun _ n => ex_not _ _ (mt (Subgroup.mul_mem_cancel_left _ γ.1.2).1 n)

theorem automorphicForms_eq_sSup_irreducible [ComplementedLattice (Subrepresentation (rep (UnitaryRationalPoints₂ c N)))] : UnitaryAutomorphicForms c N = sSup {Y | IsIrreducibleUnitaryAutomorphic c Y} := by
  obtain ⟨j, inj, eq, act⟩ : ∃ j : aut (UnitaryRationalPoints₂ c N) →ₗ[ℂ] RamanujanSelberg.G k N → ℂ, Function.Injective j ∧ UnitaryAutomorphicForms c N = j.range ∧ ∀ u a, j (rep _ u a) = fun g => j a (g * u.1) :=
    ⟨ex _ ∘ₗ Submodule.subtype _, ex_inj.comp Subtype.val_injective, by rw [automorphicForms_eq_map_extend N hc, LinearMap.range_comp, range_subtype], fun u a => extend_rightTranslate a.1 u⟩
  refine le_antisymm (eq.trans_le ?_) (sSup_le fun _ h => h.1)
  rintro _ ⟨a, rfl⟩
  refine atom_induction (rep (UnitaryRationalPoints₂ c N)) (Submodule.comap j (sSup {Y | IsIrreducibleUnitaryAutomorphic c Y})) (fun Y h => Submodule.map_le_iff_le_comap.1 (le_sSup ⟨LinearMap.map_le_range.trans eq.ge, fun e => ?_, ?_, fun Z le st => ?_⟩)) a
  · exact h.1 (Subrepresentation.toSubmodule_injective (map_injective_of_injective inj (e.trans (Submodule.map_bot j).symm)))
  · rintro _ ⟨a, m, rfl⟩ u hu
    exact ⟨_, Y.2 ⟨u, hu⟩ m, act _ a⟩
  · let Z' : Subrepresentation (rep (UnitaryRationalPoints₂ c N)) := ⟨Z.comap j, fun u a m => by rw [Submodule.mem_comap, act]; exact st _ m u u.2⟩
    have e : Z'.1.map j = Z := map_comap_eq_self (le.trans LinearMap.map_le_range)
    rw [← e] at le ⊢
    rcases h.le_iff.1 (show Z' ≤ Y from (map_le_map_iff_of_injective inj _ _).1 le) with k | k <;> rw [k]
    exacts [.inl (Submodule.map_bot j), .inr rfl]

end DefiniteUnitaryTraceFormula
open DefiniteUnitaryTraceFormula ArtinGalois.AutomorphicAnalyticInputs

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem compactUnitaryTraceFormula_holds : CompactUnitaryTraceFormula := by
  refine ⟨existsUnique_conj, fun k _ _ _ c N hc => ?_⟩
  obtain ⟨K, H⟩ := exists_good N hc
  have e := (model N hc).toHomeomorph
  have := e.symm.t2Space
  have := e.isClosedEmbedding.locallyCompactSpace
  have : SecondCountableTopology (AdelicUnitarySubgroup c N) := ((RamanujanSelberg.AdelicModelIsomorphism.e (K := k) (n := N)).toHomeomorph.isEmbedding.comp .subtypeVal).secondCountableTopology
  have : BorelSpace (AdelicUnitarySubgroup c N) := ⟨rfl⟩
  have := H.discrete
  have : SecondCountableTopology (UnitaryRationalPoints₂ c N) := IsEmbedding.subtypeVal.secondCountableTopology
  have : Countable (UnitaryRationalPoints₂ c N) := countable_of_Lindelof_of_discrete
  obtain ⟨E, -, hE⟩ := LocalHarmonicAnalysis.exists_fd (UnitaryRationalPoints₂ c N)
  have := H.semisimple (hE .haar)
  refine ⟨H.cocompact, automorphicForms_eq_sSup_irreducible N hc, fun μ D f V T _ hD C s _ le ran hT => ?_⟩
  rw [automorphicForms_eq_map_extend N hc] at le ran
  let j : V →ₗ[ℂ] AdelicUnitarySubgroup c N → ℂ := .funLeft ℂ ℂ Subtype.val ∘ₗ V.subtype
  have hj (v : V) : j v ∈ aut (UnitaryRationalPoints₂ c N) ∧ ex _ (j v) = v := by
    obtain ⟨φ, h⟩ := le v.2
    rwa [show j v = φ from funext fun g => (congrFun h.2.symm _).trans (ex_val φ g)]
  exact H.trace hD (separates N hc) C s j (fun v z => Subtype.ext (by rw [← (hj v).2, z, map_zero]; rfl)) (fun v => (hj v).1) T
    (fun φ m => ⟨⟨_, ran _ ⟨φ, m, rfl⟩⟩, fun g => integral_congr_ae (.of_forall fun u => congrArg (f u * ·) (ex_val φ (g * u)))⟩) fun v g => congrFun (hT v) g

theorem compactUnitaryTraceFormulaClaim_holds : ArtinGalois.BaseChangeLemmaOfInputs.CompactUnitaryTraceFormulaClaim := compactUnitaryTraceFormula_holds


end ArtinSoluble.X.A12
