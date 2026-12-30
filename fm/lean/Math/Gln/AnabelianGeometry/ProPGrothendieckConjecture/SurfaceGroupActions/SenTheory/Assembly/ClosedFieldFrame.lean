import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Towers.RootsExistence
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.BoundedFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.GaloisGroups

noncomputable section
namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology
theorem trdeg_eq_one_of_isAlgebraic₂ (p : ℕ) [Fact p.Prime] (F Ω : Type) [Field F] [Field Ω] [Algebra ℚ_[p] F] [Algebra F Ω] [Algebra ℚ_[p] Ω] [Algebra (Qb p) Ω] [IsScalarTower ℚ_[p] F Ω]
    [IsScalarTower ℚ_[p] (Qb p) Ω] [Algebra.IsAlgebraic F Ω] (h : Algebra.trdeg ℚ_[p] F = 1) : Algebra.trdeg (Qb p) Ω = 1 := by
  have a := trdeg_add_eq ℚ_[p] F (A := Ω)
  have b := trdeg_add_eq ℚ_[p] (Qb p) (A := Ω)
  rw [trdeg_eq_zero, zero_add] at b
  rw [trdeg_eq_zero (R := F), add_zero] at a
  rw [b, ← a, h]
abbrev frameOfTrdegOne (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra ℚ_[p] Ω] [Algebra (Qb p) Ω] [IsScalarTower ℚ_[p] (Qb p) Ω] [IsAlgClosed Ω] (h : Algebra.trdeg (Qb p) Ω = 1) : ClosedCurveField p :=
  { Ω := Ω, dim := h, ζ := (exists_compatible_primitiveRoots_prime_pow p).choose, ep := (exists_compatible_primitiveRoots_prime_pow p).choose_spec }
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p}
theorem cyclotomicCharacter_eq_chi₂ (s : X.Au) : cyclotomicCharacter X.Ω p s.toRingEquiv = X.χ s := by
  have : NeZero (p : X.Ω) := ⟨by exact_mod_cast (Fact.out : p.Prime).ne_zero⟩
  have : ∀ i, HasEnoughRootsOfUnity X.Ω (p ^ i) := fun i => have : NeZero ((p ^ i : ℕ) : X.Ω) := ⟨by exact_mod_cast pow_ne_zero i (Fact.out : p.Prime).ne_zero⟩; inferInstance
  refine Units.ext (PadicInt.ext_of_toZModPow.1 fun m => ?_)
  have z : IsPrimitiveRoot (X.c (X.ζ m)) (p ^ m) := (X.ep m).1.map_of_injective X.c.injective
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  exact ZMod.val_injective _ (z.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) ((cyclotomicCharacter.spec p s.toRingEquiv _ z.pow_eq_one).symm.trans (apply_c_zeta_eq_pow_chi s m)))
theorem coe_eq_res_smul_of_continuous {s : X.Au} {σ : ℂ_[p] →+* ℂ_[p]} (c : Continuous σ) (h : ∀ a b : Qb p, s (algebraMap _ X.Ω a) = algebraMap _ X.Ω b → σ a = b) : ⇑σ = (X.res s • ·) :=
  UniformSpace.Completion.ext c (galoisExtendCompletion_continuous _) fun a => (h a _ (c_res_eq_apply_c s a).symm).trans (padicAbsGalois_smul_coe _ a).symm
variable {F : Type} [Field F] [Algebra ℚ_[p] F] [Algebra F X.Ω] [IsScalarTower ℚ_[p] F X.Ω] {d : ℕ} (ρ : (X.Ω ≃ₐ[F] X.Ω) →* GL (Fin d) ℤ_[p])
open Classical in
def repExtendByOne (s : X.Au) : Matrix (Fin d) (Fin d) ℤ_[p] := if h : ∃ g : X.Ω ≃ₐ[F] X.Ω, g.restrictScalars ℚ_[p] = s then ρ h.choose else 1
theorem repExtendByOne_eq (g : X.Ω ≃ₐ[F] X.Ω) : repExtendByOne ρ (g.restrictScalars ℚ_[p]) = ρ g := by
  have h : ∃ k : X.Ω ≃ₐ[F] X.Ω, k.restrictScalars ℚ_[p] = g.restrictScalars ℚ_[p] := ⟨g, rfl⟩
  rw [repExtendByOne, dif_pos h, AlgEquiv.restrictScalars_injective _ h.choose_spec]
variable (X F) in
def isFiniteGeneratingSet (S : Set X.Ω) : Prop := S.Finite ∧ ∀ x, x ∈ adjoin ℚ_[p] S ↔ x ∈ Set.range (algebraMap F X.Ω)
theorem exists_isFiniteGeneratingSet_of_fg (h : (⊤ : IntermediateField ℚ_[p] F).FG) : ∃ S, isFiniteGeneratingSet X F S := by
  obtain ⟨T, e⟩ := h
  refine ⟨IsScalarTower.toAlgHom ℚ_[p] F X.Ω '' T, T.finite_toSet.image _, fun x => ?_⟩
  rw [← adjoin_map, e, IntermediateField.mem_map]; simp
theorem mem_fixing_iff_exists_restrictScalars_eq {S : Set X.Ω} (h : isFiniteGeneratingSet X F S) {s : X.Au} : s ∈ X.PointwiseFixingSubgroup S ↔ ∃ g : X.Ω ≃ₐ[F] X.Ω, g.restrictScalars ℚ_[p] = s :=
  ⟨fun k => ⟨{ s.toRingEquiv with commutes' := fun x => apply_eq_self_of_mem_Fx_of_mem_adjoin k ((h.2 _).2 ⟨x, rfl⟩) }, rfl⟩, fun ⟨g, e⟩ => mem_Fx_iff_forall_apply_eq.2 fun x m => by
    obtain ⟨y, rfl⟩ := (h.2 _).1 (subset_adjoin _ _ m)
    exact e ▸ g.commutes y⟩
theorem exists_finite_fixing_subset_of_mem_nhds_one₂ [Algebra.IsAlgebraic F X.Ω] {U : Set (X.Ω ≃ₐ[F] X.Ω)} (h : U ∈ 𝓝 1) : ∃ T : Set X.Ω, T.Finite ∧ ∀ g : X.Ω ≃ₐ[F] X.Ω, g.restrictScalars ℚ_[p] ∈ X.PointwiseFixingSubgroup T → g ∈ U := by
  obtain ⟨E, f, k⟩ := (krullTopology_mem_nhds_one_iff F X.Ω U).1 h
  obtain ⟨T, rfl⟩ : E.FG := fg_of_fg_toSubalgebra _ (Subalgebra.fg_of_fg_toSubmodule ((Submodule.fg_iff_finiteDimensional _).2 f))
  exact ⟨T, T.finite_toSet, fun g m => k ((mem_fixingSubgroup_adjoin_iff _ g).2 (mem_Fx_iff_forall_apply_eq.1 m))⟩
theorem exists_openSubgroup_mem_iff_mem_fixing [Algebra.IsAlgebraic F X.Ω] {T : Set X.Ω} (h : T.Finite) : ∃ U : OpenSubgroup (X.Ω ≃ₐ[F] X.Ω), ∀ g, g ∈ U ↔ g.restrictScalars ℚ_[p] ∈ X.PointwiseFixingSubgroup T := by
  have := h.to_subtype
  have : FiniteDimensional F (adjoin F T) := finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  exact ⟨⟨(adjoin F T).fixingSubgroup, fixingSubgroup_isOpen _⟩, fun g => (mem_fixingSubgroup_adjoin_iff T g).trans (mem_Fx_iff_forall_apply_eq (s := g.restrictScalars ℚ_[p])).symm⟩
theorem senOperator_nr [Algebra.IsAlgebraic F X.Ω] (h : (⊤ : IntermediateField ℚ_[p] F).FG) (V : X.ValuationRings) (T : ℂ_[p] → Matrix (Fin d) (Fin d) ℂ_[p] → Matrix (Fin d) (Fin d) ℂ_[p] → Prop) :
    HasBasisRelationNearIdentity p ρ V T ↔ X.HasLocalBasisRelation (repExtendByOne ρ) V T := by
  obtain ⟨S, hS⟩ := exists_isFiniteGeneratingSet_of_fg (X := X) h
  refine exists_congr fun P => ⟨fun ⟨U, k⟩ => ?_, fun ⟨R, f, k⟩ => ?_⟩
  · obtain ⟨R, f, m⟩ := exists_finite_fixing_subset_of_mem_nhds_one₂ (U.isOpen.mem_nhds U.one_mem)
    refine ⟨S ∪ R, hS.1.union f, fun s hs e => ?_⟩
    obtain ⟨g, rfl⟩ := (mem_fixing_iff_exists_restrictScalars_eq hS).1 (Fx_le_Fx_of_subset Set.subset_union_left hs)
    rw [repExtendByOne_eq, ← cyclotomicCharacter_eq_chi₂]
    exact k g (m g (Fx_le_Fx_of_subset Set.subset_union_right hs)) (smul_valuationSubring_eq_iff₂.1 e) (galoisExtendCompletion _) (galoisExtendCompletion_continuous _) fun a b n =>
      (galoisExtendCompletion_coe _ a).trans (congrArg _ (X.c.injective ((c_res_eq_apply_c _ a).trans n)))
  · obtain ⟨U, m⟩ := exists_openSubgroup_mem_iff_mem_fixing (F := F) f
    refine ⟨U, fun g hg e σ c n => ?_⟩
    have := k _ ((m g).1 hg) (smul_valuationSubring_eq_iff₂.2 e)
    rwa [repExtendByOne_eq, ← cyclotomicCharacter_eq_chi₂, ← coe_eq_res_smul_of_continuous c n] at this
theorem sen_iff_sen_repExtendByOne [Algebra.IsAlgebraic F X.Ω] (h : (⊤ : IntermediateField ℚ_[p] F).FG) (V : X.ValuationRings) (Θ) : Sen p ρ V Θ ↔ X.IsSenOperatorAt (repExtendByOne ρ) V Θ := senOperator_nr ρ h V _
theorem Hot_iff_Ht_repExtendByOne [Algebra.IsAlgebraic F X.Ω] (h : (⊤ : IntermediateField ℚ_[p] F).FG) (V : X.ValuationRings) (w) : IsHodgeTateWithWeights p ρ V w ↔ X.IsHodgeTateAtValuation (repExtendByOne ρ) V w := senOperator_nr ρ h V _
theorem Rp_repExtendByOne_of_continuous [Algebra.IsAlgebraic F X.Ω] {S : Set X.Ω} (h : isFiniteGeneratingSet X F S) (c : Continuous ρ) : X.IsFixingGroupRep S (repExtendByOne ρ) := by
  refine ⟨h.1, (repExtendByOne_eq ρ 1).trans (by simp), fun s hs t ht => ?_, fun ε e => ?_⟩
  · obtain ⟨g, rfl⟩ := (mem_fixing_iff_exists_restrictScalars_eq h).1 hs
    obtain ⟨k, rfl⟩ := (mem_fixing_iff_exists_restrictScalars_eq h).1 ht
    rw [repExtendByOne_eq, repExtendByOne_eq]
    exact (repExtendByOne_eq ρ (g * k)).trans (by simp)
  · have : ∀ᶠ g in 𝓝 1, ∀ i j, ‖((ρ g).1 - 1) i j‖ ≤ ε := eventually_all.2 fun i => eventually_all.2 fun j =>
      ((((Units.continuous_val.comp c).sub continuous_const).matrix_elem i j).norm.tendsto 1).eventually_le_const (by simpa using e)
    obtain ⟨R, f, m⟩ := exists_finite_fixing_subset_of_mem_nhds_one₂ this
    refine ⟨S ∪ R, h.1.union f, fun s hs => ?_⟩
    obtain ⟨g, rfl⟩ := (mem_fixing_iff_exists_restrictScalars_eq h).1 (Fx_le_Fx_of_subset Set.subset_union_left hs)
    rw [repExtendByOne_eq]
    exact m g (Fx_le_Fx_of_subset Set.subset_union_right hs)
end ProPGrothendieck.SenTheoryCharts
