import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.FaithfulCompactAction

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois IntermediateField
variable (k Q : Type) [Field k] [CharZero k] [IsAlgClosed k]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]

variable {k} in
theorem exists_genus_of_finite_extension {M L : Type} [Field M] [Algebra k M] [Field L] [Algebra k L] [Algebra M L] [IsScalarTower k M L]
    [FiniteDimensional M L] {n : ℕ} (h : IsFunctionFieldOfGenus k M n) : ∃ m, IsFunctionFieldOfGenus k L m := by
  obtain ⟨_, _, _, -⟩ := h
  let _ : Algebra (RatFunc k) L := ((algebraMap M L).comp (algebraMap (RatFunc k) M)).toAlgebra
  have _ : IsScalarTower (RatFunc k) M L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h1 : FiniteDimensional (RatFunc k) L := Module.Finite.trans M L
  have h2 : IsScalarTower k (RatFunc k) L := ⟨fun c r x => by
    rw [← smul_one_smul M (c • r) x, smul_assoc c r (1 : M), smul_assoc c (r • (1 : M)) x, smul_one_smul]⟩
  exact ⟨_, inferInstance, h1, h2, rfl⟩

variable {k Q}

omit [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] in
theorem tower_mem_fixedField_iff (T : BranchedGaloisCover k Q) (V : Subgroup Q) (z : T.KK) : z ∈ fx k T.af V ↔ ∀ d ∈ V, T.af d z = z := by
  let L : IntermediateField k T.KK :=
    { carrier := {z | ∀ d ∈ V, T.af d z = z}
      mul_mem' := fun ha hb d hd => by rw [map_mul, ha d hd, hb d hd]
      add_mem' := fun ha hb d hd => by rw [map_add, ha d hd, hb d hd]
      algebraMap_mem' := fun c d _ => T.lin.1 d c
      inv_mem' := fun a ha d hd => by rw [map_inv₀, ha d hd] }
  have e : fx k T.af V = L := adjoin_self k L
  rw [e]
  rfl

omit [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] in
theorem tower_mem_fixedField_top_iff (T : BranchedGaloisCover k Q) (z : T.KK) : z ∈ fx k T.af ⊤ ↔ ∀ d : Q, T.af d z = z :=
  (tower_mem_fixedField_iff T ⊤ z).trans ⟨fun h d => h d trivial, fun h d _ => h d⟩

omit [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] in
theorem tower_fixedField_top_le (T : BranchedGaloisCover k Q) (V : Subgroup Q) : fx k T.af ⊤ ≤ fx k T.af V :=
  fun z hz => (tower_mem_fixedField_iff T V z).2 fun d _ => (tower_mem_fixedField_top_iff T z).1 hz d

omit [T2Space Q] [TotallyDisconnectedSpace Q] in
theorem tower_isGalois_fixedField_top (T : BranchedGaloisCover k Q) : IsGalois (fx k T.af ⊤) T.KK :=
  isGalois_of_isOpen_stabiliser T.lin.2 fun z hz => ⟨⟨z, (tower_mem_fixedField_top_iff T z).2 hz⟩, rfl⟩

omit [T2Space Q] [TotallyDisconnectedSpace Q] in
theorem tower_finrank_level_eq_index (T : BranchedGaloisCover k Q) (V : Subgroup Q) (hV : IsOpen (V : Set Q)) :
    FiniteDimensional (fx k T.af ⊤) (extendScalars (tower_fixedField_top_le T V)) ∧
      Module.finrank (fx k T.af ⊤) (extendScalars (tower_fixedField_top_le T V)) = V.index :=
  finrank_fixedField_open_eq_index T.inj T.lin.2 (fun z hz => ⟨⟨z, (tower_mem_fixedField_top_iff T z).2 hz⟩, rfl⟩) (fun f m => (tower_mem_fixedField_top_iff T m.1).1 m.2 f) V hV _
    fun z => tower_mem_fixedField_iff T V z

variable (k Q)

omit [TotallyDisconnectedSpace Q] in
theorem towerGaloisCorrespondence_holds : TowerGaloisCorrespondence k Q := fun T => by
  refine ⟨tower_mem_fixedField_iff T, fun V hV => ⟨?_, ?_, fun τ hτ => ?_⟩, fun σ τ κ B h => ?_, fun τ hτ => ?_⟩
  · obtain ⟨n, hn⟩ := T.curveCondition
    let _ : Algebra (fx k T.af ⊤) (fx k T.af V) := (inclusion (tower_fixedField_top_le T V)).toRingHom.toAlgebra
    have : IsScalarTower k (fx k T.af ⊤) (fx k T.af V) := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : FiniteDimensional (fx k T.af ⊤) (fx k T.af V) := (tower_finrank_level_eq_index T V hV).1
    exact exists_genus_of_finite_extension hn
  · rw [relfinrank_eq_finrank_of_le (tower_fixedField_top_le T V)]
    exact (tower_finrank_level_eq_index T V hV).2
  · obtain ⟨d, hd, e⟩ := exists_mem_closed_subgroup_eq_of_fixes T.lin.2 V (V.isClosed_of_isOpen hV) τ fun z hz => hτ z ((tower_mem_fixedField_iff T V z).2 hz)
    exact ⟨d, hd, e.symm⟩
  · refine continuous_of_isLocallyConstant_action T.inj T.lin.2 κ fun z => ?_
    obtain ⟨w, rfl⟩ := τ.surjective z
    have e : (fun d : Q => T.af (κ d) (τ w)) = τ ∘ fun d : Q => T.af d w := funext fun d => (h.2.1 d w).symm
    rw [e]
    exact (isLocallyConstant_orbit_map₂ T.lin.2 w).comp τ
  · exact exists_mulAut_of_preserves_fixedField T.inj T.lin.2 τ fun z => by rw [← tower_mem_fixedField_top_iff, ← tower_mem_fixedField_top_iff, hτ]

end ProPGrothendieck
