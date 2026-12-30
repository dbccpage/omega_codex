import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.PlacesDoubleCosets.PolesOnLine
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.Malnormality.CuspGroupsModKernel

namespace AbsoluteGrothendieck.CurveGroupType.PlacesDoubleCosets
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality Pointwise
open AbsoluteGrothendieck.LocalLinesDensityOne (Geo)
noncomputable section
set_option synthInstance.maxHeartbeats 200000

variable {k : Type} [Field k] {Ω : Type} [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω] {m : ℕ}

omit [Algebra k Ω] in
theorem smul_valuationSubring_eq_iff₃ [Algebra k Ω] (g : Geo k Ω) (A B : ValuationSubring Ω) :
    g • A = B ↔ ∀ z : Ω, z ∈ A ↔ g.1 z ∈ B := by
  constructor
  · rintro rfl z
    exact (ValuationSubring.smul_mem_pointwise_smul_iff (g := g)).symm
  · intro h
    ext z
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, h]
    exact Iff.of_eq (congrArg (· ∈ B) (smul_inv_smul g z))

def liesOverPoleOf (w : RatFunc k) (A : ValuationSubring Ω) : Prop :=
  (∀ a : k, algebraMap k Ω a ∈ A) ∧ algebraMap (RatFunc k) Ω w ∉ A

variable [IsScalarTower k (RatFunc k) Ω]

theorem valuationSubring_over_smul {w : RatFunc k} {A : ValuationSubring Ω} (h : liesOverPoleOf w A) (g : Geo k Ω) : liesOverPoleOf w (g • A) := by
  have e := (smul_valuationSubring_eq_iff₃ g A _).1 rfl
  refine ⟨fun a => ?_, fun hw => h.2 ((e _).2 (by rwa [g.1.commutes]))⟩
  have := (e _).1 (h.1 a)
  rwa [IsScalarTower.algebraMap_apply k (RatFunc k) Ω, g.1.commutes, ← IsScalarTower.algebraMap_apply] at this

theorem algebraMap_const_mem_of_valuationSubring_over {w : RatFunc k} {A : ValuationSubring Ω} (h : liesOverPoleOf w A) (a : k) :
    algebraMap k (RatFunc k) a ∈ A.comap (algebraMap (RatFunc k) Ω) := by
  rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
  exact h.1 a

theorem index_eq_of_valuationSubring_over_points {y : Fin m → k} (hy : Function.Injective y) {A : ValuationSubring Ω} {c c' : Fin (m + 1)}
    (h : liesOverPoleOf (singlePoleFunction y c) A) (h' : liesOverPoleOf (singlePoleFunction y c') A) : c = c' :=
  index_eq_of_singlePoleFunction_not_mem hy (A.comap (algebraMap (RatFunc k) Ω)) (algebraMap_const_mem_of_valuationSubring_over h) h.2 h'.2

theorem mem_geometricGroup_of_isAlgClosed [IsAlgClosed k] (g : Ω ≃ₐ[RatFunc k] Ω) : g ∈ Geo k Ω := by
  intro z hz
  obtain ⟨a, rfl⟩ := minpoly.mem_range_of_degree_eq_one k z
    (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hz.isIntegral))
  rw [IsScalarTower.algebraMap_apply k (RatFunc k) Ω, g.commutes]

variable [CharZero k] [IsAlgClosure (RatFunc k) Ω]

theorem compactSpace_geometricGroup : CompactSpace (Geo k Ω) := by
  have := LocalLinesDensityOne.LineInertia.isGalois_ratFunc_closure (K := k) (Ω := Ω)
  exact isCompact_iff_compactSpace.1 LocalLinesDensityOne.LineInertia.ge_geo_closed.isCompact

theorem exists_smul_eq_of_liesOverPoleOf [IsAlgClosed k] (y : Fin m → k) (c : Fin (m + 1)) {A B : ValuationSubring Ω}
    (hA : liesOverPoleOf (singlePoleFunction y c) A) (hB : liesOverPoleOf (singlePoleFunction y c) B) : ∃ g : Geo k Ω, g • A = B := by
  have := LocalLinesDensityOne.LineInertia.isGalois_ratFunc_closure (K := k) (Ω := Ω)
  have ne : ∀ C : ValuationSubring Ω, liesOverPoleOf (singlePoleFunction y c) C → C.comap (algebraMap (RatFunc k) Ω) ≠ ⊤ := fun C hC e =>
    hC.2 (show singlePoleFunction y c ∈ C.comap (algebraMap (RatFunc k) Ω) from e ▸ ValuationSubring.mem_top _)
  have e := congrArg Subtype.val (place_eq_of_singlePoleFunction_not_mem y c ⟨_, algebraMap_const_mem_of_valuationSubring_over hA, ne A hA⟩ ⟨_, algebraMap_const_mem_of_valuationSubring_over hB, ne B hB⟩ hA.2 hB.2)
  obtain ⟨g, hg⟩ := valuationSubring_conj_of_isGalois (L := RatFunc k) A B fun x => Iff.of_eq (congrArg (x ∈ ·) e)
  exact ⟨⟨g, mem_geometricGroup_of_isAlgClosed g⟩, (smul_valuationSubring_eq_iff₃ _ _ _).2 hg⟩

theorem smul_eq_self_iff_mem_procyclic {A : ValuationSubring Ω} {ν : Geo k Ω}
    (h : ∀ γ : Ω ≃ₐ[RatFunc k] Ω, LocalLinesDensityOne.Ine k A γ ↔ γ ∈ LocalLinesDensityOne.ClosedCyclicSubgroup₂ ν.1) (g : Geo k Ω) : g • A = A ↔ g ∈ Cyc ν := by
  have := compactSpace_geometricGroup (k := k) (Ω := Ω)
  have e := procyclic_map_of_continuous (Geo k Ω).subtype continuous_subtype_val ν
  rw [smul_valuationSubring_eq_iff₃, ← Subgroup.mem_map_iff_mem (Geo k Ω).subtype_injective, e]
  exact Iff.trans ⟨fun a => ⟨g.2, a⟩, fun a => a.2⟩ (h g.1)

theorem exists_valuationSubring_stabiliser_eq_procyclic {y : Fin m → k} {ζ : ℕ+ → Ω} {ν : Fin (m + 1) → Geo k Ω} (hζ : PuncturedLineGroup.Sys ζ) (h : PuncturedLineGroup.AreCanonicalGenerators k y ζ ν)
    (c : Fin (m + 1)) : ∃ A : ValuationSubring Ω, liesOverPoleOf (singlePoleFunction y c) A ∧ ∀ g : Geo k Ω, g • A = A ↔ g ∈ Cyc (ν c) := by
  induction c using Fin.lastCases with
  | last =>
    obtain ⟨A, a1, a2, a3, a4⟩ := h.2
    exact ⟨A, ⟨a1, singlePoleFunction_last y ▸ a2⟩, smul_eq_self_iff_mem_procyclic (LocalLinesDensityOne.LineInertia.inertia_iff_mem_closedCyclic_at_infinity k Ω A _ ζ ⟨a1, a2⟩ a3 hζ.1 a4)⟩
  | cast c =>
    obtain ⟨A, a1, a3, a4⟩ := h.1 c
    refine ⟨A, ⟨a1.2.1, ?_⟩, smul_eq_self_iff_mem_procyclic (LocalLinesDensityOne.LineInertia.inertia_generated_at_finite_point k Ω A _ _ ζ a1 a3 hζ.1 a4)⟩
    have h2 := a1.2.2
    rw [ValuationSubring.mem_nonunits_iff, IsScalarTower.algebraMap_apply k (RatFunc k) Ω, ← map_sub,
      valuation_lt_one_iff_inv_not_mem₃ A ((map_ne_zero _).2 (ratFunc_X_sub_algebraMap_ne_zero _)), ← map_inv₀] at h2
    rwa [singlePoleFunction_castSucc]

end
end AbsoluteGrothendieck.CurveGroupType.PlacesDoubleCosets
