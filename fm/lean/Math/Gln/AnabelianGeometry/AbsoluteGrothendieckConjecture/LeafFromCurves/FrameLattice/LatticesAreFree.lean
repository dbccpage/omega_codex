import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.FreeWittModules.WittVectorMaps

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open AbsoluteGrothendieck.GaussFields.H1

noncomputable section

def unitBallValuationSubring₃ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] : ValuationSubring K where
  toSubring := ultrametricClosedUnitBallSubring K
  mem_or_inv_mem' x := by
    rcases le_or_gt ‖x‖ 1 with h | h
    · exact Or.inl h
    · right
      change ‖x⁻¹‖ ≤ 1
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ h.le

section

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]

theorem unitBallValuationSubring_smul {h : ℕ} (a : unitBallValuationSubring₃ K) (v : Fin h → K) : a • v = (a : K) • v := rfl

theorem mem_span_unitBallValuationSubring_iff {h : ℕ} {ι : Type} [Fintype ι] (w : ι → Fin h → K) (x : Fin h → K) :
    x ∈ Submodule.span (unitBallValuationSubring₃ K) (Set.range w) ↔
      ∃ c : ι → K, (∀ i : ι, ‖c i‖ ≤ 1) ∧ x = ∑ i : ι, c i • w i := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨fun i : ι => (c i : K), fun i : ι => (c i).2, hc.symm⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨fun i : ι => ⟨c i, hc i⟩, Finset.sum_congr rfl fun i _ => rfl⟩

theorem exists_basis_span_eq_integralSpan_eq {h : ℕ} {ι : Type} [Fintype ι] (w : ι → Fin h → K) {g : ℕ}
    (hg : Module.finrank K (Submodule.span K (Set.range w)) = g) :
    ∃ v : Fin g → Fin h → K, LinearIndependent K v ∧
      Submodule.span K (Set.range v) = Submodule.span K (Set.range w) ∧
      Submodule.span (unitBallValuationSubring₃ K) (Set.range v) = Submodule.span (unitBallValuationSubring₃ K) (Set.range w) := by
  classical
  set L := Submodule.span (unitBallValuationSubring₃ K) (Set.range w) with hL
  have hfin : Module.Finite (unitBallValuationSubring₃ K) L := Module.Finite.span_of_finite _ (Set.finite_range _)
  have htor : Submodule.torsion (unitBallValuationSubring₃ K) L = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_torsion_iff] at hx
    obtain ⟨a, ha⟩ := hx
    rw [Submodule.mem_bot]
    have ha0 : (a : unitBallValuationSubring₃ K) ≠ 0 := nonZeroDivisors.ne_zero a.2
    have ha0' : ((a : unitBallValuationSubring₃ K) : K) ≠ 0 := fun h0 => ha0 (Subtype.ext h0)
    have h2 : ((a : unitBallValuationSubring₃ K) : K) • (x : Fin h → K) = 0 := congrArg Subtype.val ha
    exact Subtype.ext ((smul_eq_zero.mp h2).resolve_left ha0')
  have hflat : Module.Flat (unitBallValuationSubring₃ K) L := (Module.Flat.flat_iff_torsion_eq_bot_of_isBezout).mpr htor
  have hfree : Module.Free (unitBallValuationSubring₃ K) L := Module.free_of_flat_of_isLocalRing
  set B := Module.Free.chooseBasis (unitBallValuationSubring₃ K) L
  set bb : Module.Free.ChooseBasisIndex (unitBallValuationSubring₃ K) L → (Fin h → K) := fun i => (B i : Fin h → K)
  have hliO : LinearIndependent (unitBallValuationSubring₃ K) bb :=
    B.linearIndependent.map' L.subtype (Submodule.ker_subtype _)
  have hli : LinearIndependent K bb :=
    (LinearIndependent.iff_fractionRing (unitBallValuationSubring₃ K) K).mp hliO
  have hspO : Submodule.span (unitBallValuationSubring₃ K) (Set.range bb) = L := by
    have : Set.range bb = L.subtype '' Set.range B := by
      rw [← Set.range_comp]; rfl
    rw [this, Submodule.span_image, B.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hsp : Submodule.span K (Set.range bb) = Submodule.span K (Set.range w) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have h1 : bb i ∈ L := (B i).2
      exact Submodule.span_le_restrictScalars (unitBallValuationSubring₃ K) K _ h1
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      have h1 : w j ∈ Submodule.span (unitBallValuationSubring₃ K) (Set.range bb) := by
        rw [hspO]; exact Submodule.subset_span ⟨j, rfl⟩
      exact Submodule.span_le_restrictScalars (unitBallValuationSubring₃ K) K _ h1
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex (unitBallValuationSubring₃ K) L) = g := by
    have h1 := finrank_span_eq_card hli
    rw [hsp, hg] at h1
    exact h1.symm
  set φ := Fintype.equivFinOfCardEq hcard
  refine ⟨bb ∘ φ.symm, hli.comp _ φ.symm.injective, ?_, ?_⟩
  · rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ, hsp]
  · rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ, hspO]

end

end

end AbsoluteGrothendieck.TiltCurvesLeaf
