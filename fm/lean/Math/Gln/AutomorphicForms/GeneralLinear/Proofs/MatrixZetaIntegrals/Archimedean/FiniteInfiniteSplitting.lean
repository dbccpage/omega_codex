import Gln.AutomorphicForms.GeneralLinear.Proofs.MatrixZetaIntegrals.Archimedean.HaarProduct
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.AdelicGroup.Neighbourhoods

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Operator Topology symmDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.FiniteInfiniteSplitting
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.DeepCharacters GeneralLinearForms.MatrixZetaIntegrals

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → ReductionTheory.ReductionTheoryDef3 → ReductionTheory.ReductionTheoryDef5 → St_arch := by
  intro _ hc hom hun k _ _ _ n
  have C := hc k n
  have O := hom k n
  have := (hun k n).1
  let p : G k n →* G k n := jE.comp glInfiniteComponent
  have hpc : Continuous p := C.cont.2.1.comp C.cont.1
  have hpp : ∀ y, p (p y) = p y := fun y => congrArg jE (C.jE (glInfiniteComponent y)).1
  have hgv : ∀ v x, gv v (p x) = 1 := fun v x => (C.jE _).2 v
  have hgi : ∀ x, glInfiniteComponent (p x) = glInfiniteComponent x := fun x => (C.jE _).1
  let K : Set (G k n) := IntegralAwayFrom ∅
  let B : Set (G k n) := {y | ‖(glInfiniteComponent y).val - 1‖ ≤ 1 / 2}
  have hN : K ∩ B ∈ 𝓝 (1 : G k n) :=
    Filter.mem_of_superset (C.opn (1 / 2) 1 (by norm_num)) fun y hy => ⟨fun v _ => (hy.2.2 v).1, hy.1⟩
  let H : Subgroup (G k n) := ⨅ v, (KO v n).comap (gv v)
  have hHK : (H : Set (G k n)) = K := by
    ext y
    simp [H, K, IntegralAwayFrom]
  have hKo : IsOpen K := by
    rw [← hHK]
    refine Subgroup.isOpen_of_mem_nhds H (g := 1) ?_
    rw [hHK]
    exact Filter.mem_of_superset hN Set.inter_subset_left
  have hBc : IsClosed B :=
    isClosed_le (continuous_norm.comp ((Units.continuous_val.comp C.cont.1).sub continuous_const)) continuous_const
  have hKl : ∀ x y, p x * y ∈ K ↔ y ∈ K := fun x y => by
    simp only [K, IntegralAwayFrom, Set.mem_ofPred_eq, map_mul, hgv, one_mul]
  have hKr : ∀ x y, y * p x ∈ K ↔ y ∈ K := fun x y => by
    simp only [K, IntegralAwayFrom, Set.mem_ofPred_eq, map_mul, hgv, mul_one]
  have hBp : ∀ y, p y ∈ B ↔ y ∈ B := fun y => by
    simp only [B, Set.mem_ofPred_eq, hgi]
  let c : ℝ := 2 * ‖(1 : Matrix (Fin n) (Fin n) (EE k))‖ + 1 / 2
  have hsub : K ∩ B ⊆ BoundedEntriesSet₂ c := by
    rintro y ⟨hyK, hyB⟩ a b
    have h1 := norm_nonneg (1 : Matrix (Fin n) (Fin n) (EE k))
    have hv : ‖(glInfiniteComponent y).val‖ ≤ c := by
      have := norm_add_le ((glInfiniteComponent y).val - 1) 1
      rw [sub_add_cancel] at this
      have h2 : ‖(glInfiniteComponent y).val - 1‖ ≤ 1 / 2 := hyB
      simp only [c]
      linarith
    have hi : ‖(glInfiniteComponent y).inv‖ ≤ c := by
      have := norm_add_le ((glInfiniteComponent y).inv - 1) 1
      rw [sub_add_cancel] at this
      have h2 := AdelicGroupComponents.inv_le (glInfiniteComponent y) hyB le_rfl
      simp only [c]
      linarith
    have hk := fun v => (C.ko v (gv v y)).1 (hyK v (by simp)) a b
    have q1 : ‖pinf (y.val a b)‖ ≤ c := by
      rw [← AdelicGroupComponents.infiniteComponent_val_apply]
      exact (AdelicGroupComponents.entry_le _ a b).trans hv
    have q2 : ‖pinf (y.inv a b)‖ ≤ c := by
      rw [← AdelicGroupComponents.ginf_inv_apply_eq_pinf]
      exact (AdelicGroupComponents.entry_le _ a b).trans hi
    have q3 : IsIntegralAdele₂ (y.val a b) := fun v => (hk v).1
    have q4 : IsIntegralAdele₂ (y.inv a b) := fun v => (hk v).2
    exact ⟨⟨q1, q3⟩, ⟨q2, q4⟩⟩
  let Ω : Set (G k n) := K ∩ {z | (p z)⁻¹ ∈ B}
  have hΩ : Ω = (fun z : G k n => z⁻¹) ⁻¹' (K ∩ B) := by
    ext z
    have e1 : z⁻¹ ∈ K ↔ z ∈ K := by
      rw [← hHK]
      exact H.inv_mem_iff
    have e2 : (p z)⁻¹ ∈ B ↔ z⁻¹ ∈ B := by
      rw [← map_inv, hBp]
    simp only [Ω, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, e1, e2]
  have hΩn : Ω ∈ 𝓝 (1 : G k n) := by
    rw [hΩ]
    refine continuous_inv.continuousAt.preimage_mem_nhds ?_
    rw [inv_one]
    exact hN
  have hΩs : Ω ⊆ BoundedEntriesSet₂ c := by
    intro z hz
    rw [hΩ] at hz
    have := (O.mul c 0 _ (hsub hz)).1
    rwa [inv_inv] at this
  have h0 : (Measure.haar : Measure (G k n)) Ω ≠ 0 := (Measure.measure_pos_of_mem_nhds _ hΩn).ne'
  have h1 : (Measure.haar : Measure (G k n)) Ω ≠ ⊤ := ((measure_mono hΩs).trans_lt (O.cpt c).measure_lt_top).ne
  refine ⟨((Measure.haar : Measure (G k n)) Ω).toReal⁻¹, inv_pos.2 (ENNReal.toReal_pos h0 h1), fun W g hW hg hWi _ => ?_⟩
  exact split Measure.haar p hpc.measurable hpp K B hKo.measurableSet hBc.measurableSet hKl hKr hBp h0 h1 W g hW hg
    (fun x y => hWi _ y)

end GeneralLinearForms.Proofs₂.FiniteInfiniteSplitting
