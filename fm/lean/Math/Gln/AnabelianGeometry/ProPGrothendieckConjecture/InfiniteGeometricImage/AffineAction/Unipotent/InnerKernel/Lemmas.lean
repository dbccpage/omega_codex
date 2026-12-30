import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.InnerKernel.NonemptyWords

noncomputable section
namespace ProPGrothendieck.SO.A.U
open Filter Topology Module Matrix ProPGrothendieck.MarkedExtensions₂.B ProPGrothendieck.SO.F
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
open ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.SurfaceActionWeightCriterion
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
section
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {Z : Ac Y} {D : Subgroup Z.E} {G : Subgroup (MulAut Y.Q)} {O : Subgroup Y.Q} {n : ℕ} {ρ : Z.E →* Matrix (Fin n) (Fin n) ℚ_[p]} {φ : Fin n → Y.Q → ℚ_[p]}
  (li : LinearIndependent ℚ_[p] φ) (ho : ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom O l ↔ ∃ x, lgF φ x = l)
  (ac : ∀ e (x : _ → ℂ_[p]), lgF φ (bc (ρ e⁻¹) *ᵥ x) = lgF φ x ∘ Z.κ e ∧ (HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ e⁻¹) → lgF φ (lm p (bc (ρ e⁻¹)) *ᵥ x) = lg (Z.κ e) (lgF φ x)))
  (sm : ∀ e ∈ D, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ e)) (hD : ∀ e ∈ D, Z.κ e ∈ G)
include ac in
theorem pullback_rep_mem_operatorMatrixPairs (e) : (pb (Z.κ e), padicComplexMatrixRep ρ e⁻¹) ∈ operatorMatrixPairs (lgF φ (C := ℂ_[p])) := fun x => (ac e x).1.symm
include li ho ac sm hD in
theorem exists_longWordSpan_eq_bot (ju : ∃ r, ∀ w : List (G : Set (MulAut Y.Q)), w.length = r → ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom O l → w.foldr (lg ·.1) l = 0) :
    ∃ r, longWordSpan ℚ_[p] (logOfSubgroupElement p (M := SenTheoryCharts.Mx (Fin n) ℚ_[p]) ρ D) r = ⊥ := by
  obtain ⟨r, z⟩ := ju
  refine ⟨r, t4_bot fun w e => ?_⟩
  have key : ∀ (w : List {z : Z.E × SenTheoryCharts.Mx (Fin n) ℚ_[p] // z.1 ∈ D ∧ laL (M := SenTheoryCharts.Mx (Fin n) ℚ_[p]) p (ρ z.1) z.2}) (x : Fin n → ℂ_[p]),
      lgF φ (bc (w.map (logOfSubgroupElement p (M := SenTheoryCharts.Mx (Fin n) ℚ_[p]) ρ D)).prod *ᵥ x) = (w.map fun z => (⟨Z.κ z.1.1⁻¹, hD _ (inv_mem z.2.1)⟩ : (G : Set (MulAut Y.Q)))).foldr (lg ·.1) (lgF φ x) := fun w => by
    induction w with
    | nil =>
      intro x
      rw [List.map_nil, List.map_nil, List.prod_nil, List.foldr_nil]
      exact congrArg (lgF φ) ((congrArg (· *ᵥ x) (Matrix.map_one _ (map_zero _) (map_one _))).trans (one_mulVec x))
    | cons k w i =>
      intro x
      have := (ac k.1.1⁻¹ (bc (w.map (logOfSubgroupElement p (M := SenTheoryCharts.Mx (Fin n) ℚ_[p]) ρ D)).prod *ᵥ x)).2 (by rw [inv_inv]; exact sm _ k.2.1)
      rw [inv_inv, gm_lm (ρ := ρ) k.2.2, i] at this
      rw [List.map_cons, List.map_cons, List.foldr_cons, List.prod_cons, ← this, mulVec_mulVec]
      exact congrArg (fun T => lgF φ (T *ᵥ x)) (Matrix.map_mul (f := algebraMap ℚ_[p] ℂ_[p]))
  have P0 : bc (w.map (logOfSubgroupElement p (M := SenTheoryCharts.Mx (Fin n) ℚ_[p]) ρ D)).prod = 0 := matrix_eq_of_apply_mulVec_eq (F := lgF φ) (fun x => eq_zero_of_scalarCombination_eq_zero φ li) fun x => by
    rw [key, z _ (by simpa using e) _ ((ho _).2 ⟨x, rfl⟩), zero_mulVec, map_zero]
  exact Matrix.map_injective (algebraMap ℚ_[p] ℂ_[p]).injective (P0.trans (Matrix.map_zero _ (map_zero _)).symm)
include li ho ac in
theorem exists_Lg_of_unipotent {e} {m : ℕ} (h : (ρ e - 1) ^ m = 0) : ∃ N, IsUnipotentLogarithm O (Z.κ e⁻¹) N := by
  have c := sub_mem (pullback_rep_mem_operatorMatrixPairs ac e⁻¹) (one_mem _)
  rw [inv_inv] at c
  refine ⟨_, m, (eo_iff_snd_eq_of_mem_operatorMatrixPairs (fun x => eq_zero_of_scalarCombination_eq_zero φ li) ho (pow_mem c m) (zero_mem _)).2 ?_, rfl⟩
  have := congrArg (algebraMap ℚ_[p] ℂ_[p]).mapMatrix h
  rw [map_pow, map_sub, map_one, map_zero] at this
  exact this
variable (c : Continuous ρ) {r : ℕ} (b : longWordSpan ℚ_[p] (logOfSubgroupElement p (M := SenTheoryCharts.Mx (Fin n) ℚ_[p]) ρ D) r = ⊥)
include li ho ac sm c b in
theorem exists_Lg_pow_prime_pow (kr : Z.κ.ker ≤ ρ.ker) {e} (m : e ∈ D) : ∃ j : ℕ, ∃ N, IsUnipotentLogarithm O (Z.κ e ^ p ^ j) N := by
  obtain ⟨A, a, -⟩ := k_lm c kr (sm _ (inv_mem m))
  obtain ⟨j, h⟩ := exists_pow_sub_one_pow_eq_zero (M := SenTheoryCharts.Mx (Fin n) ℚ_[p]) (ρ := ρ) D b (inv_mem m) a
  have := exists_Lg_of_unipotent li ho ac h
  rw [inv_pow, inv_inv, map_pow] at this
  exact ⟨j, this⟩
include li ho ac hD c b in
theorem lieAlgebra_acts_through_logs (d : IsClosed (D : Set Z.E)) {X} (x : X ∈ matrixScalarExtension (gmU ρ D)) : ∃ N ∈ uu O G, (N, X) ∈ operatorMatrixPairs (lgF φ (C := ℂ_[p])) := by
  have : CompactSpace D := isCompact_iff_compactSpace.1 d.isCompact
  suffices key : matrixScalarExtension (gmU ρ D) ≤ (((uu O G).prod ⊤) ⊓ (operatorMatrixPairs (lgF φ (C := ℂ_[p]))).toSubmodule).map (LinearMap.snd ℂ_[p] _ _) by
    obtain ⟨⟨N, X'⟩, ⟨⟨a, -⟩, b'⟩, rfl⟩ := key x
    exact ⟨N, a, b'⟩
  refine gm_le fun A m => ?_
  obtain ⟨s, y, s0, nb, a⟩ := exists_log_eq_smul_of_mem_tangentConeSubmodule (M := SenTheoryCharts.Mx (Fin n) ℚ_[p]) (ρ := ρ.comp D.subtype) (c.comp continuous_subtype_val) m
  obtain ⟨N, l⟩ := exists_Lg_of_unipotent li ho ac (sub_one_pow_eq_zero_of_norm_le (M := SenTheoryCharts.Mx (Fin n) ℚ_[p]) (ρ := ρ) D b y.2 nb a)
  have w := (isNilpotent_and_mem_operatorMatrixPairs_of_lg (fun x => eq_zero_of_scalarCombination_eq_zero φ li) ho (pullback_rep_mem_operatorMatrixPairs ac) l).2
  rw [← baseChange_eq_padicComplexMatrixRep, gm_lm (ρ := ρ) (e := y.1) a] at w
  replace w : (N, algebraMap ℚ_[p] ℂ_[p] s • bc A) ∈ operatorMatrixPairs (lgF φ (C := ℂ_[p])) := fun x => (w x).trans (congrArg (fun T => lgF φ (T *ᵥ x)) (baseChange_smul_algebraMap s A))
  have s1 := (map_ne_zero (algebraMap ℚ_[p] ℂ_[p])).2 s0
  refine ⟨((algebraMap ℚ_[p] ℂ_[p] s)⁻¹ • N, bc A), ⟨⟨Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hD _ (inv_mem y.2), l⟩), trivial⟩, ?_⟩, rfl⟩
  have := (operatorMatrixPairs (lgF φ (C := ℂ_[p]))).smul_mem w (algebraMap ℚ_[p] ℂ_[p] s)⁻¹
  rwa [Prod.smul_mk, inv_smul_smul₀ s1] at this
end
end ProPGrothendieck.SO.A.U
