import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.ProjectorExtension.FormOnKernel

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.T0 AbsoluteGrothendieck.UniformWeightSurfaceGroups
open scoped MvPowerSeries.WithPiTopology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  {ρ : H0 →* MulAut F} {W : Subgroup F} {L : SurfaceTowerFloor p ρ W} {V : Subgroup F}
open MvPowerSeries
variable {N : Subgroup F}

structure scaledOrthogonalProjector (A : Act L V) (N : Subgroup F) (c : ℕ) (E : TT L →ₗ[padicIntMvPowerSeries p L.h] TT L) : Prop where
  d : ∀ t : TT L, A.dT (E t) = 0
  onJ : ∀ t ∈ ex_J L N, E t = (p : padicIntMvPowerSeries p L.h) ^ c • t
  sat : ∀ t : TT L, ∃ a : padicIntMvPowerSeries p L.h, a ≠ 0 ∧ a • E t ∈ ex_J L N
  adj : ∀ t : TT L, A.dT t = 0 → ∀ w ∈ ex_J L N, A.bT (E t) w = (p : padicIntMvPowerSeries p L.h) ^ c * A.bT t w
  kill : ∀ t : TT L, A.dT t = 0 → (∀ w ∈ ex_J L N, A.bT t w = 0) → E t = 0
  nd : ∀ t ∈ ex_J L N, (∀ w ∈ ex_J L N, A.bT t w = 0) → t = 0

theorem boundary_eq_zero_of_mem_chainSpan (A : Act L V) (hNab : ∀ y ∈ N, L.ab y = 0) (z : L.P) (hz : z ∈ L.ChainSpan N) : L.d z = 0 := by
  rw [← A.degree_class]
  exact ex_J_d A hNab _ ⟨z, hz, rfl⟩

theorem ex_desc (A : Act L V) (hNab : ∀ y ∈ N, L.ab y = 0) (r : ℕ) (hS : L.Spl N r) :
    ∃ (c : ℕ) (E : TT L →ₗ[padicIntMvPowerSeries p L.h] TT L), scaledOrthogonalProjector A N c E := by
  obtain ⟨-, -, hnd, c, E, hd, hrel, -, hadj, hsat, hJ, hkill⟩ := hS
  let E' : TT L →ₗ[padicIntMvPowerSeries p L.h] TT L :=
    (Submodule.span (padicIntMvPowerSeries p L.h) {L.rel}).liftQ ((cl L).comp E) (by
      rw [Submodule.span_le, Set.singleton_subset_iff]
      show cl L (E L.rel) = 0
      rw [hrel, map_zero])
  have hE : ∀ z : L.P, E' (cl L z) = cl L (E z) := fun z => rfl
  have honJ : ∀ t ∈ ex_J L N, E' t = (p : padicIntMvPowerSeries p L.h) ^ c • t := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨a, ha⟩ := hJ z hz
    rw [hE, ← map_smul, ← sub_eq_zero, ← map_sub, ha, map_smul, ex_cl_rel, smul_zero]
  refine ⟨c, E', fun t => ?_, honJ, fun t => ?_, fun t ht w hw => ?_, fun t ht h => ?_, fun t ht h => ?_⟩
  · obtain ⟨z, rfl⟩ := ex_cl_surj L t
    rw [hE, A.degree_class, hd]
  · obtain ⟨z, rfl⟩ := ex_cl_surj L t
    obtain ⟨a, ha, hm⟩ := hsat z
    exact ⟨a, ha, a • E z, hm, by rw [hE, map_smul]⟩
  · have h1 := quotForm_smul_add_right A ((p : padicIntMvPowerSeries p L.h) ^ c) ht (ex_J_d A hNab w hw) (map_zero _)
    rw [add_zero, quotForm_zero_right A ht, add_zero, map_pow, map_natCast, ← honJ w hw] at h1
    rw [← h1]
    obtain ⟨y, rfl⟩ := ex_cl_surj L t
    obtain ⟨z, hz, rfl⟩ := hw
    rw [A.degree_class] at ht
    rw [hE, hE, A.bilinear_class _ _ (hd _) (boundary_eq_zero_of_mem_chainSpan A hNab z hz), A.bilinear_class _ _ ht (hd _), hadj]
  · obtain ⟨y, rfl⟩ := ex_cl_surj L t
    rw [A.degree_class] at ht
    rw [hE, hkill y ht fun w hw => ?_, map_zero]
    rw [← A.bilinear_class _ _ ht (boundary_eq_zero_of_mem_chainSpan A hNab w hw)]
    exact h _ ⟨w, hw, rfl⟩
  · obtain ⟨z, hz, rfl⟩ := ht
    obtain ⟨a, ha⟩ := hnd z hz fun w hw => by
      rw [← A.bilinear_class _ _ (boundary_eq_zero_of_mem_chainSpan A hNab z hz) (boundary_eq_zero_of_mem_chainSpan A hNab w hw)]
      exact h _ ⟨w, hw, rfl⟩
    rw [ha, map_smul, ex_cl_rel, smul_zero]

theorem quotBoundary_action_eq_zero (A : Act L V) (v : V) {t : TT L} (ht : A.dT t = 0) : A.dT (A.τ v t) = 0 := by
  rw [A.degree_action, ht, map_zero]

theorem ex_comm (A : Act L V) (hNW : N ≤ W) (hNn : ∀ v ∈ V, ∀ y ∈ N, v * y * v⁻¹ ∈ N)
    (hNab : ∀ y ∈ N, L.ab y = 0) {c : ℕ} {E : TT L →ₗ[padicIntMvPowerSeries p L.h] TT L} (h : scaledOrthogonalProjector A N c E) (v : V)
    (t : TT L) (ht : A.dT t = 0) : E (A.τ v t) = A.τ v (E t) := by
  obtain ⟨a1, ha1, h1⟩ := h.sat (A.τ v t)
  obtain ⟨a2, ha2, h2⟩ := h.sat t
  have h3 := ex_J_τ A hNW hNn v _ h2
  rw [A.τ_smul] at h3
  have ha : a1 * A.θ v a2 ≠ 0 := mul_ne_zero ha1 ((map_ne_zero_iff _ (A.θ v).injective).mpr ha2)
  have hq : A.dT (E (A.τ v t) - A.τ v (E t)) = 0 := by rw [map_sub, h.d, quotBoundary_action_eq_zero A v (h.d t), sub_self]
  have hm : (a1 * A.θ v a2) • (E (A.τ v t) - A.τ v (E t)) ∈ ex_J L N := by
    rw [smul_sub]
    refine sub_mem ?_ ?_
    · rw [mul_comm, mul_smul]
      exact Submodule.smul_mem _ _ h1
    · rw [mul_smul]
      exact Submodule.smul_mem _ _ h3
  have h0 := h.nd _ hm fun w hw => by
    have hw0 := ex_J_d A hNab w hw
    have hw' := ex_J_τ A hNW hNn v⁻¹ w hw
    have hw0' := ex_J_d A hNab _ hw'
    have e1 := A.bilinear_action v (E t) _ (h.d t) hw0'
    have e2 := A.bilinear_action v t _ ht hw0'
    rw [ex_tau_inv] at e1 e2
    rw [quotForm_smul_left A _ hq hw0, quotForm_sub_left A (h.d _) (quotBoundary_action_eq_zero A v (h.d t)) hw0,
      h.adj _ (quotBoundary_action_eq_zero A v ht) w hw, e1, e2, h.adj t ht _ hw', map_mul, map_pow, map_natCast, sub_self, mul_zero]
  exact sub_eq_zero.mp ((A.tf _ _ h0).resolve_left ha)

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
