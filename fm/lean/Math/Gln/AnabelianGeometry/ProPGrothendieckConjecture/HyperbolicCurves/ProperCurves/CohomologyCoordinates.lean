import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.FormAsLinearMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Weights.Strictness
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.GrowthBounds.Main

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion
open scoped Matrix
section
variable {R : Type} [Field R] {h r : ℕ} (i : Ix h) (e : Fin r → Ix h) (d : Ix h → R)
def cohomologyCoordMap : (Ix h → R) →ₗ[R] Fin r → R := .pi fun j => formLinearMap (Pi.single (e j) 1) ∘ₗ (d i • .id - (LinearMap.proj i).smulRight d)
theorem cohomologyCoordMap_apply (w j) : cohomologyCoordMap i e d w j = sy (Pi.single (e j) 1) (d i • w - w i • d) := rfl
theorem cohomologyCoordMap_self_eq_zero : cohomologyCoordMap i e d d = 0 := funext fun j => by simp [cohomologyCoordMap_apply, sy]
theorem eq_sum_symplectic_single_smul (v : Ix h → R) : v = ∑ j, sy (Pi.single j 1) v • standardSymplecticMatrix₃ j := by
  ext (k | k) <;> simp [sy, standardSymplecticMatrix₃, Pi.single_apply, Finset.sum_apply]
variable {i e d}
theorem smul_eq_sum_cohomologyCoordMap_smul_koszulVector (en : EnumeratesComplementOfPair₂ i e) {w : Ix h → R} (s : sy d w = 0) : d i • (d i • w - w i • d) = ∑ k, cohomologyCoordMap i e d w k • kv i (e k) d := by
  classical
  simp only [cohomologyCoordMap_apply]
  have s1 : sy d (d i • w - w i • d) = 0 := by rw [symplecticForm_sub_right, symplecticForm_smul_right₂, symplecticForm_smul_right₂, s, symplecticForm_self₃]; simp
  have s2 : (d i • w - w i • d) i = 0 := by simp [mul_comm]
  generalize d i • w - w i • d = v at s1 s2
  have a : ∑ j, sy (Pi.single j 1) v * d j = 0 := by
    have := congrArg (formLinearMap d) (eq_sum_symplectic_single_smul v)
    rw [map_sum] at this
    simp only [map_smul] at this
    simpa [formLinearMap, symplecticForm_dualVector, s1, -Fintype.sum_sum_type] using this.symm
  have b : ∑ j, sy (Pi.single j 1) v • kv i j d = d i • v := by
    simp only [kv, smul_sub, Finset.sum_sub_distrib, smul_smul _ (d _) (standardSymplecticMatrix₃ i), ← Finset.sum_smul, a, zero_smul, sub_zero, smul_comm _ (d i), ← Finset.smul_sum, ← eq_sum_symplectic_single_smul]
  rw [← b]
  refine (Fintype.sum_of_injective e en.1 _ _ (fun j n => ?_) fun _ => rfl).symm
  by_cases c : j = i
  · simp [c, kv]
  obtain rfl : j = i.swap := by_contra fun o => n ((en.2 j).2 ⟨c, o⟩)
  rw [show sy (Pi.single i.swap 1) v = 0 by rcases i with i | i <;> simpa [sy, Pi.single_apply] using s2, zero_smul]
end
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {O : Subgroup Y.Q} {h r : ℕ} {x : Ix h → Y.Q} (sx : Y.IsSurfaceSystemOf O x) {i : Ix h} {e : Fin r → Ix h} {ζ : CharacterSpace₂ p O} (t : Tr ζ)
include sx t
theorem character_comp_eq_of_isTrivialOnHoms (ch : SubgroupLayerCondition O) {n : MulAut Y.Q} (v : IsTrivialOnHoms p O n) : ζ.1 ∘ n = ζ.1 := by
  funext u
  by_cases m : u ∈ O
  swap
  · exact (ζ.2.2 _ (mt (ch n v.1 u).1 m)).trans (ζ.2.2 u m).symm
  obtain ⟨k, t⟩ := t
  obtain ⟨a, b⟩ := ((systemsCocyclesSecondHomology_holds p Y O).2 h x sx).2.2.2 u m
  have := (character_eq_prod_pow_appr sx ζ.2.1 fun j => t _ (let ⟨z, hz, _⟩ := sx.2; hz j ▸ (z j).2)).2
  exact (this _ ((ch n v.1 u).2 m) a fun l z => (v.2 l z u m).trans (b l z)).trans (this u m a b).symm
theorem symplectic_eq_zero_iff_exists_cocycle (w) : sy (ζ.1 ∘ x - 1) w = 0 ↔ ∃ c, NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 c ∧ c ∘ x = w := by
  obtain ⟨k, t⟩ := t
  obtain ⟨-, a, b, -⟩ := (systemsCocyclesSecondHomology_holds p Y O).2 h x sx
  refine (a _ k (fun j => t _ (let ⟨z, hz, _⟩ := sx.2; hz j ▸ (z j).2)) w).trans ⟨fun ⟨ψ, c, z, f, g⟩ => ⟨c, d1_mono le_rfl z (b _ _ _ _ ζ.2.1 z f.symm).1, g⟩, fun ⟨c, z, g⟩ => ⟨_, c, z, rfl, g⟩⟩
theorem koszulCocycle_isCocycle_and_values_at_point (j) : NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 (kc O x i ζ.1 j) ∧ kc O x i ζ.1 j ∘ x = kv i j (ζ.1 ∘ x - 1) :=
  Classical.epsilon_spec ((symplectic_eq_zero_iff_exists_cocycle sx t _).1 (by rw [symplecticForm_koszulVector]; ring))
theorem sum_cohomologyCoordMap_mul_koszulCocycle (en : EnumeratesComplementOfPair₂ i e) {c} (z : NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 c) {u} (m : u ∈ O) : ∑ k, cohomologyCoordMap i e (ζ.1 ∘ x - 1) (c ∘ x) k * kc O x i ζ.1 (e k) u =
    (ζ.1 (x i) - 1) ^ 2 * c u - (ζ.1 (x i) - 1) * c (x i) * (ζ.1 u - 1) := by
  refine (((systemsCocyclesSecondHomology_holds p Y O).2 h x sx).2.2.1 _ _ _ _ (dp_sum _ _ z fun k => (koszulCocycle_isCocycle_and_values_at_point sx t (e k)).1) (dp_lin _ _ z (dp_bd z)) rfl).2 (funext fun j => ?_) m
  have := congrFun (smul_eq_sum_cohomologyCoordMap_smul_koszulVector en ((symplectic_eq_zero_iff_exists_cocycle sx t _).2 ⟨c, z, rfl⟩)) j
  simp only [← (koszulCocycle_isCocycle_and_values_at_point sx t _).2, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Function.comp_apply, Pi.one_apply] at this ⊢
  rw [← this]; ring
theorem actionMatrix_mulVec_cohomologyCoordMap (ch : SubgroupLayerCondition O) (en : EnumeratesComplementOfPair₂ i e) {n : MulAut Y.Q} (v : IsTrivialOnHoms p O n) {c} (z : NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 c) :
    my O x i e n ζ.1 *ᵥ cohomologyCoordMap i e (ζ.1 ∘ x - 1) (c ∘ x) = (ζ.1 (x i) - 1) ^ 2 • cohomologyCoordMap i e (ζ.1 ∘ x - 1) ((c ∘ n.symm) ∘ x) := by
  have f := character_comp_eq_of_isTrivialOnHoms sx t ch v
  have : ∑ k, cohomologyCoordMap i e (ζ.1 ∘ x - 1) (c ∘ x) k • ((kc O x i ζ.1 (e k) ∘ n.symm) ∘ x) = (ζ.1 (x i) - 1) ^ 2 • ((c ∘ n.symm) ∘ x) - ((ζ.1 (x i) - 1) * c (x i)) • (ζ.1 ∘ x - 1) := funext fun j => by
    have := sum_cohomologyCoordMap_mul_koszulCocycle sx t en z (u := n.symm (x j)) ((ch n v.1 _).1 (by rw [n.apply_symm_apply]; exact let ⟨z, hz, _⟩ := sx.2; hz j ▸ (z j).2))
    rw [← congrFun f (n.symm _), Function.comp_apply, n.apply_symm_apply] at this
    rw [Finset.sum_apply]
    exact this
  have := congrArg (cohomologyCoordMap i e (ζ.1 ∘ x - 1)) this
  rw [map_sub, map_smul, map_smul, cohomologyCoordMap_self_eq_zero, smul_zero, sub_zero, map_sum] at this
  rw [← this, my, f]
  ext j
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.of_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm]; rfl
end ProPGrothendieck.HyperbolicCurves
