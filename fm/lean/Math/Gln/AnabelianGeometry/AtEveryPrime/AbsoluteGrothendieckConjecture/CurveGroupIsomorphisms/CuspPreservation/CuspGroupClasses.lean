import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupIsomorphisms.CuspPreservation.CuspGroupClasses
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CuspsOfOpenSubgroups.MarkingAndOrbits

namespace AbsoluteGrothendieck.CurveGroupIsomorphisms.CuspPreservation
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.ProPCurveIsomorphisms (IsOpenOuterEquivariant PreservesCuspClasses)

noncomputable section
variable {p : ℕ} [Fact p.Prime] {F F' : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
  [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F'] [CompactSpace F'] [T2Space F']
  [TotallyDisconnectedSpace F'] {G1 G1' : Subgroup (padicAbsGaloisGroup p)} {ρ : G1 →* MulAut F} {ρ' : G1' →* MulAut F'}
  {σ : padicAbsGaloisGroup p} {φ : F ≃* F'}

theorem cusp_count_le_of_cusp_groups_conj_atEveryPrime (hp : 2 ≤ p) (hP : ProP p F) {g n n' : ℕ} {α β : Fin g → F} {x y : Fin n → F}
    (hM : MarkSys p α β y) (hc : ∀ c : Fin n, IsConj (x c) (y c)) (hφ : Continuous φ) {x' : Fin n' → F'}
    (h : ∀ c : Fin n, ∃ (c' : Fin n') (t : F'), Cyc (φ (x c)) = Cyc (t * x' c' * t⁻¹)) : n ≤ n' := by
  choose f t h using h
  choose s hs using fun c => isConj_iff.1 (hc c)
  have : Function.Injective f := fun c1 c2 e => by
    have k : ∀ c : Fin n, φ.symm (x' (f c)) ∈
        Cyc ((φ.symm (t c)⁻¹ * (s c)⁻¹) * y c * (φ.symm (t c)⁻¹ * (s c)⁻¹)⁻¹) := fun c => by
      have k1 := cyc_conj_eq_cyc_conj (t c)⁻¹ (h c)
      have k2 := grp_self (x' (f c))
      rw [mem_procyclic_iff_map_equiv hφ, ← hs c]
      simp only [mul_assoc, inv_mul_cancel_left, inv_inv, inv_mul_cancel, mul_one] at k1
      rw [← k1] at k2
      simpa [mul_assoc] using k2
    have k0 : φ.symm (x' (f c1)) ≠ 1 := fun e1 => by
      have e2 : x' (f c1) = 1 := by simpa using congrArg φ e1
      have hm := MarkedGraphOfGroups.as_max φ hφ (maxCyc_conj_of_maxCyc (s c1)⁻¹ (grp_cusp_max_atEveryPrime p hp hP hM c1))
      have e3 : (s c1)⁻¹ * y c1 * (s c1)⁻¹⁻¹ = x c1 := by rw [← hs]; group
      rw [e3] at hm
      exact (ProPTreeDecomposition.VertexGroupAction.maxCyc_of_cyc_eq (h c1).symm hm).1 (by rw [e2]; group)
    exact (CrossedProductTowers.CP.cusp_eq_and_mem_cyc_of_mem_conj_cusp_groups_atEveryPrime p hp hP hM c1 c2 _ _ _ k0 (k c1) (e ▸ k c2)).1
  simpa using Fintype.card_le_of_injective f this

end

end AbsoluteGrothendieck.CurveGroupIsomorphisms.CuspPreservation
