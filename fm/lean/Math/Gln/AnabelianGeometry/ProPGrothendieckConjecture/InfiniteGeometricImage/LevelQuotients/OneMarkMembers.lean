import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Levels.WholeGroup

namespace ProPGrothendieck.SO.M
open AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.MarkedSurfaceGroups ProPGrothendieck.IR
open ProPGrothendieck.TowerLevels₃ (ProPLevel)
def MM : Prop := ∀ (p : ℕ) [Fact p.Prime] (r d : ℕ), p ≠ 2 → 1 ≤ d → ¬ MarkedSurfaceGroups.ForallProfiniteExtension ℚ_[p] fun Ω Q E _ _ F _ _ _ _ _ _ j π => ∀ (a b : Fin (r + 2) → Q) (x : Fin 1 → Q) (u : Fin 1 → Multiplicative ℤ_[p] →* Q),
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights.MarkSys p a b x → (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) →
  (∀ c, Continuous (u c) ∧ u c (.ofAdd 1) = x c ∧ ∀ e, ∃ q, e * j (x c) * e⁻¹ = j (q * u c (.ofAdd (cyclotomicCharacter Ω p (π e).toRingEquiv : ℤ_[p]ˣ)) * q⁻¹)) → Algebra.trdeg ℚ_[p] F = d →
  (∃ l : ProPLevel p (⋃₀ MarkedSurfaceGroups.In x), IR.HasInfiniteOuterImageOnLevel j π l) → (j.range ⊔ Subgroup.centralizer (j.range : Set E)).relIndex ((Ge F).comap π) = 0 → ¬ MarkedSurfaceGroups.NoFiniteOrbitOffMarks x j
theorem oneMarkMembers_of_hypotheses (nh : MarkedSurfaceGroups.MotionGivesWeightsNoFiniteOrbit) (xm : MarkedSurfaceGroups.ExistsMemberAllMovingTypes) : MM := fun p _ r d hp hd H => xm p (r + 2) 0 d hp (by simp) hd (by
  classical
  intro Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ g n a b x j π v h1 h2 s u c1 c2 c3 c4 c5 c6 c7 e e' t o
  subst e e'
  have : T2Space Q := .of_injective_continuous c2 c1
  obtain ⟨l, w, m, m', hm, e, e1⟩ := whole_group_level_character_mem_Hb hp (Nat.le_add_left 2 r) (fun U o _ => u ⟨U, o⟩) s
  obtain ⟨N, ob⟩ := (o.resolve_left (by simp)).2.1
  have inj : Function.Injective fun r : ℕ => (m' (b 0)).toAdd + (p ^ N * r : ℕ) := fun r r' h => mul_left_cancel₀ (pow_ne_zero N (Fact.out : p.Prime).ne_zero) (Nat.cast_injective (add_left_cancel h))
  choose k z z1 z2 h using fun r : ℕ => show ∃ (k : Q → Q) (z : E), π z ∈ Ge F ∧ (∀ y, j (k y) = z * j y * z⁻¹) ∧ (m' (k (b 0))).toAdd = (m' (b 0)).toAdd + (p ^ N * r : ℕ) by
    obtain ⟨k, ⟨z, z1, z2⟩, h⟩ := ob a (fun i => a i ^ (p ^ N * r) * b i) (fun _ _ _ _ => Finset.sum_congr rfl fun i _ => by simp only [map_mul, map_pow, toAdd_mul, toAdd_pow]; ring)
      fun _ _ i => ⟨by simp, by simp [mul_assoc]⟩
    exact ⟨k, z, z1, z2, by simp [(h m' hm 0).2, e1, add_comm]⟩
  refine H Ω Q E F A R j π h1 h2 c1 c2 c3 c4 c5 c6 a b x v s u c7 t ?_ ?_ (nh p ℚ_[p] hp Ω Q E F A R _ 0 a b x j π v h1 h2 s u c1 c2 c3 c4 c5 c6 c7 o).2
  · rw [sUnion_inertia_eq_cusp]
    refine ⟨l, ⟨l.O.isOpen, fun _ _ _ _ => w _⟩, fun S => by_contra fun n => ?_⟩
    push Not at n
    refine Set.infinite_of_injective_forall_mem (s := S.image fun c => (m (c (l.q ⟨b 0, w _⟩))).toAdd) inj (fun r => ?_) (Finset.finite_toSet _)
    obtain ⟨c, cS, y, f⟩ := n _ (z1 r)
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨c, cS, by rw [← h, e, f ⟨b 0, w _⟩ ⟨_, w _⟩ (z2 r _), map_mul m, map_mul m, map_inv m, mul_inv_cancel_comm]⟩)
  have : j.range.Normal := c5 ▸ inferInstance
  refine Subgroup.index_eq_zero_iff_infinite.2 (.of_injective (fun r => QuotientGroup.mk ⟨z r, z1 r⟩) fun r r' q => inj ?_)
  obtain ⟨_, ⟨y, rfl⟩, c, cc, q⟩ := Subgroup.mem_sup_of_normal_left.1 (show (z r)⁻¹ * z r' ∈ j.range ⊔ Subgroup.centralizer (j.range : Set E) from Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 q))
  refine (h r).symm.trans (.trans ?_ (h r'))
  rw [show k r' (b 0) = k r y * k r (b 0) * (k r y)⁻¹ from c2 (by
    rw [map_mul, map_mul, map_inv, z2, z2, z2, ← eq_inv_mul_iff_mul_eq.1 q, mul_assoc _ (_ * c), mul_assoc _ c, ← cc _ ⟨_, rfl⟩]; group), map_mul m', map_mul m', map_inv m', mul_inv_cancel_comm])
end ProPGrothendieck.SO.M
