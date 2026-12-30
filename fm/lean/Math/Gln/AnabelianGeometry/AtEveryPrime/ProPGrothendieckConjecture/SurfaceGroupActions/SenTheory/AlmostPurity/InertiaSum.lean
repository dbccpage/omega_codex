import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.AlmostPurity.InertiaSum
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.GaloisAdjoin
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.ChartRingDefs


noncomputable section

namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise

theorem tameCover_almostPurity_atEveryPrime : PlaceValuesAndConjugacyAtEveryPrime → CyclotomicTowerNormsAtEveryPrime → KummerTowerGroupAtEveryPrime → MaximumPrinciple₂AtEveryPrime → ChartRingPropertiesAtEveryPrime → IntegralClosureProjective → TraceDualSize → InertiaLifting → APaAtEveryPrime := by
  intro ev cy _ gm rr fr du li p _ X hp c S M G hG hS hY hE
  obtain ⟨R, r1, r2, r3, r4, r5⟩ := rr p X hp c
  rw [← Fx_adjoin_eq] at hG r5
  have ht : c.τ 0 ∈ ℚ_[p]⟮X.c (X.ζ c.a), c.τ 0⟯ := subset_adjoin _ _ (by simp)
  have hz : X.c (X.ζ c.a - 1) ∈ ℚ_[p]⟮X.c (X.ζ c.a), c.τ 0⟯ := by
    rw [map_sub, map_one]; exact sub_mem (subset_adjoin _ _ (by simp)) (one_mem _)
  generalize ℚ_[p]⟮X.c (X.ζ c.a), c.τ 0⟯ = F at hG r1 r5 ht hz
  subst hG
  have := isGalois_intermediateField_of_mem_atEveryPrime ev hp c.tr ht
  have := finiteDimensional_adjoin_of_finite_atEveryPrime ev hp c.tr ht hS.1
  let : Algebra R F := (R.subtype.codRestrict F fun r => ((r1 r).1 r.2).1).toAlgebra
  have : IsScalarTower R F X.Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hi : Function.Injective (algebraMap R F) := fun a b h => Subtype.ext (congrArg Subtype.val h :)
  have : FaithfulSMul R F := (faithfulSMul_iff_algebraMap_injective _ _).2 hi
  have : IsFractionRing R F := IsFractionRing.of_field R F fun z => by
    obtain ⟨r, a, b, d⟩ := r5 ⊤ (.inl rfl) z fun _ _ => trivial
    have h0 : r ≠ 0 := fun e => by simp [e] at b
    exact ⟨⟨r * z, (r1 _).2 ⟨mul_mem ((r1 r).1 a).1 z.2, d⟩⟩, ⟨r, a⟩, Subtype.ext (mul_div_cancel_left₀ _ h0).symm⟩
  have : IsIntegrallyClosed R := (isIntegrallyClosed_iff F).2 fun {z} h =>
    ⟨⟨z, (r1 _).2 ⟨z.2, (r3 _).1 (h.map (IsScalarTower.toAlgHom R F X.Ω))⟩⟩, rfl⟩
  obtain ⟨n, a, b, x, k1, k2, k3, k4⟩ := exists_traceOne_valuation_bound (adjoin F S) fr du li R r4
  let φ := (X.PointwiseFixingSubgroup F).subtype.comp (galEquivFixingSubgroup F).toMonoidHom
  have hN : ∀ s, φ s ∈ X.PointwiseFixingSubgroup S ↔ s ∈ (adjoin F S).fixingSubgroup := fun s => mem_pointwiseFixer_iff.trans (mem_fixingSubgroup_adjoin_iff S s).symm
  have hF : ∀ s, φ s ∈ X.PointwiseFixingSubgroup F := fun s => (galEquivFixingSubgroup F s).2
  have hs : ∀ t ∈ X.PointwiseFixingSubgroup F, ∃ s, φ s = t := fun t h => ⟨(galEquivFixingSubgroup F).symm ⟨t, h⟩, rfl⟩
  have hT := fun H H' h => traceOne_map_iff φ (RingHom.id X.Ω) Function.injective_id (fun _ _ => rfl) (H := H) (H' := H') h hN
  have hB : ∀ y, (y = x ∨ ∃ i, y = a i) → c.Bd y M := fun y hy => by
    refine ((gm p X hp c).1 y M).1.2 ⟨fun V hV => ?_, fun w hw => ?_⟩
    · obtain ⟨I, hI⟩ := exists_inertia_subgroup_valuation F V.valuation
      refine (V.valuation_le_one_iff _).1 ((k4 y hy _ _ I hI (fun r => (V.valuation_le_one_iff _).2 (((r1 r).1 r.2).2 V hV).1) fun z h => ?_).1 fun s m => ?_)
      · obtain ⟨r, a, b, d⟩ := r5 V (.inr (.inl hV)) z fun t m => by
          obtain ⟨s, rfl⟩ := hs t m
          exact (V.valuation_le_one_iff _).1 (h s)
        exact ⟨⟨r, a⟩, b, (r3 _).2 d⟩
      · refine (hN s).1 (hY V hV _ ⟨hF s, mem_Fx_Cs_iff.2 fun u => ?_⟩ (smul_valuationSubring_eq_iff₂.2 fun f => ?_))
        · have : V.valuation (φ s (X.c u) - X.c u) < 1 := (hI s).1 m _ ((V.valuation_le_one_iff _).2 (c_mem_valuationSubring hV.1 u))
          rw [← c_res_eq_apply_c, ← map_sub, valuation_c_lt_one_iff hV.1, sub_eq_zero] at this
          rw [← c_res_eq_apply_c, this]
        · rw [← V.valuation_le_one_iff, ← V.valuation_le_one_iff]; exact valuation_apply_le_one_iff_of_inertia ((hI s).1 m) f
    · obtain ⟨I, hI⟩ := exists_inertia_subgroup_valuation F w
      obtain ⟨z, z1, z2⟩ := hE w hw (I.map φ) fun t => ⟨fun ⟨s, m, e⟩ => e ▸ ⟨hF s, (hI s).1 m⟩, fun h => by
        obtain ⟨s, rfl⟩ := hs t h.1
        exact ⟨s, (hI s).2 h.2, rfl⟩⟩
      have l : ‖X.ζ c.a - 1‖₊ < 1 := by
        have h1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
        refine NNReal.coe_lt_coe.1 (lt_of_not_ge fun h => ?_)
        have := one_le_pow₀ (n := p ^ (c.a - 1) * (p - 1)) (show 1 ≤ ‖X.ζ c.a - 1‖ from h)
        rw [(cy p X hp c.a c.pos).1] at this
        exact absurd (inv_lt_one_of_one_lt₀ h1) (not_lt.2 this)
      have k := (k4 y hy _ w I hI (fun r => (((gm p X hp c).1 r 1).1.1 ((r1 r).1 r.2).2).2 w hw) fun z h => ?_).2 z ⟨_, hz⟩
        ((hT _ _ (fun _ => Iff.rfl) z).2 z1) ((hw.1 _).trans_lt l)
      · have e : w (algebraMap F X.Ω ⟨_, hz⟩) = _ := hw.1 _
        rw [e] at k
        exact (lt_of_mul_lt_mul_right (k.trans_le z2) zero_le).le
      · obtain ⟨r, a, b, d⟩ := r5 _ (.inr (.inr ⟨w, hw, rfl⟩)) z fun t m => by
          obtain ⟨s, rfl⟩ := hs t m
          exact h s
        exact ⟨⟨r, a⟩, w.isEquiv_valuation_valuationSubring.eq_one_iff_eq_one.2 b, (r3 _).2 d⟩
  refine ⟨n, a, b, x, (hT ⊤ _ (fun t => ⟨fun m => (hs t m).imp fun _ e => ⟨trivial, e⟩, fun ⟨s, _, e⟩ => e ▸ hF s⟩) x).1 k1, hB x (.inl rfl),
    fun i => ⟨hB _ (.inr ⟨i, rfl⟩), (r3 _).1 (k2 i).2.2, fun t m => ?_⟩, fun t m => ?_⟩
  · obtain ⟨s, rfl⟩ := hs t m.1
    have := (IntermediateField.mem_fixingSubgroup_iff _ _).1 ((hN s).1 m.2)
    exact ⟨this _ (k2 i).1, this _ (k2 i).2.1⟩
  · obtain ⟨s, rfl⟩ := hs t m
    rw [hN]; exact k3 s

end ProPGrothendieck.SenTheoryCharts
