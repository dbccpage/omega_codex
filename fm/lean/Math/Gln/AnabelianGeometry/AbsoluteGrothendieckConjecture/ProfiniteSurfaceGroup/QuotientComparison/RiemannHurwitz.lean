import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.QuotientComparison.ActionOnPlaces
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.IntermediateStatements

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.QuotientComparison
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
noncomputable section

theorem riemannHurwitz_of_places_over_finset (hR : ProPCurveIsomorphisms.RiemannHurwitzWithPoints) {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M1 : Type} [Field M1]
    [Algebra (RatFunc k) M1] [FiniteDimensional (RatFunc k) M1] [Algebra k M1] [IsScalarTower k (RatFunc k) M1]
    (M0 : IntermediateField k M1) [Algebra (RatFunc k) M0] [FiniteDimensional (RatFunc k) M0]
    [IsScalarTower k (RatFunc k) M0] [FiniteDimensional M0 M1] (G : Subgroup (RingAut M1)) [Fintype G]
    (hkG : ∀ (h : G) (s : k), G.subtype h (algebraMap k M1 s) = algebraMap k M1 s)
    (hd : Module.finrank M0 M1 = Fintype.card G)
    (htr : ∀ W W' : Place k M1, W.1.comap (algebraMap M0 M1) = W'.1.comap (algebraMap M0 M1) →
      ∃ h : G, W' = cm_mv hkG h W)
    (S : Finset (Place k M0)) (S' : Finset (Place k M1))
    (hcov : ∀ (W : Place k M1) (V : Place k M0), V ∈ S → W.1.comap (algebraMap M0 M1) = V.1 → W ∈ S')
    (hgen : 2 * (FunctionFieldAdelesRiemannRoch.gen k M1 : ℤ) - 2 + S'.card ≤ Fintype.card G * (2 * (FunctionFieldAdelesRiemannRoch.gen k M0 : ℤ) - 2 + S.card))
    (W0 : Place k M1) (V0 : Place k M0) (hV0 : W0.1.comap (algebraMap M0 M1) = V0.1) (hV0S : V0 ∉ S)
    (h : G) (hh : cm_mv hkG h W0 = W0) : h = 1 := by
  classical
  let O : G → Place k M1 := fun g => cm_mv hkG g W0
  have h1 := hR k M0 M1 (insert V0 S) (S' ∪ Finset.univ.image O) fun W V hV hW => by
    rcases Finset.mem_insert.1 hV with rfl | hV
    · obtain ⟨g, rfl⟩ := htr W0 W (hV0.trans hW.symm)
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ g))
    · exact Finset.mem_union_left _ (hcov W V hV hW)
  rw [Finset.card_insert_of_notMem hV0S, hd] at h1
  have h2 := Finset.card_union_le S' (Finset.univ.image O)
  have h3 := Finset.card_image_le (s := (Finset.univ : Finset G)) (f := O)
  rw [Finset.card_univ] at h3
  have h5 : (Finset.univ.image O).card = (Finset.univ : Finset G).card := by
    rw [Finset.card_univ]
    have h2' : ((S' ∪ Finset.univ.image O).card : ℤ) ≤ S'.card + (Finset.univ.image O).card := by
      exact_mod_cast h2
    push_cast at h1
    have : (Fintype.card G : ℤ) ≤ (Finset.univ.image O).card := by linarith
    omega
  have h6 := Finset.card_image_iff.1 h5
  have h7 : O h = O 1 := by
    show cm_mv hkG h W0 = cm_mv hkG 1 W0
    rw [hh, cm_mv_one]
  exact h6 (Finset.mem_coe.2 (Finset.mem_univ _)) (Finset.mem_coe.2 (Finset.mem_univ _)) h7

end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.QuotientComparison
