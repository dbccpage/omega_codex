import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.KummerCocycle.CocycleRule
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.KummerCocycle.InvariantUniformiser
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.KummerCocycle.PlaceStabiliserNormaliser

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ProPCurveIsomorphisms.PlaceStabilisers AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem kap_of (hIn : In p) : KummerCocycleProperties p := by
  intro F _ _ _ _ _ _ E _ _ _ _ _ _ J C ε ι pr y h g c hI hε hι hM hN
  refine ⟨exists_invariant_parameter hI hι c, ?_, fun O hO => ⟨place_stabiliser_iff_mem_normalizer hI hι c hN hO, fun s hs => ?_⟩⟩
  · obtain ⟨O, hO⟩ := exists_cusp_place hIn hI hε c
    exact ⟨O, hO, fun O' hO' => cusp_place_unique hI c hN hO' hO⟩
  obtain ⟨O1, γ, rfl, hγ, hPw, hnt⟩ := exists_canonical_generator_at_place hIn hI hε c hM.1 hN hO
  have hR := constantsSurjectOnResidue_comap (C.b c) hγ.1.1 (Fx C.π)
  refine ⟨exists_kummer_cocycle₂ hIn hI hε hγ hnt hs, fun κ hκ => ?_⟩
  obtain ⟨r, hr, hκ⟩ := kummer_cocycle_iff.1 hκ
  have hr0 : ∀ m : ℕ, r m ≠ 0 := fun m => (hr m).1
  refine ⟨continuousOn_kummer_cocycle hI hR.1 hε hκ, kummer_cocycle_mul₂ hI hR.1 hε hr0 hκ, kummer_cocycle_padicPower hI hι hO hR.1 hε hr0 hκ hPw
    (congruentToConstant_padic_exponent_unique hR.1 hε (hκ _ ((hO.2 _).2 (power_mem_aux hPw))) (kummer_ratio_canonical_generator_exponent_one hI hε hγ hs.1 hr)),
    fun s' κ' ρ hs' hκ' hss hρ => ?_⟩
  obtain ⟨r', hr', hκ'⟩ := kummer_cocycle_iff.1 hκ'
  have hρ0 : ρ 0 ≠ 0 := fun h0 => by
    rw [h0, map_zero, sub_zero, valuation_div_uniformisers_eq_one hs.1 hs'.1] at hss
    exact lt_irrefl _ hss
  rw [← hO.1, comap_valuation_lt_one_iff₆, map_sub, map_div₀, ← algebraMap_tower_const_eq] at hss
  obtain ⟨a, ha⟩ := exists_padic_exponent_uniformiser_change hR hε ((map_ne_zero _).2 hs.1.1) ((map_ne_zero _).2 hs'.1.1) hr hr' hρ hρ0 hss
  refine ⟨a, fun e he m => galois_action_root_constant_ratio hR.1 (T := C.Φ e) ⟨he, curveTower_action_constant hI e⟩ hε (hr0 m) (hr' m).1 (fun h0 => hρ0 ?_)
    (hκ e he m) (hκ' e he m) (ha m)⟩
  rw [← compatible_roots_pow_prime_pow hρ m, h0, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
