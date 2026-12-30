import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.KummerCocycles.CocycleProperties
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.KummerCocycles.FixedUniformiser
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.KummerCocycles.ChangeOfUniformiser

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ProPCurveIsomorphisms.PlaceStabilisers AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (IsCompatiblePrimitiveRootSystem₃ NuA)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F E J : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
  [Group E] [TopologicalSpace E] {C : Cv p F E J} {ε : ℕ+ → Qb p} {ι : F →* E} {pr : E →* padicAbsGaloisGroup p}
  {y : J → F} {h : ProfiniteInt₂ˣ} {g : ℕ}

theorem parameterKummerCocycle_of_cyclotomicCharacterLaws (hχ : CyclotomicCharacterLaws p) : KummerCocycleProperties p := by
  intro F _ _ _ _ _ _ E _ _ _ _ _ _ J C ε ι pr y h g c hI hε hι hM hN
  obtain ⟨O1, γ, hγ, hPw, hO1⟩ := exists_valuationSubring_canonical_generator hI hε c
  refine ⟨exists_fixed_parameter hI hι c, ⟨_, hO1, fun O' hO' => place_valuationSubring_unique hI c hN hO' hO1⟩,
    fun O hO => ⟨normality_property hI hι c hN hO, fun s hs => ?_⟩⟩
  obtain rfl := place_valuationSubring_unique hI c hN hO1 hO
  have hR := constantsSurjectOnResidue_comap (C.b c) hγ.1.1 (Fx C.π)
  refine ⟨exists_isKummerCocycleAt hI hε hγ (ful_of_pwA_unit hM hPw) hs, fun κ hκ => ?_⟩
  obtain ⟨r, hr, hκ⟩ := isKummerCocycleAt_iff.1 hκ
  have hr0 : ∀ m : ℕ+, r m ≠ 0 := fun m => (hr m).1
  refine ⟨continuousOn_kummerCocycle hI hR.1 hε hκ, kummer_cocycle_mul hχ hI hR.1 hε hr0 hκ, kummerCocycle_profinitePow_generator hχ hI hι hO hR.1 hε hr0 hκ hPw
    (exponent_unique_of_congruentToConstant hR.1 hε (hκ _ ((hO.2 _).2 (profinitePow_mem_procyclic hPw))) (kummer_ratio_canonicalGenerator_congruent hI hε hγ hs.1 hr)),
    fun s' κ' ρ hs' hκ' hss hρ => ?_⟩
  obtain ⟨r', hr', hκ'⟩ := isKummerCocycleAt_iff.1 hκ'
  have hρ0 : ρ 1 ≠ 0 := fun h0 => by
    rw [h0, map_zero, sub_zero, valuation_div_uniformisers_eq_one hs.1 hs'.1] at hss
    exact lt_irrefl _ hss
  rw [← hO.1, comap_valuation_lt_one_iff₆, map_sub, map_div₀, ← algebraMap_tower_const_eq] at hss
  obtain ⟨a, ha⟩ := chg_a hR hε ((map_ne_zero _).2 hs.1.1) ((map_ne_zero _).2 hs'.1.1) hr hr' hρ hρ0 hss
  refine ⟨a, fun e he m => chg_T hR.1 (T := C.Φ e) ((hχ.1 _ _).2 rfl) ⟨he, tower_act_algebraMap_const hI e⟩ hε (hr0 m) (hr' m).1
    (fun h0 => hρ0 ?_) (hκ e he m) (hκ' e he m) (ha m)⟩
  rw [← compatible_roots_pow_eq_apply_one hρ m, h0, zero_pow m.pos.ne']

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
