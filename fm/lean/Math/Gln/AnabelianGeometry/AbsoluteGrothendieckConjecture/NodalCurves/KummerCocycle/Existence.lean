import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.KummerCocycle.CanonicalGenerator
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.KummerCocycle.SubfieldUnitResidues
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.KummerCocycle.UniformiserChangeAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.KummerCocycle.UniformiserRoots.Part03

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ProPCurveIsomorphisms.PlaceStabilisers AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F E J : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
  [Group E] [TopologicalSpace E] {C : Cv p F E J} {ε : ℕ → Qb p} {ι : F →* E} {pr : E →* padicAbsGaloisGroup p}
  {y : J → F} {h : ℤ_[p]ˣ} {g : ℕ}

theorem kummer_cocycle_iff {O : ValuationSubring (Fx C.π)} {s : C.M} {κ : E → ℤ_[p]} : C.Kap ε O s κ ↔
    ∃ r : ℕ → Fx C.π, IsCompatiblePPowerRootsModOneUnits p O (algebraMap C.M (Fx C.π) s) r ∧ ∀ e : E, C.KeepsValuationSubring O e → ∀ m : ℕ,
      congruentToConstant O (C.Φ e (r m) / r m) (ε m ^ (PadicInt.toZModPow m (κ e)).val) := by
  simp only [Cv.Kap, IsCompatiblePPowerRootsModOneUnits, congruentToConstant, map_one, curveTower_constant_eq_algebraMap]

theorem exists_kummer_cocycle₂ (hIn : In p) (hI : C.IsCurveGaloisGroup ε ι pr y h g) (hε : AbsoluteGrothendieck.CurveSurfaceGroup.Eps p ε) {c : J}
    {O1 : ValuationSubring (AlgebraicClosure C.M)} {γ : GaM C.M} (hγ : AbsoluteGrothendieck.CurveSurfaceGroup.NuO p ε (C.b c) O1 γ)
    (hnt : ∀ m : ℕ, C.π γ ^ p ^ m ≠ 1) {s : C.M} (hs : C.Par c s) :
    ∃ κ : E → ℤ_[p], C.Kap ε (O1.comap (algebraMap (Fx C.π) (AlgebraicClosure C.M))) s κ := by
  obtain ⟨hc, hsu, -⟩ := group_property_aux hI
  obtain ⟨r, hr⟩ := exists_compatible_uniformiser_roots (curveTower_proP hIn hI) C.π hc hsu (C.b c) hγ.1.1 hs.1 hγ.1.2 hnt
  let r1 : ℕ → Fx C.π := fun m => ⟨r m, (IntermediateField.mem_fixedField_iff _ _).2 (hr m).1.2.1⟩
  have h1 : IsCompatiblePPowerRootsModOneUnits p (O1.comap (algebraMap (Fx C.π) (AlgebraicClosure C.M))) (algebraMap C.M (Fx C.π) s) r1 := by
    intro m
    refine ⟨fun h0 => (hr m).1.1 (congrArg Subtype.val h0), congruentToConstant_comap_iff.2 ?_, congruentToConstant_comap_iff.2 ?_⟩
    · rw [map_div₀, map_pow]
      exact (hr m).1.2.2
    · rw [map_div₀, map_pow]
      exact (hr m).2
  have h2 : ∀ e : E, C.KeepsValuationSubring (O1.comap (algebraMap (Fx C.π) (AlgebraicClosure C.M))) e → ∃ x : ℤ_[p], ∀ m : ℕ,
      congruentToConstant (O1.comap (algebraMap (Fx C.π) (AlgebraicClosure C.M))) (C.Φ e (r1 m) / r1 m)
        (ε m ^ (PadicInt.toZModPow m x).val) := fun e he =>
    exists_padic_exponent_root_ratio (constantsSurjectOnResidue_comap (C.b c) hγ.1.1 _) (T := C.Φ e) ⟨he, curveTower_action_constant hI e⟩ hε ((map_ne_zero _).2 hs.1.1)
      (by rw [hI.2.2.2.2.2.2.2.2.1, hs.2]) h1
  choose! κ hκ using h2
  exact ⟨κ, kummer_cocycle_iff.2 ⟨r1, h1, hκ⟩⟩

theorem kummer_ratio_canonical_generator_exponent_one (hI : C.IsCurveGaloisGroup ε ι pr y h g) (hε : AbsoluteGrothendieck.CurveSurfaceGroup.Eps p ε) {c : J}
    {O1 : ValuationSubring (AlgebraicClosure C.M)} {γ : GaM C.M} (hγ : AbsoluteGrothendieck.CurveSurfaceGroup.NuO p ε (C.b c) O1 γ)
    {s : C.M} (hs : IsUnif (C.b c) s) {r : ℕ → Fx C.π}
    (hr : IsCompatiblePPowerRootsModOneUnits p (O1.comap (algebraMap (Fx C.π) (AlgebraicClosure C.M))) (algebraMap C.M (Fx C.π) s) r) (m : ℕ) :
    congruentToConstant (O1.comap (algebraMap (Fx C.π) (AlgebraicClosure C.M))) (C.Φ (ι (C.π γ)) (r m) / r m)
      (ε m ^ (PadicInt.toZModPow m (1 : ℤ_[p])).val) := by
  have hn : p ^ m ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hk := algebraMap_const_mem_of_comap_eq₂ (C.b c) hγ.1.1
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap C.M (AlgebraicClosure C.M) s) (Nat.pos_of_ne_zero hn)
  have hρ0 : ρ ≠ 0 := by
    rintro rfl
    exact (map_ne_zero _).2 hs.1 (hρ.symm.trans (zero_pow hn))
  have h1 := congruentToConstant_comap_iff.1 (hr m).2.1
  rw [map_div₀, map_pow, ← IsScalarTower.algebraMap_apply, ← hρ, ← div_pow] at h1
  obtain ⟨d, hd, h2⟩ := exists_rootOfUnity_congruent_of_pow (C.b c) hγ.1.1 hn h1
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact zero_ne_one ((zero_pow hn).symm.trans hd)
  have h3 := congruentToConstant_mul hk (acts_unit (σ := γ) hk hγ.1.2 hd0 h2) (eq_cst (ε m))
  have h4 := hγ.2 s m ρ hs hρ
  rw [← IsScalarTower.algebraMap_apply] at h4
  have h5 : algebraMap (Qb p) (AlgebraicClosure C.M) (ε m) ≠ 0 := (map_ne_zero _).2 ((hε m).1.ne_zero hn)
  have h6 : algebraMap (Fx C.π) (AlgebraicClosure C.M) (r m) ≠ 0 := (map_ne_zero _).2 (hr m).1
  rw [congruentToConstant_comap_iff, map_one, ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod _ (hε m).1.pow_eq_one, pow_one, map_div₀,
    show algebraMap (Fx C.π) (AlgebraicClosure C.M) (C.Φ (ι (C.π γ)) (r m)) =
      γ (algebraMap (Fx C.π) (AlgebraicClosure C.M) (r m)) from curveTower_acts hI γ (r m)]
  rw [one_mul, map_div₀, h4] at h3
  convert h3 using 1
  field_simp

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
