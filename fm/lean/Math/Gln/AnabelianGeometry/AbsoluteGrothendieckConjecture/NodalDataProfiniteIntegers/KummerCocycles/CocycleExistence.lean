import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.KummerCocycles.CanonicalGenerator
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.KummerCocycles.CompatibleRootSystem
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.KummerCocycle.SubfieldUnitResidues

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

theorem isKummerCocycleAt_iff {O : ValuationSubring (Fx C.π)} {s : C.M} {κ : E → ProfiniteInt₂} : IsKummerCocycleAt C ε O s κ ↔
    ∃ r : ℕ+ → Fx C.π, compatibleRootsModUnits p O (algebraMap C.M (Fx C.π) s) r ∧ ∀ e : E, C.KeepsValuationSubring O e → ∀ m : ℕ+,
      congruentToConstant O (C.Φ e (r m) / r m) (ε m ^ ex (κ e) m) := by
  simp only [IsKummerCocycleAt, compatibleRootsModUnits, congruentToConstant, map_one, curveTower_constant_eq_algebraMap]

theorem exists_isKummerCocycleAt (hI : IsMaximalUnramifiedTower C ε ι pr y h g) (hε : IsCompatiblePrimitiveRootSystem₃ ε) {c : J}
    {O1 : ValuationSubring (AlgebraicClosure C.M)} {γ : GaM C.M} (hγ : isCanonicalGeneratorAt ε (C.b c) O1 γ)
    (hnt : ProfinitePowInjective (C.π γ)) {s : C.M} (hs : C.Par c s) :
    ∃ κ : E → ProfiniteInt₂, IsKummerCocycleAt C ε (O1.comap (algebraMap (Fx C.π) (AlgebraicClosure C.M))) s κ := by
  obtain ⟨hc, hsu, -⟩ := hI.2.2.2.1
  obtain ⟨r, hf, hr⟩ := exists_compatibleRootsModUnits_in_tower C.π hc (C.b c) hγ.1.1 hs.1 hγ.1.2 hnt
  let r1 : ℕ+ → Fx C.π := fun m => ⟨r m, (IntermediateField.mem_fixedField_iff _ _).2 (hf m)⟩
  have h1 : compatibleRootsModUnits p (O1.comap (algebraMap (Fx C.π) (AlgebraicClosure C.M))) (algebraMap C.M (Fx C.π) s) r1 := by
    intro m
    refine ⟨fun h0 => (hr m).1 (congrArg Subtype.val h0), congruentToConstant_comap_iff.2 ?_, fun m' => congruentToConstant_comap_iff.2 ?_⟩
    · rw [map_div₀, map_pow]
      exact (hr m).2.1
    · rw [map_div₀, map_pow]
      exact (hr m).2.2 m'
  have h2 : ∀ e : E, C.KeepsValuationSubring (O1.comap (algebraMap (Fx C.π) (AlgebraicClosure C.M))) e → ∃ x : ProfiniteInt₂, ∀ m : ℕ+,
      congruentToConstant (O1.comap (algebraMap (Fx C.π) (AlgebraicClosure C.M))) (C.Φ e (r1 m) / r1 m)
        (ε m ^ ex x m) := fun e he =>
    exists_exponent_ratio_of_compatibleRoots (constantsSurjectOnResidue_comap (C.b c) hγ.1.1 _) (T := C.Φ e) ⟨he, tower_act_algebraMap_const hI e⟩ hε ((map_ne_zero _).2 hs.1.1)
      (by rw [hI.2.2.2.2.2.2.2.2.1, hs.2]) h1
  choose! κ hκ using h2
  exact ⟨κ, isKummerCocycleAt_iff.2 ⟨r1, h1, hκ⟩⟩

theorem kummer_ratio_canonicalGenerator_congruent (hI : IsMaximalUnramifiedTower C ε ι pr y h g) (hε : IsCompatiblePrimitiveRootSystem₃ ε) {c : J}
    {O1 : ValuationSubring (AlgebraicClosure C.M)} {γ : GaM C.M} (hγ : isCanonicalGeneratorAt ε (C.b c) O1 γ)
    {s : C.M} (hs : IsUnif (C.b c) s) {r : ℕ+ → Fx C.π}
    (hr : compatibleRootsModUnits p (O1.comap (algebraMap (Fx C.π) (AlgebraicClosure C.M))) (algebraMap C.M (Fx C.π) s) r) (m : ℕ+) :
    congruentToConstant (O1.comap (algebraMap (Fx C.π) (AlgebraicClosure C.M))) (C.Φ (ι (C.π γ)) (r m) / r m)
      (ε m ^ ex 1 m) := by
  have hn : (m : ℕ) ≠ 0 := m.pos.ne'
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
  have h5 : algebraMap (Qb p) (AlgebraicClosure C.M) (ε m) ≠ 0 := (map_ne_zero _).2 ((hε.1 m).ne_zero hn)
  have h6 : algebraMap (Fx C.π) (AlgebraicClosure C.M) (r m) ≠ 0 := (map_ne_zero _).2 (hr m).1
  rw [congruentToConstant_comap_iff, pow_eq_pow_of_pow_eq_one_of_modEq (hε.1 m).pow_eq_one (profiniteInt_residue_one_modEq m), pow_one, map_div₀,
    show algebraMap (Fx C.π) (AlgebraicClosure C.M) (C.Φ (ι (C.π γ)) (r m)) =
      γ (algebraMap (Fx C.π) (AlgebraicClosure C.M) (r m)) from tower_acts_of_maximalUnramifiedTower hI γ (r m)]
  rw [one_mul, map_div₀, h4] at h3
  convert h3 using 1
  field_simp

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
