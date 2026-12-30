import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UnramifiedExtensions.FiniteGeneration
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.LevelActionKernel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.LevelGenus

noncomputable section
namespace ProPGrothendieck.SO.W
open ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.TowerLevels₃
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
theorem level_faithful_of_rf {p : ℕ} [Fact p.Prime] {P : Set ℕ} {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q] (hp : p ≠ 2) (hP : p ∈ P) {𝓘 : Set (Set Q)} (r : IR.IsHyperbolicCurveGroup p P 𝓘)
    (l : ProPLevel p (⋃₀ 𝓘)) : l.IsFaithfulLevel := by
  obtain ⟨Ω, _, _, _, M, D, h, mc⟩ := r
  obtain ⟨⟨_, _⟩, k, _, _, _, T, h0, ty, rfl⟩ := exists_tower_placeStabilizers_eq (k := PadicAlgCl p) (κ := PadicAlgCl p) (R := fun _ _ => False) curveTower_F0 hp hP ⟨.id _⟩
    ⟨Ω, _, _, inferInstance, M, D, Algebra.ofId _ _, h, mc, fun _ _ _ _ o => o.elim⟩
  exact (gu_of_rk curveTower_RK p k Q hp h0 k T h0 (lv_of_f0 curveTower_F0 p k Q hp h0 _ T ty) l).1
theorem levelsCofinal_holds : LevelsCofinal₂ := by
  intro p _ P Q E _ _ _ _ _ _ j hp hP r _ _ _ U
  obtain ⟨A, tg⟩ := exists_level_and_finitelyGenerated_of_rf hp hP r (by simp)
  constructor
  · obtain ⟨Y, q, c, s, k⟩ := A U U.isOpen
    have : CompactSpace U.toSubgroup := isCompact_iff_compactSpace.1 U.isClosed.isCompact
    refine ⟨Y, q, c, s, fun N => ⟨fun le => ?_, fun ⟨n, e⟩ => k.le.trans (sInf_le ⟨N.isNormal', N.isOpen', fun t u v => ?_, fun x m => ?_⟩)⟩⟩
    · obtain ⟨n, e⟩ := Y.pro ⟨N.toSubgroup.map q, (MonoidHom.isOpenQuotientMap_of_isQuotientMap (c.isClosedMap.isQuotientMap c s)).isOpenMap _ N.isOpen'⟩
      exact ⟨n, (Subgroup.index_map_eq _ s le).symm.trans e⟩
    · exact (Nat.prime_dvd_prime_iff_eq u Fact.out).1 (u.dvd_of_dvd_pow (e ▸ v))
    · obtain rfl : x = 1 := Subtype.ext (by simpa using m)
      exact N.one_mem
  · obtain ⟨C, -, c2, c3⟩ := exists_antitone_characteristic_openNormal_basis tg
    obtain ⟨n, hn⟩ := c3 U
    obtain ⟨Y, q, c, s, k⟩ := A (C n).toSubgroup (C n).isOpen
    exact ⟨⟨C n, Y, q, c, s, k⟩, hn, (C n).isOpen, c2 n⟩
theorem levelsCofinal : LevelsCofinal₂ := levelsCofinal_holds
theorem level_faithful : ForallExtensionsForPrimeSets fun p _ Q _ _ _ _ _ _ _ => ∀ l : UnmarkedLevel p Q, l.IsFaithfulLevel := fun _ _ _ _ _ _ _ _ _ _ _ _ hp hP r _ _ _ l => level_faithful_of_rf hp hP r l
end ProPGrothendieck.SO.W
