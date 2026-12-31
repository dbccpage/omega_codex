import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.CyclotomicCharacter
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CuspsOfOpenSubgroups.MarkingAndOrbits

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ St inc prj Legs Cv Cvs FlagAtVertex yAt)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll InAll IsCompatiblePrimitiveRootSystem₃ NuA IsQuotW IsQuotE)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (MarkedSurfaceExtensionHypotheses Nod)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
open AbsoluteGrothendieck.CrossedProductTowers.CP
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F]

theorem mul_comm_of_mem_procyclic₃ {y a b : F} (ha : a ∈ Cyc y) (hb : b ∈ Cyc y) : a * b = b * a := by
  obtain ⟨u, hu⟩ := exists_profinitePow_of_mem_procyclic ha
  obtain ⟨v, hv⟩ := exists_profinitePow_of_mem_procyclic hb
  exact profinitePow_unique (profinitePow_add hu hv) (add_comm v u ▸ profinitePow_add hv hu)

theorem ful_of_conjCyc {y z : F} (hz : ProfinitePowInjective z) (h : ConjCyc y z) : ProfinitePowInjective y := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨u, hu⟩ := exists_unit_profinitePow_of_procyclic_eq hz ht.symm
  intro a a' w h1 h2
  exact u.mul_right_inj.1 (hz _ _ _ (profinitePow_trans hu (profinitePow_conj t h1)) (profinitePow_trans hu (profinitePow_conj t h2)))

theorem cusp_eq_and_exponent_eq_of_isConj (hC : Cusp_Cut p) (hp : p ≠ 2) {g n : ℕ} {α β : Fin g → F} {z y : Fin n → F} (hM : PreAll α β z)
    (h3 : 3 ≤ 2 * g + n) (hy : ∀ j : Fin n, ConjCyc (y j) (z j)) {j1 j2 : Fin n} {a : ProfiniteInt₂} {b : ProfiniteInt₂ˣ} {A B : F}
    (h1 : PwA (y j1) a A) (h2 : PwA (y j2) b B) (hc : IsConj A B) : j1 = j2 ∧ a = b := by
  obtain ⟨k1, k2⟩ := hC hp F g n α β z hM h3
  have hf := ful_of_conjCyc (k1 j1) (hy j1)
  choose t ht using hy
  obtain ⟨s, rfl⟩ := isConj_iff.1 hc
  have m1 := grp_self (z j2)
  rw [ht j2, mem_cyc_conj_iff_conj_mem_cyc, ← procyclic_eq_of_profinitePow_unit h2, mem_cyc_conj_iff_conj_mem_cyc] at m1
  have m2 := grp_le_of_mem (profinitePow_mem_procyclic h1) m1
  obtain ⟨rfl, hd⟩ := k2 j2 j1 (t j2 * s * (t j1)⁻¹) 1 one_pos (by
    rw [ht j1, mem_cyc_conj_iff_conj_mem_cyc]
    convert m2 using 1
    group)
  rw [ht j1, mem_cyc_conj_iff_conj_mem_cyc] at hd
  have hs : s ∈ Cyc (y j1) := by
    convert hd using 1
    group
  rw [mul_comm_of_mem_procyclic₃ hs (profinitePow_mem_procyclic h1), mul_inv_cancel_right] at h2
  exact ⟨rfl, hf _ _ _ h1 h2⟩

omit [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] in
theorem exists_isConj_profinitePow_pair {F' : Type} [Group F'] [TopologicalSpace F']
    [IsTopologicalGroup F'] [T2Space F'] (φ : F ≃* F') (hφ : Continuous φ) {y w v : F} {y1 y2 w2 v2 f s : F'}
    {h h2 u c : ProfiniteInt₂} (hw : PwA y h w) (hv : IsConj v w) (hw2 : PwA y2 h2 w2) (hv2 : IsConj v2 w2)
    (hf : PwA y1 u (f⁻¹ * φ y * f)) (hs : PwA (s * v2 * s⁻¹) c (φ v)) :
    ∃ A B : F', PwA y1 (h * u) A ∧ PwA y2 (h2 * c) B ∧ IsConj A B := by
  obtain ⟨a, rfl⟩ := isConj_iff.1 hv
  obtain ⟨b, rfl⟩ := isConj_iff.1 hv2
  have k1 := profinitePow_conj f⁻¹ (profinitePow_map (φ : F →* F') hφ hw)
  rw [inv_inv] at k1
  have k2 := profinitePow_conj (b * s⁻¹) hs
  rw [show b * s⁻¹ * (s * v2 * s⁻¹) * (b * s⁻¹)⁻¹ = b * v2 * b⁻¹ by group] at k2
  refine ⟨_, _, mul_comm u h ▸ profinitePow_trans hf k1, profinitePow_trans hw2 k2, isConj_iff.2 ⟨b * s⁻¹ * (φ a)⁻¹ * f, ?_⟩⟩
  simp only [MonoidHom.coe_coe, map_mul, map_inv]
  group

omit [CompactSpace F] [TotallyDisconnectedSpace F] in
theorem isConj_of_isConj_profinitePow_unit {a b v w : F} {h : ProfiniteInt₂ˣ} (h1 : PwA a h v) (h2 : PwA b h w) (h3 : IsConj v w) : IsConj a b := by
  obtain ⟨s, rfl⟩ := isConj_iff.1 h3
  exact isConj_iff.2 ⟨s, profinitePow_unique (profinitePow_unit_symm (profinitePow_conj s h1)) (profinitePow_unit_symm h2)⟩

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
