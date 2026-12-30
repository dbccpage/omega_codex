import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.TreeOrbitStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.Steps.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.FormOfFamily
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PairingFamilies.Vertices.FrattiniQuotient
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PairingFamilies.Vertices.FrattiniSubgroup

noncomputable section
namespace ProPGrothendieck.SO.M
open ProPGrothendieck.TowerLevels₃ (ProPLevel)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup MarkedGroupWithDouble)
open ProPGrothendieck.SO.U (PairingVanishesOn Og)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc ConjCyc)
open ProPGrothendieck.SurfaceActionWeightCriterion
section
variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
theorem b0_self (c : G) : c ∈ Cyc c := Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers c)
theorem b0_min {c d : G} (h : c ∈ Cyc d) : Cyc c ≤ Cyc d := Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 h) (Subgroup.isClosed_topologicalClosure _)
theorem b0_map (f : G →* H) (cf : Continuous f) {x c : G} (h : x ∈ Cyc c) : f x ∈ Cyc (f c) :=
  Subgroup.topologicalClosure_minimal _ (t := (Cyc (f c)).comap f) (Subgroup.zpowers_le.2 (b0_self _)) ((Subgroup.isClosed_topologicalClosure _).preimage cf) h
theorem b0_le (f : G →* H) (cf : Continuous f) {a b : G} (h : Cyc a ≤ Cyc b) : Cyc (f a) ≤ Cyc (f b) := b0_min (b0_map f cf (h (b0_self a)))
theorem mul_comm_of_mem_cyc [T2Space G] {c x y : G} (hx : x ∈ Cyc c) (hy : y ∈ Cyc c) : x * y = y * x :=
  congrArg Subtype.val ((Subgroup.commGroupTopologicalClosure (Subgroup.zpowers c) fun ⟨_, m, rfl⟩ ⟨_, n, rfl⟩ => Subtype.ext ((Commute.refl c).zpow_zpow m n).eq).mul_comm ⟨x, hx⟩ ⟨y, hy⟩)
theorem b0_one [T2Space G] {x : G} (h : x ∈ Cyc (1 : G)) : x = 1 :=
  Subgroup.mem_bot.1 (Subgroup.topologicalClosure_minimal _ (t := ⊥) (by simp) (by simp) h)
end
variable {p : ℕ} [Fact p.Prime]
theorem b0_root (M : MarkedGroupWithDouble p) {d : M.Q} (hd : d ≠ 1) : ∃ y, MaxCyc y ∧ d ∈ Cyc y ∧ ∀ y', d ∈ Cyc y' → Cyc y' ≤ Cyc y := by
  obtain ⟨-, -, ci, -, cr, ri, -⟩ := M.dbl
  obtain ⟨m1, m2, -⟩ := AbsoluteGrothendieck.NodalSurfaceGroup.malnormal_main p M.Y.Q M.Y.g _ _ (C.proP_surfaceGroup M.Y) (isProPSurfaceGroup_surfaceSystem_top M.Y.sf)
  have id1 : M.i d ≠ 1 := fun e => hd (by rw [← ri d, e, map_one])
  obtain ⟨c, mc, dc⟩ := m1 _ id1
  have dy : d ∈ Cyc (M.r c) := ri d ▸ b0_map M.r cr dc
  have up : ∀ y', d ∈ Cyc y' → Cyc y' ≤ Cyc (M.r c) := fun y' h => b0_min (by
    have := m2 c (M.i y') (M.i d) mc id1 dc (by
      rw [mul_comm_of_mem_cyc (b0_map M.i ci (b0_self y')) (b0_map M.i ci h), mul_inv_cancel_right]
      exact dc)
    exact ri y' ▸ b0_map M.r cr this)
  exact ⟨M.r c, ⟨fun e => hd (b0_one (e ▸ dy)), fun c' h => up c' (h dy)⟩, dy, up⟩
section
variable {Y : ClosedProPSurfaceGroup p} {I : Subgroup Y.Q → Y.Q → Y.Q → ℤ_[p]} (hI : U.IsIntersectionPairingFamily (Y := Y) I)
include hI
theorem orthogonal_of_commute_orthogonal {a a' b b' : Y.Q} (og : Og a a') (h : a ≠ 1) (h' : a' ≠ 1) (c : Commute b a) (c' : Commute b' a') : PairingVanishesOn ⊤ b b' := by
  obtain ⟨m1, m2, -⟩ := AbsoluteGrothendieck.NodalSurfaceGroup.malnormal_main p Y.Q Y.g _ _ (C.proP_surfaceGroup Y) (isProPSurfaceGroup_surfaceSystem_top Y.sf)
  obtain ⟨z, mz, az⟩ := m1 a h
  obtain ⟨z', mz', az'⟩ := m1 a' h'
  have bz := m2 z b a mz h az (by rw [c.eq, mul_inv_cancel_right]; exact az)
  have bz' := m2 z' b' a' mz' h' az' (by rw [c'.eq, mul_inv_cancel_right]; exact az')
  exact (U.pairing_zero_iff hI isOpen_univ).2 (U.kf_z hI isOpen_univ og h' az' h az (t := 1) (t' := 1) ⟨by simpa using bz', trivial⟩ ⟨by simpa using bz, trivial⟩)
theorem continuous_pairing_top : Continuous fun z : Y.Q × Y.Q => I ⊤ z.1 z.2 := by
  obtain ⟨h, x, -, s, -⟩ := C.exists_surface_generators_dual_basis Y (U := ⊤) isOpen_univ
  obtain ⟨-, as, -, -, h5⟩ := hI ⊤ isOpen_univ
  obtain ⟨e, he⟩ := h5 h _ _ s
  have c1 : ∀ w : Y.Q, Continuous fun y => I ⊤ y w := fun w => (U.u_ho hI (U := ⊤) isOpen_univ (y := w) trivial).1.neg.congr fun y => (as y w).symm
  refine Continuous.congr ?_ fun z => (he z.1 z.2).symm
  exact continuous_const.mul (continuous_finsetSum _ fun i _ => (((c1 _).comp continuous_fst).mul ((c1 _).comp continuous_snd)).sub (((c1 _).comp continuous_fst).mul ((c1 _).comp continuous_snd)))
end
theorem b0_cl {M : MarkedGroupWithDouble p} (l : MarkedLevel M) {f g : M.Q → M.Q} (cf : Continuous f) (cg : Continuous g) : IsClosed {y | OrthogonalOnLevel l (f y) (g y)} := by
  obtain ⟨I, hI⟩ := U.exists_isIntersectionPairingFamily C.intersection_numbers_exist l.Y
  have oΩ : IsOpen {y | f y ∈ l.O.toSubgroup ∧ g y ∈ l.O.toSubgroup} := (l.O.isOpen.preimage cf).inter (l.O.isOpen.preimage cg)
  let F : {y | f y ∈ l.O.toSubgroup ∧ g y ∈ l.O.toSubgroup} → ℤ_[p] := fun y => I ⊤ (l.q ⟨f y, y.2.1⟩) (l.q ⟨g y, y.2.2⟩)
  have cF : Continuous F := (continuous_pairing_top hI).comp ((l.con.comp ((cf.comp continuous_subtype_val).subtype_mk _)).prodMk (l.con.comp ((cg.comp continuous_subtype_val).subtype_mk _)))
  have : {y | OrthogonalOnLevel l (f y) (g y)}ᶜ = Subtype.val '' (F ⁻¹' {0}ᶜ) := Set.ext fun y => ⟨fun h => by
    by_contra n
    refine h ?_
    rintro ⟨u, mu⟩ ⟨v, mv⟩ hu hv
    dsimp only at hu hv
    subst hu hv
    exact (U.pairing_zero_iff hI isOpen_univ).2 (by_contra fun k => n ⟨⟨y, mu, mv⟩, k, rfl⟩), by
    rintro ⟨y, hy, rfl⟩ h
    exact hy ((U.pairing_zero_iff hI isOpen_univ).1 (h ⟨_, y.2.1⟩ ⟨_, y.2.2⟩ rfl rfl))⟩
  exact isOpen_compl_iff.1 (this ▸ oΩ.isOpenMap_subtype_val _ (isOpen_compl_singleton.preimage cF))
theorem b0_fr (M : MarkedGroupWithDouble p) : ∃ N : OpenNormalSubgroup M.Q, ∀ O : Subgroup M.Q, O.Normal → O ≤ N.toSubgroup → ∀ H : Subgroup M.Q, IsOpen (H : Set M.Q) → H ⊔ O = ⊤ → H = ⊤ := by
  obtain ⟨-, -, ci, -, cr, ri, -⟩ := M.dbl
  have cF := U.subgroup_condition_frattiniSubgroupOf (Y := M.Y) (V := ⊤) ⟨isOpen_univ, fun _ _ _ _ => trivial⟩
  refine ⟨⟨⟨(U.frattiniSubgroupOf ⊤).comap M.i, cF.1.preimage ci⟩, (C.normal_of_Cr cF).comap _⟩, fun O nO le H oH top => ?_⟩
  have K : H.comap M.r = ⊤ := U.eq_top_of_isClosed_of_fills_frattini_quotient _ ((H.comap M.r).isClosed_of_isOpen (oH.preimage cr)) fun j => by
    have : M.r (Sum.elim M.Y.a M.Y.b j) ∈ (↑(H ⊔ O) : Set M.Q) := top ▸ trivial
    rw [Subgroup.mul_normal] at this
    obtain ⟨a, ha, b, hb, e⟩ := Set.mem_mul.1 this
    refine ⟨Sum.elim M.Y.a M.Y.b j * (M.i b)⁻¹, ?_, fun f hf => ?_⟩
    · show M.r _ ∈ H
      rw [map_mul, map_inv, ri, ← e, mul_inv_cancel_right]
      exact ha
    · have hb' : M.i b ∈ U.frattiniSubgroupOf ⊤ := le hb
      rw [hf.2.2 _ trivial _ trivial, (inv_mem hb').2 f hf, add_zero]
  exact eq_top_iff.2 fun q _ => by
    have : M.i q ∈ H.comap M.r := K ▸ trivial
    simpa [ri] using this
end ProPGrothendieck.SO.M
