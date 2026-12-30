import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.Rigidity.Coverings

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag CuspidalGraphOfGroups)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (cu PreAll)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (HasHyperbolicVertexGroups PresAll NoInclusionsBetweenVertexGroups yG)
open AbsoluteGrothendieck.NodalDataConverse (NodalGraphShape Grd)
noncomputable section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F]

theorem ful_of_cyc_eq {y z : F} (hz : ProfinitePowInjective z) (h : Cyc y = Cyc z) : ProfinitePowInjective y := fun a a' w h1 h2 => by
  obtain ⟨u, hu⟩ := exists_unit_profinitePow_of_procyclic_eq hz h
  exact (Units.mul_right_inj u).1 (hz _ _ _ (profinitePow_trans hu h1) (profinitePow_trans hu h2))

theorem conj_pow_mem_of_mem_procyclic {y z : F} {H : Subgroup F} (hH : IsClosed (H : Set F)) (h : z ∈ Cyc y) {d : F} {m : ℕ}
    (hd : d⁻¹ * y ^ m * d ∈ H) : d⁻¹ * z ^ m * d ∈ H := conj_mem_of_mem_procyclic hH (pow_mem_procyclic_pow h m) hd

theorem ful_coe_of_isClosed_subgroup {D : Subgroup F} (hD : IsClosed (D : Set F)) {y : D} (hy : ProfinitePowInjective y) : ProfinitePowInjective (y : F) := by
  have : CompactSpace D := isCompact_iff_compactSpace.1 hD.isCompact
  intro a a' w h1 h2
  obtain ⟨v, hv⟩ := exists_profinitePow y a
  obtain ⟨v', hv'⟩ := exists_profinitePow y a'
  have e1 := profinitePow_unique (profinitePow_map D.subtype continuous_subtype_val hv) h1
  have e2 := profinitePow_unique (profinitePow_map D.subtype continuous_subtype_val hv') h2
  obtain rfl : v = v' := Subtype.ext (e1.trans e2.symm)
  exact hy _ _ _ hv hv'

theorem cyc_sub {D : Subgroup F} (hD : IsClosed (D : Set F)) {y a : D} : a ∈ Cyc y ↔ (a : F) ∈ Cyc (y : F) := by
  have : CompactSpace D := isCompact_iff_compactSpace.1 hD.isCompact
  have := ProfiniteSurfaceGroupLocal.Malnormality.procyclic_map_of_continuous D.subtype continuous_subtype_val y
  exact (Subgroup.mem_map_iff_mem D.subtype_injective).symm.trans (iff_of_eq (congrArg (fun K : Subgroup F => (a : F) ∈ K) this))

theorem cyc_pi {I : Type} {y z : I → F} (h : Cyc y = Cyc z) (j : I) : Cyc (y j) = Cyc (z j) :=
  (ProfiniteSurfaceGroupLocal.Malnormality.procyclic_map_of_continuous (Pi.evalMonoidHom (fun _ : I => F) j) (continuous_apply j) y).symm.trans
    (h ▸ ProfiniteSurfaceGroupLocal.Malnormality.procyclic_map_of_continuous (Pi.evalMonoidHom (fun _ : I => F) j) (continuous_apply j) z)

variable {p : ℕ} [Fact p.Prime] {k n : ℕ} {G : CuspidalGraphOfGroups F k n} {x : Fin n → F}

theorem vertex_flagGroups_malnormal (hc : Cusp_Cut p) (hp : p ≠ 2) (hS : HasHyperbolicVertexGroups G x) (v : Fin (G.r + 1)) :
    (∀ j : Fin (G.nv v), ProfinitePowInjective (G.y (G.ev v j).1)) ∧ ∀ (j j' : Fin (G.nv v)) (m : ℕ), 0 < m → ∀ d ∈ G.D v,
      d⁻¹ * G.y (G.ev v j).1 ^ m * d ∈ Cyc (G.y (G.ev v j').1) → j' = j ∧ d ∈ Cyc (G.y (G.ev v j).1) := by
  obtain ⟨hD, h3, hA, hy⟩ := hS.1 v
  have : CompactSpace (G.D v) := isCompact_iff_compactSpace.1 hD.isCompact
  obtain ⟨h1, h2⟩ := hc hp (G.D v) _ _ _ _ _ hA h3
  have hj : ∀ j : Fin (G.nv v), Cyc (yG G v j) = Cyc (G.z v j) := cyc_pi (F := G.D v) hy
  refine ⟨fun j => ful_coe_of_isClosed_subgroup hD (y := yG G v j) (ful_of_cyc_eq (h1 j) (hj j)), fun j j' m hm d hd h => ?_⟩
  have h4 : (⟨d, hd⟩ : G.D v)⁻¹ * yG G v j ^ m * ⟨d, hd⟩ ∈ Cyc (yG G v j') :=
    (cyc_sub hD (y := yG G v j') (a := (⟨d, hd⟩ : G.D v)⁻¹ * yG G v j ^ m * (⟨d, hd⟩ : G.D v))).2 h
  obtain ⟨e, h5⟩ := h2 j j' ⟨d, hd⟩ m hm (conj_pow_mem_of_mem_procyclic (y := yG G v j) (H := Cyc (G.z v j'))
    (Subgroup.isClosed_topologicalClosure _) ((hj j).ge (grp_self _)) ((hj j').le h4))
  exact ⟨e, (cyc_sub hD (y := yG G v j) (a := ⟨d, hd⟩)).1 ((hj j).ge h5)⟩

theorem flagGroups_malnormal_and_powInjective (hc : Cusp_Cut p) (hp : p ≠ 2) (hS : HasHyperbolicVertexGroups G x) :
    (∀ (b b' : GraphFlag k n) (m : ℕ), G.vx b' = G.vx b → 0 < m → ∀ d ∈ G.D (G.vx b), d⁻¹ * G.y b ^ m * d ∈ Cyc (G.y b') →
      b' = b ∧ d ∈ Cyc (G.y b)) ∧ ∀ b : GraphFlag k n, ProfinitePowInjective (G.y b) := by
  refine ⟨fun b b' m e hm d hd h => ?_, fun b => ?_⟩
  · obtain ⟨j, hj⟩ := (G.ev (G.vx b)).surjective ⟨b, rfl⟩
    obtain ⟨j', hj'⟩ := (G.ev (G.vx b)).surjective ⟨b', e⟩
    have := (vertex_flagGroups_malnormal hc hp hS _).2 j j' m hm d hd (by rw [hj, hj']; exact h)
    rw [hj] at this
    refine ⟨?_, this.2⟩
    rw [this.1, hj] at hj'
    exact (congrArg Subtype.val hj').symm
  · obtain ⟨j, hj⟩ := (G.ev (G.vx b)).surjective ⟨b, rfl⟩
    have := (vertex_flagGroups_malnormal hc hp hS _).1 j
    rwa [hj] at this

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
