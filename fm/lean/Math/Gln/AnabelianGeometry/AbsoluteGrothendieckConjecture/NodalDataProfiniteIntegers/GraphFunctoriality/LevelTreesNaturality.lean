import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.GraphFunctoriality.CorrespondingLevels
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Main

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.LevelTreeComparison AbsoluteGrothendieck.LevelTreeComparison.Ba AbsoluteGrothendieck.LevelTreeComparison.Lv AbsoluteGrothendieck.CrossedProductTowers.CP AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag IsPadicPower₄ as_symm_cont cyc_eq_of_padicPower_unit as_max as_cusp)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {Γ Γ' : Subgroup (padicAbsGaloisGroup p)} {E E' : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] [Group E'] [TopologicalSpace E']
  [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E'] [TotallyDisconnectedSpace E'] {π : E →* Γ} {π' : E' →* Γ'}
  [CompactSpace π.ker] [CompactSpace π'.ker] {n : ℕ} {x : Fin n → π.ker} {x' : Fin n → π'.ker}
  {N : Subgroup π.ker} {N2 : Subgroup π'.ker} {Θ : E ≃* E'} {φ : π.ker ≃* π'.ker} {L : Lv x N} {L2 : Lv x' N2}
  {κ : L.F1 ≃* L2.F1} {a : ProfiniteInt₂ˣ}

theorem st_th_symm (h : ∀ y : π.ker, (φ y : E') = Θ y) (y : π'.ker) : (φ.symm y : E) = Θ.symm y :=
  Θ.injective (by rw [← h, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply])
theorem map_conjNormal_of_restrict (h : ∀ y : π.ker, (φ y : E') = Θ y) (γ : E) (d : π.ker) :
    φ (MulAut.conjNormal γ d) = MulAut.conjNormal (Θ γ) (φ d) := Subtype.ext (by
  rw [h, MulAut.conjNormal_apply, MulAut.conjNormal_apply, h, map_mul, map_mul, map_inv])

theorem st_finN (hΘ : ∀ y : π.ker, (φ y : E') = Θ y) (k : st_K φ L L2 κ) {z : L.F1} (hz : HasFiniteNormaliserOrbit π L.q z) :
    HasFiniteNormaliserOrbit π' L2.q (κ z) := by
  classical
  obtain ⟨S, hS⟩ := hz
  have k' := st_K_symm k
  refine ⟨S.image κ, fun γ hγ u u' h1 h2 => ?_⟩
  obtain ⟨s, hs, hc⟩ := hS (Θ.symm γ) ((MarkedGraphOfGroups.as_NE _ _).2 fun d => by
      rw [← st_map_mem (φ := φ), ← st_map_mem (φ := φ) (a := MulAut.conjNormal _ d), ← k.2.1, map_conjNormal_of_restrict hΘ,
        MulEquiv.apply_symm_apply]
      exact (MarkedGraphOfGroups.as_NE _ _).1 hγ _)
    ⟨_, st_K_mem k' u⟩ ⟨_, st_K_mem k' u'⟩ (by rw [k'.2.2.2 u _ rfl, h1]; simp)
    ((congrArg φ.symm h2).trans (map_conjNormal_of_restrict (st_th_symm hΘ) γ u))
  refine ⟨κ s, Finset.mem_image_of_mem _ hs, ?_⟩
  rw [k'.2.2.2 u' _ rfl] at hc
  simpa using ProPTreeDecomposition.DoubleActionExtension.conjCyc_map₂ (κ : L.F1 →* L2.F1) k.2.2.1 hc

theorem exists_level_cusp_injection (hp : p ≠ 2) (hM : MkA x x' φ a) (h : L.IsProPLevelWithTree π) (h2 : L2.IsProPLevelWithTree π') (k : st_K φ L L2 κ) :
    ∃ s : Fin L.n1 → Fin L2.n1, Function.Injective s ∧ ∀ j : Fin L.n1, ∃ f : L2.F1,
      IsPadicPower₄ p (L2.y (s j)) (Units.map (padicComponent p).toMonoidHom a : ℤ_[p]ˣ) (f⁻¹ * κ (L.y j) * f) :=
  st_sig hp hM h.1 h2.1 h2.2.1.1 h.2.2.1 h2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h2.2.2.2.1 h2.2.2.2.2.1 k

theorem st_ledge (hp : p ≠ 2) (hΘ : ∀ y : π.ker, (φ y : E') = Θ y) (hM : MkA x x' φ a) (h : L.IsProPLevelWithTree π) (h2 : L2.IsProPLevelWithTree π')
    (k : st_K φ L L2 κ) (i : Fin L.k) : ∃ i' : Fin L2.k, ConjCyc (L2.G.c i') (κ (L.G.c i)) := by
  obtain ⟨h3, h4⟩ := h.2.2.2.2.2.2.1.2.1.1 i
  refine (h2.2.2.2.2.2.2.2.2 _ (as_max κ k.2.2.1 h3) fun h5 => h4 ?_).1
    (st_finN hΘ k ((h.2.2.2.2.2.2.2.2 _ h3 h4).2 ⟨i, UniformWeights₂.conjCyc_refl₂ _⟩))
  obtain ⟨s, -, hs⟩ := exists_level_cusp_injection hp (st_mk_symm k.1 hM) h2 h (st_K_symm k)
  obtain ⟨j, ht⟩ := as_cusp (x' := fun j => L.y (s j)) (st_K_symm k).2.2.1 hs h5
  exact ⟨s j, by simpa using ht⟩

variable {g : ℕ} {α β : Fin g → π.ker}
theorem level_vertexGroup_map_eq_conj (hp : p ≠ 2) (H : ProfiniteNodalTheorem.MarkedSurfaceExtensionHypotheses p π α β x) (hΘ : ∀ y : π.ker, (φ y : E') = Θ y) (hM : MkA x x' φ a)
    (h : L.IsProPLevelWithTree π) (h2 : L2.IsProPLevelWithTree π') (k : st_K φ L L2 κ) (b : GraphFlag L.k L.n1) : ∃ (b' : GraphFlag L2.k L2.n1) (f : L2.F1),
      (L.G.D (L.G.vx b)).map κ.toMonoidHom = cj f (L2.G.D (L2.G.vx b')) := by
  have k' := st_K_symm k
  obtain ⟨s, hs, h3⟩ := exists_level_cusp_injection hp hM h h2 k
  obtain ⟨s', hs', -⟩ := exists_level_cusp_injection hp (st_mk_symm k.1 hM) h2 h k'
  have hn : L.n1 = L2.n1 := le_antisymm (by simpa using Fintype.card_le_of_injective s hs)
    (by simpa using Fintype.card_le_of_injective s' hs')
  have a1 := ProfiniteSurfaceGroupLocal.ProLQuotients.gr_num p _ g n α β x N _ L.q _ _ _ _ _ H.2.2.2.1 H.2.2.2.2.1 H.2.2.2.2.2.1 h.1 h.2.1 h.2.2.2.2.2.1
  have a2 := ProfiniteSurfaceGroupLocal.ProLQuotients.gr_num p _ g n α β x N _ L.q _ _ _ _ _ H.2.2.2.1 H.2.2.2.2.1 H.2.2.2.2.2.1 h.1 h.2.1
    (MarkedGraphOfGroups.marked_system_map_homeomorphic_iso κ.symm k'.2.2.1 k.2.2.1 h2.2.2.2.2.2.1)
  have hg : L.g1 = L2.g1 := by rw [← a1] at a2; omega
  obtain ⟨b', f, -, h4, -⟩ := exists_flag_map_vertexGroup_eq_conj (MarkedGraphOfGroups.graphPresentation_holds p) (MarkedGraphOfGroups.graphOfGroupsFunctoriality_holds p) hp κ _
    (Equiv.ofBijective s ((Fintype.bijective_iff_injective_and_card s).2 ⟨hs, by simp [hn]⟩))
    h.2.2.1 h2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 (hg ▸ h2.2.2.2.2.2.2.1) k.2.2.1 h3 (st_ledge hp hΘ hM h h2 k)
    (fun i => by
      obtain ⟨i', hi⟩ := st_ledge hp (st_th_symm hΘ) (st_mk_symm k.1 hM) h2 h k' i
      exact ⟨i', UniformWeights₂.conjCyc_symm₂ (by simpa using ProPTreeDecomposition.DoubleActionExtension.conjCyc_map₂ (κ : L.F1 →* L2.F1) k.2.2.1 hi)⟩) b
  exact ⟨b', f, h4⟩

theorem st_move (hp : p ≠ 2) {g' : ℕ} {α' β' : Fin g' → π'.ker} (H : ProfiniteNodalTheorem.MarkedSurfaceExtensionHypotheses p π α β x)
    (H' : ProfiniteNodalTheorem.MarkedSurfaceExtensionHypotheses p π' α' β' x') (hΘ : ∀ y : π.ker, (φ y : E') = Θ y) (hφ : Continuous φ) (hM : MkA x x' φ a)
    (ho : IsOpen (N2 : Set π'.ker)) (hN : N2 = N.map φ.toMonoidHom) (X : Subgroup π.ker) :
    (X ∈ LevelVertices π x N → X.map φ.toMonoidHom ∈ LevelVertices π' x' N2) ∧ (X ∈ LevelEdges π x N → X.map φ.toMonoidHom ∈ LevelEdges π' x' N2) := by
  obtain ⟨L2, h2⟩ := (levelTrees_holds p hp Γ' E' π' g' n α' β' x' H' N2 ho).2.1
  refine ⟨?_, ?_⟩
  · rintro ⟨L, h, v, f, rfl⟩
    obtain ⟨κ, k⟩ := st_kap (L := L) (L2 := L2) hφ h.1 ho h.2.1 h2.2.1 hN
    obtain ⟨b, rfl⟩ := exists_flag_at_vertex₂ h.2.2.2.2.2.2.1.1 v
    obtain ⟨b', f', h3⟩ := level_vertexGroup_map_eq_conj hp H hΘ hM h h2 k b
    exact ⟨L2, h2, _, κ f * f', by rw [← st_K_pre k, map_cj_mulEquiv, h3, cj_mul_left]⟩
  · rintro ⟨L, h, i, f, rfl⟩
    obtain ⟨κ, k⟩ := st_kap (L := L) (L2 := L2) hφ h.1 ho h.2.1 h2.2.1 hN
    obtain ⟨i', h3⟩ := st_ledge hp hΘ hM h h2 k i
    obtain ⟨f', h4⟩ := conjCyc_iff_exists_conj_eq.1 h3
    exact ⟨L2, h2, i', κ f * f', by rw [← st_K_pre k, map_cj_mulEquiv, procyclic_map_of_continuous _ k.2.2.1, cj_mul_left, ← h4]; rfl⟩

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
