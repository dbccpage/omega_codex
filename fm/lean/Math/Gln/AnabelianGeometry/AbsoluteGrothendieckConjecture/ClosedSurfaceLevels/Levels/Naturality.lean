import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.Levels.Nodes
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.TreeAndCurves
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.CircleWithSection.Exponents

namespace AbsoluteGrothendieck.ClosedGroupLevels.Lv
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.LevelTreeComparison.Ba
open AbsoluteGrothendieck.CrossedProductTowers.CP AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {F F' : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F'] [CompactSpace F'] [T2Space F']
  [TotallyDisconnectedSpace F'] {g g' n n' k k' : ℕ} {α β : Fin g → F} {α' β' : Fin g' → F'} {x : Fin n → F}
  {x' : Fin n' → F'} {G : CuspidalGraphOfGroups F k n} {G' : CuspidalGraphOfGroups F' k' n'}

theorem exists_graphIso_natural_of_edges_conj (hp : p ≠ 2) (φ : F ≃* F') (hP : ProP p F) (hM : IsClosedProPSurfacePresentation p α β x) (hM' : IsClosedProPSurfacePresentation p α' β' x')
    (hG : G.Good p x g) (hG' : G'.Good p x' g') (hφ : Continuous φ)
    (h1 : ∀ e : Fin k, ∃ e' : Fin k', ConjCyc (G'.c e') (φ (G.c e)))
    (h2 : ∀ e' : Fin k', ∃ e : Fin k, ConjCyc (G'.c e') (φ (G.c e))) :
    ∃ (u : ℤ_[p]ˣ) (I : CuspidalGraphOfGroups.Iso G G'), G.NatBy p G' φ u I := by
  obtain ⟨rfl, hM⟩ := hM
  obtain ⟨rfl, hM'⟩ := hM'
  obtain rfl : x = NodalSurfaceGroup.nl F := funext fun j => j.elim0
  obtain rfl : x' = NodalSurfaceGroup.nl F' := funext fun j => j.elim0
  exact NodalSurfaceGroup.nodal_tree_functoriality p hp F g _ _ F' g' _ _ k k' G G' φ hP hM hM' hG hG' hφ h1 h2

theorem natural_unit_eq_of_actsOnSecondHomologyBy (hp : p ≠ 2) {φ : F ≃* F} (hP : ProP p F) (hM : IsClosedProPSurfacePresentation p α β x) (hG : G.Good p x g)
    (hφ : Continuous φ) {u u' : ℤ_[p]} {I : CuspidalGraphOfGroups.Iso G G} (h : G.NatBy p G φ u I)
    (h' : NodalSurfaceGroup.ActsOnSecondHomologyBy p (ProfiniteSurfaceLocalTheorem.tp α) (ProfiniteSurfaceLocalTheorem.tp β) φ u') : u = u' := by
  obtain ⟨rfl, hM⟩ := hM
  obtain rfl : x = NodalSurfaceGroup.nl F := funext fun j => j.elim0
  exact NodalSurfaceGroup.CircleWithSection.sh_uniq hM (NodalSurfaceGroup.nodal_link_theorem p hp F g _ _ k G φ u I hP hM hG hφ h) h'

omit [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] [CompactSpace F'] [T2Space F']
  [TotallyDisconnectedSpace F'] in
theorem exists_flag_conj_of_natural (hn : n = 0) (hn' : n' = 0) {φ : F ≃* F'} {u : ℤ_[p]} {I : CuspidalGraphOfGroups.Iso G G'} (h : G.NatBy p G' φ u I)
    (b : GraphFlag k n) : ∃ (b' : GraphFlag k' n') (f : F'), b'.isLeft = b.isLeft ∧
      (G.D (G.vx b)).map φ.toMonoidHom = cj f (G'.D (G'.vx b')) ∧ IsPadicPower₄ p (G'.y b') u (f⁻¹ * φ (G.y b) * f) := by
  obtain ⟨f, n1, n2⟩ := h
  obtain ⟨d, hd, h3⟩ := n2 b
  refine ⟨I.τ b, f (G.vx b) * d, ?_, ?_, h3⟩
  · subst hn hn'
    rcases b with a | j
    · rcases I.τ (Sum.inl a) with a' | j
      exacts [rfl, j.elim0]
    · exact j.elim0
  · rw [I.hvx b, cj_mul_left, cj_eq_self_of_mem (X := G'.D _) hd]
    ext z
    obtain ⟨z, rfl⟩ := φ.surjective z
    rw [mem_cj_iff]
    exact (Subgroup.mem_map_iff_mem φ.injective).trans (n1 _ z)

omit [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] in
theorem actsOnSecondHomologyBy_one_of_inner {a b : Fin g → (⊤ : Subgroup F)} {φ : F ≃* F} {s : F} (h : ∀ z : F, φ z = s * z * s⁻¹) :
    NodalSurfaceGroup.ActsOnSecondHomologyBy p a b φ 1 := fun l l' hl hl' => by
  have key : ∀ m : F → ℤ_[p], IsHom p ⊤ m → (fun z : F => m (φ z)) = m := fun m hm => funext fun z => by
    have h1 := hm.2 (s * z * s⁻¹) trivial s trivial
    rw [inv_mul_cancel_right, hm.2 s trivial z trivial] at h1
    rw [h]; linear_combination -h1
  rw [key l hl, key l' hl', one_mul]
end

variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} [CompactSpace π.ker]
  {g n : ℕ} {α β : Fin g → π.ker} {x : Fin n → π.ker} {N N2 : Subgroup π.ker}
variable {e : E} {L : Lv x N} {L2 : Lv x N2} {κ : L.F1 ≃* L2.F1}

theorem exists_edge_conj_image (h : LIs π L) (h2 : LIs π L2) (k : IsInducedByConj e L L2 κ) (i : Fin L.k) :
    ∃ i' : Fin L2.k, ConjCyc (L2.G.c i') (κ (L.G.c i)) := by
  obtain ⟨h3, h4⟩ := h.2.2.2.2.2.2.1.2.1.1 i
  exact (h2.2.2.2.2.2.2.2.2 _ (as_max κ k.2.1 h3) fun ⟨j, _⟩ => (j.cast h2.2.2.2.2.2.1.1).elim0).1
    (hasFiniteNormaliserOrbit_map k ((h.2.2.2.2.2.2.2.2 _ h3 h4).2 ⟨i, UniformWeights₂.conjCyc_refl₂ _⟩))

theorem exists_graphIso_natural_of_levels (hp : p ≠ 2) (h : LIs π L) (h2 : LIs π L2) (k : IsInducedByConj e L L2 κ) :
    ∃ (u : ℤ_[p]ˣ) (I : CuspidalGraphOfGroups.Iso L.G L2.G), L.G.NatBy p L2.G κ u I := by
  refine exists_graphIso_natural_of_edges_conj hp κ h.2.2.1 h.2.2.2.2.2.1 h2.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.1 k.2.1 (exists_edge_conj_image h h2 k)
    fun i => ?_
  obtain ⟨i', hi⟩ := exists_edge_conj_image h2 h k.symm i
  exact ⟨i', UniformWeights₂.conjCyc_symm₂ (by simpa using ProPTreeDecomposition.DoubleActionExtension.conjCyc_map₂ (κ : L.F1 →* L2.F1) k.2.1 hi)⟩

theorem flag_generator_image_padicPow (hN : QuotientGenusAndHomologyAction p) (hp : p ≠ 2) (H : IsClosedSurfaceWeightExtension p π α β x) (h : LIs π L) {κ : L.F1 ≃* L.F1}
    (k : IsInducedByConj e L L κ) {u : ℤ_[p]} (hu : NodalSurfaceGroup.ActsOnSecondHomologyBy p (ProfiniteSurfaceLocalTheorem.tp α) (ProfiniteSurfaceLocalTheorem.tp β) (MulAut.conjNormal e) u)
    (b : GraphFlag L.k L.n1) : ∃ (b' : GraphFlag L.k L.n1) (f : L.F1), b'.isLeft = b.isLeft ∧
      (L.G.D (L.G.vx b)).map κ.toMonoidHom = cj f (L.G.D (L.G.vx b')) ∧
      IsPadicPower₄ p (L.G.y b') u (f⁻¹ * κ (L.G.y b) * f) := by
  obtain ⟨u', I, hI⟩ := exists_graphIso_natural_of_levels hp h h k
  have h1 := (((hN _ g n α β x N _ L.q H.2.2.2.1 H.2.2.2.2.1 H.2.2.2.2.2.1 h.1 h.2.1).2 _ _ _ _ _
    h.2.2.2.2.2.1).2 (MulAut.conjNormal e) κ u (continuous_conjNormal_ker₂ π e) k.2.1
    (fun f => (congrArg (MulAut.conjNormal e f ∈ ·) k.1).to_iff.trans (conjNormal_mem_cE_iff π e)) k.2.2).1 hu
  rw [natural_unit_eq_of_actsOnSecondHomologyBy hp h.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 k.2.1 hI h1] at hI
  exact exists_flag_conj_of_natural h.2.2.2.2.2.1.1 h.2.2.2.2.2.1.1 hI b
end
end AbsoluteGrothendieck.ClosedGroupLevels.Lv
