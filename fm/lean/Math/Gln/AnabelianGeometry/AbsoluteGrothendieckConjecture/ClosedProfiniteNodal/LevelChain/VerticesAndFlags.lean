import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.NodalIntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.LevelChain.ConjugatesNormalisers

namespace AbsoluteGrothendieck.ClosedProfiniteNodalTheorem.NodalLevelChain₂
open AbsoluteGrothendieck.ProfiniteNodalTheorem AbsoluteGrothendieck.ProfiniteNodalTheorem.NodalLevelChain
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ inc prj)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll FreeAll InAll IsCompatiblePrimitiveRootSystem₃ NuA IsGaloisTowerRamifiedAtCusps Mal IsOpenNormalInExtension Quo MkAll IsQuotE)
open AbsoluteGrothendieck.LevelTreeComparison (Op nz cj Im HasCharacterRank Sv cE)
open AbsoluteGrothendieck.ClosedGroupLevels (LevelVertices₂ LevelEdges₂ LevelCusps₂ LevelFlags₂ Tw)
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E]
  {π : E →* Γ} {g n : ℕ} {α β : Fin g → π.ker} {x : Fin n → π.ker}
  (hI : In p) (hp : p ≠ 2) (hA : HasCofinalNodeLevels p π α β x)
include hI hp hA

theorem conjExtension_mem_vertices {N V : Subgroup π.ker} (h : IsOpenNormalInExtension p π N) (e : E) (hV : V ∈ LevelVertices₂ π x N) : cE π e V ∈ LevelVertices₂ π x N := by
  have := ((hI.lvl hp Γ E π g n α β x hA N h.1).2.2.2 e V).1 hV
  rwa [conjSubgroup_eq_self_of_normalLevel h] at this
theorem conjExtension_mem_edges {N V : Subgroup π.ker} (h : IsOpenNormalInExtension p π N) (e : E) (hV : V ∈ LevelEdges₂ π x N) : cE π e V ∈ LevelEdges₂ π x N := by
  have := ((hI.lvl hp Γ E π g n α β x hA N h.1).2.2.2 e V).2.1 hV
  rwa [conjSubgroup_eq_self_of_normalLevel h] at this
theorem conjExtension_mem_cusps {N V : Subgroup π.ker} (h : IsOpenNormalInExtension p π N) (e : E) (hV : V ∈ LevelCusps₂ π x N) : cE π e V ∈ LevelCusps₂ π x N := by
  have := ((hI.lvl hp Γ E π g n α β x hA N h.1).2.2.2 e V).2.2 hV
  rwa [conjSubgroup_eq_self_of_normalLevel h] at this
theorem conjExtension_mem_flags {N V : Subgroup π.ker} (h : IsOpenNormalInExtension p π N) (e : E) (hV : V ∈ LevelFlags₂ π x N) : cE π e V ∈ LevelFlags₂ π x N :=
  hV.imp (conjExtension_mem_edges hI hp hA h e) (conjExtension_mem_cusps hI hp hA h e)
theorem conj_mem_vertices {N V : Subgroup π.ker} (h : IsOpenNormalInExtension p π N) (f : π.ker) (hV : V ∈ LevelVertices₂ π x N) : cj f V ∈ LevelVertices₂ π x N :=
  extensionConj_eq_conjSubgroup f V ▸ conjExtension_mem_vertices hI hp hA h f hV
theorem conj_mem_edges {N V : Subgroup π.ker} (h : IsOpenNormalInExtension p π N) (f : π.ker) (hV : V ∈ LevelEdges₂ π x N) : cj f V ∈ LevelEdges₂ π x N :=
  extensionConj_eq_conjSubgroup f V ▸ conjExtension_mem_edges hI hp hA h f hV
theorem conj_mem_flags {N V : Subgroup π.ker} (h : IsOpenNormalInExtension p π N) (f : π.ker) (hV : V ∈ LevelFlags₂ π x N) : cj f V ∈ LevelFlags₂ π x N :=
  extensionConj_eq_conjSubgroup f V ▸ conjExtension_mem_flags hI hp hA h f hV
theorem isClosed_and_inf_normalizer_eq_of_vertex_or_flag {N V : Subgroup π.ker} (h : IsOpen (N : Set π.ker)) (hV : V ∈ LevelVertices₂ π x N ∨ V ∈ LevelFlags₂ π x N) :
    IsClosed (V : Set π.ker) ∧ Op p N < V ∧ V ≤ N ∧ N ⊓ nz V = V := (hI.one hp Γ E π g n α β x hA N h).1 V hV
theorem exists_other_end_of_edge₂ {N C V : Subgroup π.ker} (h : IsOpen (N : Set π.ker)) (hC : C ∈ LevelEdges₂ π x N) (hV : V ∈ LevelVertices₂ π x N)
    (hl : C ≤ V) : ∃ W : Subgroup π.ker, ClosedGroupLevels.Ends π x N C V W ∧ ∀ W' ∈ LevelVertices₂ π x N, C ≤ W' → W' = V ∨ W' = W := by
  obtain ⟨V1, a1, V2, a2, a3, a4, a5, a6⟩ := (hI.one hp Γ E π g n α β x hA N h).2.2.2.2.1 C hC
  have key : ∀ W' ∈ LevelVertices₂ π x N, C ≤ W' → W' = V1 ∨ W' = V2 := fun W' b1 b2 =>
    a6 W' b1 (by rw [inf_eq_left.2 b2]; exact (isClosed_and_inf_normalizer_eq_of_vertex_or_flag hI hp hA h (Or.inr (Or.inl hC))).2.1.ne')
  rcases key V hV hl with rfl | rfl
  · exact ⟨V2, ⟨hC, a1, a2, a3, a4, a5⟩, key⟩
  · exact ⟨V1, ⟨hC, a2, a1, a3.symm, a5, a4⟩, fun W' b1 b2 => (key W' b1 b2).symm⟩
theorem vertex_eq_of_cusp_le {N C V W : Subgroup π.ker} (h : IsOpen (N : Set π.ker)) (hC : C ∈ LevelCusps₂ π x N) (hV : V ∈ LevelVertices₂ π x N)
    (hW : W ∈ LevelVertices₂ π x N) (hl : C ≤ V) (hl' : C ≤ W) : V = W := by
  obtain ⟨V1, -, -, a6⟩ := (hI.one hp Γ E π g n α β x hA N h).2.2.2.2.2.1 C hC
  have key : ∀ W' ∈ LevelVertices₂ π x N, C ≤ W' → W' = V1 := fun W' b1 b2 =>
    a6 W' b1 (by rw [inf_eq_left.2 b2]; exact (isClosed_and_inf_normalizer_eq_of_vertex_or_flag hI hp hA h (Or.inr (Or.inr hC))).2.1.ne')
  rw [key V hV hl, key W hW hl']
theorem not_mem_edges_and_cusps₂ {N C : Subgroup π.ker} (h : IsOpen (N : Set π.ker)) (h1 : C ∈ LevelEdges₂ π x N) (h2 : C ∈ LevelCusps₂ π x N) : False :=
  Set.disjoint_left.1 (hI.one hp Γ E π g n α β x hA N h).2.2.1 h1 h2
theorem not_mem_vertices_and_flags₂ {N C : Subgroup π.ker} (h : IsOpen (N : Set π.ker)) (h1 : C ∈ LevelVertices₂ π x N) (h2 : C ∈ LevelFlags₂ π x N) : False :=
  ((hI.one hp Γ E π g n α β x hA N h).2.1 C h1).1 h2

variable {N N' : Subgroup π.ker} (h : IsOpenNormalInExtension p π N) (h' : IsOpenNormalInExtension p π N') (hl : N' ≤ N)
include h h' hl
omit hI hp hA h hl in
theorem subgroup_le_normalizer_level (A : Subgroup π.ker) : A ≤ nz N' := fun a _ => (mem_normaliser_iff_conjugate_eq a N').2 (conjSubgroup_eq_self_of_normal a (ProfiniteSurfaceGroupLocal.TowerChain.as_normal p h'))
omit h in
theorem image_mem_vertices_and_relIndex_mul_rank : (∀ C' V1 V2 : Subgroup π.ker, ClosedGroupLevels.Ends π x N' C' V1 V2 →
    ClosedGroupLevels.Ends π x N (Im p N C') (Im p N V1) (Im p N V2)) ∧
    ∀ V' ∈ LevelVertices₂ π x N', Im p N V' ∈ LevelVertices₂ π x N ∧ ∀ de de' : ℕ, HasCharacterRank p (Op p N) (Im p N V') (de + 1) →
      HasCharacterRank p (Op p N') V' (de' + 1) → V'.relIndex (N ⊓ nz V') * de = de' :=
  hI.un hp Γ E π g n α β x hA N N' h'.1 hl (subgroup_le_normalizer_level h' N) fun V' a _ s _ b =>
    hI.f hp Γ E π g n α β x hA N' h'.1 V' a s trivial b
omit h in
theorem exists_conj_of_vertex_image_eq {V' V'' : Subgroup π.ker} (a1 : V' ∈ LevelVertices₂ π x N') (a2 : V'' ∈ LevelVertices₂ π x N') (e : Im p N V'' = Im p N V') :
    ∃ o ∈ Op p N, V'' = cj o V' :=
  ((((hI.cmp hp Γ E π g n α β x hA N N' h'.1 hl (subgroup_le_normalizer_level h' N)).2.2.2.2 _
    ((image_mem_vertices_and_relIndex_mul_rank hI hp hA h' hl).2 V' a1).1).2.1 V' a1 rfl).1) V'' a2 e
theorem exists_flag_over_flag₂ {V' X : Subgroup π.ker} (a1 : V' ∈ LevelVertices₂ π x N') (a2 : X ∈ LevelFlags₂ π x N) (a3 : X ≤ Im p N V') :
    ∃ X' ∈ LevelFlags₂ π x N', X' ≤ V' ∧ Im p N X' = X := by
  have hu := (image_mem_vertices_and_relIndex_mul_rank hI hp hA h' hl).2
  obtain ⟨m, A, B, X', c, -⟩ := ((hI.cmp hp Γ E π g n α β x hA N N' h'.1 hl (subgroup_le_normalizer_level h' N)).2.2.2.2 _
    (hu V' a1).1).2.2 X a2 a3
  obtain ⟨o, ho, e⟩ := exists_conj_of_vertex_image_eq hI hp hA h' hl (c.vt 0) a1 c.fst.symm
  have hoX : cj o X = X := conjugate_eq_self_of_mem ((isClosed_and_inf_normalizer_eq_of_vertex_or_flag hI hp hA h.1 (Or.inr a2)).2.1.le ho)
  have fin : ∀ Y ∈ LevelFlags₂ π x N', Y ≤ A 0 → Im p N Y = X → ∃ X' ∈ LevelFlags₂ π x N', X' ≤ V' ∧ Im p N X' = X :=
    fun Y b1 b2 b3 => ⟨cj o Y, conj_mem_flags hI hp hA h' o b1, e ▸ conjugate_mono₂ o b2, by rw [levelImage_conj h, b3, hoX]⟩
  rcases m with _ | m
  · rcases a2 with a2 | a2
    · exact absurd rfl (c.lastE a2).1
    · exact fin X' (Or.inr (c.lastC a2).2.1) (c.lastC a2).2.2.1 (c.lastC a2).2.2.2
  · exact fin (B 0) (Or.inl (c.ed 0).1) (c.ed 0).2.1 (c.ed 0).2.2.2.2
theorem image_mem_edges_and_le {V' X' : Subgroup π.ker} (a1 : V' ∈ LevelVertices₂ π x N') (a2 : X' ∈ LevelEdges₂ π x N') (a3 : X' ≤ V') :
    Im p N X' ∈ LevelEdges₂ π x N ∧ Im p N X' ≤ Im p N V' := by
  obtain ⟨W, e, -⟩ := exists_other_end_of_edge₂ hI hp hA h'.1 a2 a1 a3
  have := (image_mem_vertices_and_relIndex_mul_rank hI hp hA h' hl).1 _ _ _ e
  exact ⟨this.1, this.2.2.2.2.1⟩
theorem image_mem_cusps {X' : Subgroup π.ker} (a2 : X' ∈ LevelCusps₂ π x N') : Im p N X' ∈ LevelCusps₂ π x N :=
  (hI.cmp hp Γ E π g n α β x hA N N' h'.1 hl (subgroup_le_normalizer_level h' N)).2.2.1 X' a2
theorem image_mem_flags_and_le {V' X' : Subgroup π.ker} (a1 : V' ∈ LevelVertices₂ π x N') (a2 : X' ∈ LevelFlags₂ π x N') (a3 : X' ≤ V') :
    Im p N X' ∈ LevelFlags₂ π x N ∧ Im p N X' ≤ Im p N V' := by
  rcases a2 with a2 | a2
  · exact ⟨Or.inl (image_mem_edges_and_le hI hp hA h h' hl a1 a2 a3).1, (image_mem_edges_and_le hI hp hA h h' hl a1 a2 a3).2⟩
  · refine ⟨Or.inr (image_mem_cusps hI hp hA h h' hl a2), sup_le_sup_right (inf_le_inf_left _ fun s hs => ?_) _⟩
    refine (mem_normaliser_iff_conjugate_eq s V').2 (vertex_eq_of_cusp_le hI hp hA h'.1 a2 (conj_mem_vertices hI hp hA h' s a1) a1 ?_ a3)
    rw [← (mem_normaliser_iff_conjugate_eq s X').1 hs]; exact conjugate_mono₂ s a3
theorem exists_conj_of_vertex_flag_image_eq {V1 X1 V2 X2 : Subgroup π.ker} (a1 : V1 ∈ LevelVertices₂ π x N') (a2 : X1 ∈ LevelFlags₂ π x N') (a3 : X1 ≤ V1)
    (b1 : V2 ∈ LevelVertices₂ π x N') (b2 : X2 ∈ LevelFlags₂ π x N') (b3 : X2 ≤ V2) (eV : Im p N V2 = Im p N V1)
    (eX : Im p N X2 = Im p N X1) : ∃ o ∈ Op p N, V2 = cj o V1 ∧ X2 = cj o X1 := by
  have hc := hI.cmp hp Γ E π g n α β x hA N N' h'.1 hl (subgroup_le_normalizer_level h' N)
  have hu := image_mem_vertices_and_relIndex_mul_rank hI hp hA h' hl
  rcases a2 with a2 | a2 <;> rcases b2 with b2 | b2
  · have hX := image_mem_edges_and_le hI hp hA h h' hl a1 a2 a3
    obtain ⟨m, A, B, X', -, c⟩ := (hc.2.2.2.2 _ (hu.2 V1 a1).1).2.2 _ (Or.inl hX.1) hX.2
    have mk : ∀ V X : Subgroup π.ker, V ∈ LevelVertices₂ π x N' → X ∈ LevelEdges₂ π x N' → X ≤ V → Im p N V = Im p N V1 →
        Im p N X = Im p N X1 → ∃ W : Subgroup π.ker,
          ClosedGroupLevels.Chain π x N N' (Im p N V1) (Im p N X1) 1 ![V, W] ![X] ⊥ := fun V X c1 c2 c3 c4 c5 => by
      obtain ⟨W, e, -⟩ := exists_other_end_of_edge₂ hI hp hA h'.1 c2 c1 c3
      have e' := hu.1 _ _ _ e
      rw [c4, c5] at e'
      refine ⟨W, ⟨?_, ?_, fun i j _ _ _ => Subsingleton.elim i j, c4, ?_, fun _ => ?_, fun d => ?_⟩⟩
      · exact Fin.forall_fin_two.2 ⟨c1, e.2.2.1⟩
      · exact Fin.forall_fin_one.2 ⟨c2, c3, e.2.2.2.2.2, e.2.2.2.1, c5⟩
      · exact Fin.forall_fin_two.2 ⟨fun d => absurd rfl d, fun _ d => absurd rfl d⟩
      · exact ⟨one_ne_zero, rfl, e'.2.2.1, e'.2.2.2.1.symm, e'.2.2.2.2.2⟩
      · exact (not_mem_edges_and_cusps₂ hI hp hA h.1 hX.1 d).elim
    obtain ⟨W1, c1⟩ := mk V1 X1 a1 a2 a3 rfl rfl
    obtain ⟨W2, c2⟩ := mk V2 X2 b1 b2 b3 eV eX
    obtain ⟨rfl, -, d0, -⟩ := c _ _ _ _ c1
    obtain ⟨_, -, f0, -⟩ := c _ _ _ _ c2
    obtain ⟨o1, d1, d3, d2, -⟩ := d0 0
    obtain ⟨o2, f1, f3, f2, -⟩ := f0 0
    have g1 : V1 = cj o1 (A 0) := d2
    have g2 : X1 = cj o1 (B 0) := d3
    have g3 : V2 = cj o2 (A 0) := f2
    have g4 : X2 = cj o2 (B 0) := f3
    exact ⟨o2 * o1⁻¹, mul_mem f1 (inv_mem d1), by rw [conjugate_mul₃, g1, conjugate_inv_conjugate, g3], by rw [conjugate_mul₃, g2, conjugate_inv_conjugate, g4]⟩
  · exact (not_mem_edges_and_cusps₂ hI hp hA h.1 (image_mem_edges_and_le hI hp hA h h' hl a1 a2 a3).1 (eX ▸ image_mem_cusps hI hp hA h h' hl b2)).elim
  · exact (not_mem_edges_and_cusps₂ hI hp hA h.1 (image_mem_edges_and_le hI hp hA h h' hl b1 b2 b3).1 (eX ▸ image_mem_cusps hI hp hA h h' hl a2)).elim
  · obtain ⟨o, ho, e⟩ := hc.2.2.2.1 X1 a2 X2 b2 eX.symm
    exact ⟨o, ho, vertex_eq_of_cusp_le hI hp hA h'.1 b2 b1 (conj_mem_vertices hI hp hA h' o a1) b3 (e ▸ conjugate_mono₂ o a3), e⟩

end
end AbsoluteGrothendieck.ClosedProfiniteNodalTheorem.NodalLevelChain₂
