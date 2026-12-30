import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.LevelChain.VerticesAndFlags
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.LevelGroups.TreeConnected

namespace AbsoluteGrothendieck.ClosedProfiniteNodalTheorem.NodalLevelChain₂
open AbsoluteGrothendieck.ProfiniteNodalTheorem AbsoluteGrothendieck.ProfiniteNodalTheorem.NodalLevelChain AbsoluteGrothendieck.ProfiniteNodalTheorem.LevelGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ inc prj)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll FreeAll InAll IsCompatiblePrimitiveRootSystem₃ NuA IsGaloisTowerRamifiedAtCusps Mal IsOpenNormalInExtension Quo MkAll IsQuotE)
open AbsoluteGrothendieck.LevelTreeComparison (Op nz cj Im HasCharacterRank Sv cE)
open AbsoluteGrothendieck.ClosedGroupLevels (LevelVertices₂ LevelEdges₂ LevelCusps₂ LevelFlags₂ Tw)
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem isClosed_normalizer_of_isClosed₆ {V : Subgroup F} (hV : IsClosed (V : Set F)) : IsClosed (nz V : Set F) := by
  have h : (nz V : Set F) = ⋂ d ∈ V, ((fun f : F => f * d * f⁻¹) ⁻¹' V ∩ (fun f : F => f⁻¹ * d * f) ⁻¹' V) := by
    ext f
    simp only [Set.mem_iInter]
    constructor
    · intro h d hd
      refine ⟨(Subgroup.mem_normalizer_iff.1 h d).1 hd, ?_⟩
      have h1 := (Subgroup.mem_normalizer_iff.1 (inv_mem h) d).1 hd
      rwa [inv_inv] at h1
    · intro h
      refine Subgroup.mem_normalizer_iff.2 fun d => ⟨fun hd => (h d hd).1, fun hd => ?_⟩
      have h1 : f⁻¹ * (f * d * f⁻¹) * f ∈ V := (h _ hd).2
      rwa [show f⁻¹ * (f * d * f⁻¹) * f = d by group] at h1
  rw [h]
  exact isClosed_biInter fun d _ => (hV.preimage (by fun_prop)).inter (hV.preimage (by fun_prop))

theorem exists_open_subgroup_invariant_of_isLocallyConstant [CompactSpace F] {I A : Type} [Finite I] (b : I → F → A) (hb : ∀ v : I, IsLocallyConstant (b v)) :
    ∃ U : Subgroup F, IsOpen (U : Set F) ∧ ∀ u ∈ U, ∀ (v : I) (f : F), b v (u * f) = b v f := by
  let U : Subgroup F :=
    { carrier := {u : F | ∀ (v : I) (f : F), b v (u * f) = b v f}
      mul_mem' := fun {a c} ha hc v f => by rw [mul_assoc, ha, hc]
      one_mem' := fun v f => by rw [one_mul]
      inv_mem' := fun {a} ha v f => by rw [← ha, mul_inv_cancel_left] }
  refine ⟨U, U.isOpen_of_mem_nhds (g := 1) ?_, fun u hu => hu⟩
  refine Filter.eventually_all.2 fun v => ?_
  have h := (isCompact_univ (X := F)).eventually_forall_of_forall_eventually (x₀ := (1 : F))
    (P := fun u f : F => b v (u * f) = b v f) fun y _ => by
      have h1 : IsLocallyConstant fun z : F × F => b v (z.1 * z.2) := (hb v).comp_continuous continuous_mul
      have h2 : IsLocallyConstant fun z : F × F => b v z.2 := (hb v).comp_continuous continuous_snd
      exact (h1.prodMk h2 {q : A × A | q.1 = q.2}).mem_nhds (show b v (1 * y) = b v y by rw [one_mul])
  exact h.mono fun u hu f => hu f trivial
end

variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* Γ}

theorem onto_normalizer_of_conj_eq (e : E) (f : π.ker) {A B : Subgroup π.ker} (h : cE π e A = cj f B) :
    Onto (MulAut.conjNormal e) f (nz A) (nz B) := fun d => by
  rw [← mem_conjugate_iff, ← normaliser_conjugate, ← h, Subgroup.mem_normalizer_iff, Subgroup.mem_normalizer_iff,
    (MulAut.conjNormal e : MulAut π.ker).surjective.forall (p := fun w => w ∈ cE π e A ↔ _)]
  refine forall_congr' fun w => ?_
  rw [← map_inv, ← map_mul, ← map_mul, conjNormal_mem_conjSubgroup_iff, conjNormal_mem_conjSubgroup_iff]

variable [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {g n k r : ℕ} {α β : Fin g → π.ker}
  {x : Fin n → π.ker} (hI : In p) (hp : p ≠ 2) (hA : HasCofinalNodeLevels p π α β x) {N : Subgroup π.ker} (h : IsOpenNormalInExtension p π N)
  {vx : GraphFlag k n → Fin (r + 1)} {V : Fin (r + 1) → Subgroup π.ker} {X : GraphFlag k n → Subgroup π.ker} {t : Fin k → π.ker}
  (hF : Fam π x N vx V X t)
include hI hp hA h hF

theorem leg_group_mem_cusps (j : Fin n) : X (Sum.inr j) ∈ LevelCusps₂ π x N := by
  obtain ⟨f, hf⟩ := hF.cu j
  rw [hf]
  exact ((hI.one hp Γ E π g n α β x hA N h.1).2.2.2.2.2.2.1 j f).1

theorem flag_group_mem_flags (b : GraphFlag k n) : X b ∈ LevelFlags₂ π x N := by
  rcases b with ⟨e, s⟩ | j
  · exact Or.inl (hF.ed e s)
  · exact Or.inr (leg_group_mem_cusps hI hp hA h hF j)

theorem vertex_eq_and_mem_normalizer_of_conj_eq {v w : Fin (r + 1)} {f f' : π.ker} (e : cj f (V v) = cj f' (V w)) : v = w ∧ f'⁻¹ * f ∈ nz (V w) := by
  obtain rfl : v = w := (hF.allV _ (conj_mem_vertices hI hp hA h f (hF.vt v))).unique ⟨f, rfl⟩ ⟨f', e⟩
  exact ⟨rfl, (mem_normaliser_iff_conjugate_eq _ _).2 (by rw [conjugate_mul₃, e, conjugate_inv_conjugate])⟩

theorem rigD_normalizer : NoInclusionsBetweenVertexGroups fun v : Fin (r + 1) => nz (V v) := fun v w f hf => by
  have h1 := conj_mem_vertices hI hp hA h f (hF.vt w)
  have h2 : V v ≤ cj f (V w) := by
    rw [← (isClosed_and_inf_normalizer_eq_of_vertex_or_flag hI hp hA h.1 (Or.inl h1)).2.2.2, normaliser_conjugate]
    exact le_inf (isClosed_and_inf_normalizer_eq_of_vertex_or_flag hI hp hA h.1 (Or.inl (hF.vt v))).2.2.1 fun d hd =>
      (mem_conjugate_iff _ _ _).2 (hf d (Subgroup.le_normalizer hd))
  have h3 := ((hI.one hp Γ E π g n α β x hA N h.1).2.1 _ (hF.vt v)).2 _ h1 h2
  have h4 := vertex_eq_and_mem_normalizer_of_conj_eq hI hp hA h hF ((conjugate_one₂ (V v)).trans h3)
  rw [mul_one, inv_mem_iff] at h4
  exact h4

theorem perm_normalizer : Perm π vx (fun v : Fin (r + 1) => nz (V v)) fun b : GraphFlag k n => nz (X b) := fun e b => by
  obtain ⟨b', ⟨f, h1, h2⟩, -⟩ := hF.allF _ (conjExtension_mem_vertices hI hp hA h e (hF.vt (vx b))) _
    (conjExtension_mem_flags hI hp hA h e (flag_group_mem_flags hI hp hA h hF b)) (Subgroup.map_mono (hF.le b))
  exact ⟨b', f, onto_normalizer_of_conj_eq e f h1, onto_normalizer_of_conj_eq e f h2⟩

end
end AbsoluteGrothendieck.ClosedProfiniteNodalTheorem.NodalLevelChain₂
