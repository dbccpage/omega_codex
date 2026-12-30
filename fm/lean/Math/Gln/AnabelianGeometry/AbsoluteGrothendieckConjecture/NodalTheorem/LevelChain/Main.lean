import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.LevelChain.LevelFields
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.LevelChain.HigherLevel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.LevelGroups.LevelGroups

namespace AbsoluteGrothendieck.ProfiniteNodalTheorem.NodalLevelChain
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ inc prj)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll FreeAll InAll IsCompatiblePrimitiveRootSystem₃ NuA IsGaloisTowerRamifiedAtCusps Mal IsOpenNormalInExtension Quo MkAll IsQuotE)
open AbsoluteGrothendieck.LevelTreeComparison (Op nz cj Im HasCharacterRank LevelVertices LevelEdges LevelCusps LevelFlags Sv Tw cE)
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E]
  {π : E →* Γ} {g n : ℕ} {α β : Fin g → π.ker} {x : Fin n → π.ker}
  (hI : In p) (hp : p ≠ 2) (hA : LevelTreeComparison.IsMarkedProfiniteSurfaceExtension p π α β x)
include hI hp hA

omit hI hp in
theorem exists_antitone_normalLevels_inter_trivial (hF : ProfiniteSurfaceGroupLocal.Fr_Cut) : ∃ N : ℕ → Subgroup π.ker, N 0 = ⊤ ∧ (∀ i : ℕ, IsOpenNormalInExtension p π (N i) ∧ N (i + 1) ≤ N i) ∧
    ∀ f : π.ker, (∀ i : ℕ, f ∈ N i) → f = 1 := by
  have := ProfiniteSurfaceGroupLocal.TowerChain.as_cpt p hA.2.1
  obtain ⟨e, he⟩ := hF _ g n α β x hA.2.2.2.1 hA.2.2.2.2.2.1
  obtain ⟨U, u1, u2⟩ := ProfiniteSurfaceGroupLocal.TowerChain.as_seq e he
  have : ∀ i : ℕ, ∃ W : Subgroup π.ker, IsOpenNormalInExtension p π W ∧ W ≤ U i := fun i => by
    obtain ⟨O, o1, o2⟩ := isOpen_induced_iff.1 (u1 i)
    obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o1
      (show ((1 : π.ker) : E) ∈ O from (Set.ext_iff.1 o2 1).2 (U i).one_mem)
    refine ⟨W.toSubgroup.subgroupOf π.ker, ⟨W.isOpen.preimage continuous_subtype_val, fun e u hu => ?_⟩,
      fun u hu => (Set.ext_iff.1 o2 u).1 (hW hu)⟩
    exact W.isNormal'.conj_mem _ hu e
  choose W w1 w2 using this
  let N : ℕ → Subgroup π.ker := fun i => Nat.rec ⊤ (fun j A => A ⊓ W j) i
  refine ⟨N, rfl, fun i => ⟨?_, inf_le_left⟩, fun f hf => u2 f fun i => w2 i (hf (i + 1)).2⟩
  induction i with
  | zero => exact ⟨isOpen_univ, fun _ _ _ => trivial⟩
  | succ i ih => exact ⟨ih.1.inter (w1 i).1, fun e u hu => ⟨ih.2 e u hu.1, (w1 i).2 e u hu.2⟩⟩
theorem level_le_of_chainLiesOver {N N' : Subgroup π.ker} (h' : IsOpenNormalInExtension p π N') (hl : N' ≤ N) {k : ℕ} {S : Sk k n}
    {V V' : Fin (S.r + 1) → Subgroup π.ker} {X X' : GraphFlag k n → Subgroup π.ker} {t t' : Fin k → π.ker} {L L' : Lev π S}
    (c : Fam π x N S.vx V X t) (c' : Fam π x N' S.vx V' X' t') (o : ChainLiesOver π N V V' X X' t t')
    (a : IsLevelOfStabilisers π x L N V X t) (a' : IsLevelOfStabilisers π x L' N' V' X' t') : L.IsQuotientLevel L' := by
  refine ⟨by rw [a.1, a'.1]; exact pResidual_mono₂ p hl, fun v => by rw [a.1, (a.2.2.2 v).1, (a'.2.2.2 v).1, (o.1 v).2],
    fun b => by rw [a.1, a.2.1, a'.2.1, (o.2.1 b).2], fun e => ?_, fun v => ?_⟩
  · rw [a.2.2.1, a'.2.2.1]
    exact Subgroup.mem_sup_right (a.1 ▸ o.2.2 e)
  · obtain ⟨-, b1, ac, b2, b3⟩ := a.2.2.2 v
    obtain ⟨d0, d1, ac', d2, d3⟩ := a'.2.2.2 v
    obtain ⟨i, i1, i2⟩ := hI.towerComparison₄ hp Γ E π g n α β x hA N N' _ _ h'.1 hl (le_normalizer_deeperLevel h' N) (c.vt v) (c'.vt v) (o.1 v).1
      _ ac _ ac' b2 d2
    refine ⟨i, fun e e' z d => ?_, fun z d => (i2 z).2 fun u γ hu e => ?_⟩
    · rw [b3 e ⟨e.1, b1 ▸ e.2⟩ rfl, d3 e' ⟨e'.1, d1 ▸ e'.2⟩ rfl]
      exact i1 _ _ d z
    · have u1 : u ∈ L'.D v := by
        rw [d0, mem_normaliser_iff_conjugate_eq]
        ext w
        have := ((mem_extensionNormalizer_iff _ _).1 γ.2.2 (u⁻¹ * w * u)).trans (by rw [e, conjNormal_coe_ker_apply])
        rw [mem_conjugate_iff, this]
        simp [mul_assoc]
      rw [← d3 (inclusionToNormalizer π (L'.D v) ⟨u, u1⟩) γ e.symm]
      exact d ⟨u, u1⟩ (a.1 ▸ hu)
end

section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E]
  {π : E →* Γ} {g n : ℕ} {α β : Fin g → π.ker} {x : Fin n → π.ker}
  (hI : In p) (hp : p ≠ 2) (hA : LevelTreeComparison.IsMarkedProfiniteSurfaceExtension p π α β x)
include hI hp hA
theorem exists_levels_of_stabilisers_along_chain (hM : ProfiniteSurfaceGroupLocal.Mal_Cut p) (hF : ProfiniteSurfaceGroupLocal.Fr_Cut) :
    ∃ (k : ℕ) (S : Sk k n) (L : ℕ → Lev π S) (N : ℕ → Subgroup π.ker), S.IsHyperbolicOfGenus g ∧
      (∀ i : ℕ, (L i).IsGroupData x ∧ (L i).IsFieldData ∧ (L i).IsQuotientLevel (L (i + 1))) ∧ (∀ f : π.ker, (∀ i : ℕ, f ∈ (L i).R) → f = 1) ∧
      (∀ i : ℕ, IsOpenNormalInExtension p π (N i) ∧ N (i + 1) ≤ N i) ∧ (∀ f : π.ker, (∀ i : ℕ, f ∈ N i) → f = 1) ∧
      ∀ i : ℕ, ∃ (V : Fin (S.r + 1) → Subgroup π.ker) (X : GraphFlag k n → Subgroup π.ker) (t : Fin k → π.ker),
        Fam π x (N i) S.vx V X t ∧ IsLevelOfStabilisers π x (L i) (N i) V X t := by
  obtain ⟨N, n0, n1, n2⟩ := exists_antitone_normalLevels_inter_trivial hA hF
  obtain ⟨k, S, V0, X0, t0, s1, s2, s3⟩ := baseLevel_of_malnormality hM hI hp Γ E π g n α β x hA
  let T : ℕ → Type := fun i => {d : (Fin (S.r + 1) → Subgroup π.ker) × (GraphFlag k n → Subgroup π.ker) × (Fin k → π.ker) //
    Fam π x (N i) S.vx d.1 d.2.1 d.2.2 ∧ Rks π S d.1}
  have step : ∀ (i : ℕ) (d : T i), ∃ d' : T (i + 1), ChainLiesOver π (N i) d.1.1 d'.1.1 d.1.2.1 d'.1.2.1 d.1.2.2 d'.1.2.2 := by
    intro i d
    obtain ⟨V', X', t', c, o⟩ := higherLevel_statement hI hp Γ E π g n α β x k S.r S.vx (N i) (N (i + 1)) _ _ _ hA (n1 i).1
      (n1 (i + 1)).1 (n1 i).2 d.2.1
    refine ⟨⟨(V', X', t'), c, fun v => ?_⟩, o⟩
    have e : Im p ⊤ (V' v) = Im p ⊤ (d.1.1 v) := by
      rw [Im, Im, top_inf_eq, top_inf_eq, ← (o.1 v).2, sup_assoc, sup_eq_right.2 (pResidual_mono₂ p le_top)]
    show HasCharacterRank p _ (Im p ⊤ (V' v)) _
    rw [e]; exact d.2.2 v
  choose st hst using step
  let D : ∀ i : ℕ, T i := fun i => Nat.rec ⟨(V0, X0, t0), by rw [n0]; exact s2, s3⟩ st i
  choose L l1 l2 using fun i : ℕ => levelFields_statement hI hp Γ E π g n α β x k S (N i) _ _ _ hA (n1 i).1 s1.2 (D i).2.1 (D i).2.2
  refine ⟨k, S, L, N, s1, fun i => ⟨LevelGroups.levelGroups_statement p hI hp Γ E π g n α β x k S (N i) _ _ _ _ hA (n1 i).1 (D i).2.1 (l1 i), l2 i,
    level_le_of_chainLiesOver hI hp hA (n1 (i + 1)).1 (n1 i).2 (D i).2.1 (D (i + 1)).2.1 (hst i (D i)) (l1 i) (l1 (i + 1))⟩,
    fun f hf => n2 f fun i => proPResidual_le_self p _ ((l1 i).1 ▸ hf i), n1, n2, fun i => ⟨_, _, _, (D i).2.1, l1 i⟩⟩
end

theorem chainOfLevels_of_malnormality_of_freeness {p : ℕ} [Fact p.Prime] (hI : In p) (hM : ProfiniteSurfaceGroupLocal.Mal_Cut p) (hF : ProfiniteSurfaceGroupLocal.Fr_Cut) : ChainStatement p := by
  intro hp Γ E _ _ _ _ _ _ π g n α β x hA
  obtain ⟨k, S, L, -, a1, a2, a3, -⟩ := exists_levels_of_stabilisers_along_chain hI hp hA hM hF
  exact ⟨k, S, L, a1, a2, a3⟩

end
end AbsoluteGrothendieck.ProfiniteNodalTheorem.NodalLevelChain
