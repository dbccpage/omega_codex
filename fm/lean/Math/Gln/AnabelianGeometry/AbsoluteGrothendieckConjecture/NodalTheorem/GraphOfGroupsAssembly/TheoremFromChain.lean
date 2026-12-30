import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.LevelChain.ConjugatesNormalisers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.FaithfulTowerSystems.GeneratorSystems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.TreeMatching.ProcyclicSubgroups

namespace AbsoluteGrothendieck.ProfiniteNodalTheorem.GraphOfGroupsLevels
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ inc prj)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll FreeAll InAll IsCompatiblePrimitiveRootSystem₃ NuA IsGaloisTowerRamifiedAtCusps Mal IsOpenNormalInExtension Quo MkAll IsQuotE)
open AbsoluteGrothendieck.LevelTreeComparison (Op nz cj Im HasCharacterRank LevelVertices LevelEdges LevelCusps LevelFlags Sv Tw cE)
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem as_cc {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {D : Subgroup F} {u u' z : D} {d : F}
    (hd : d ∈ D) (h : Onto 1 d (Cyc (u' : F)) (Cyc (u : F))) (c : Cyc u' = Cyc z) : ConjCyc u z := by
  refine ⟨⟨d, hd⟩, c.symm.trans ?_⟩
  ext w
  rw [TreeMatching.mem_procyclic_subtype_iff, TreeMatching.mem_procyclic_subtype_iff, (TreeMatching.procyclic_conj_onto_iff _ _ _).1 h]
  exact Iff.rfl

theorem as_core (hTy : TypeTheorem p) (hCur : ProfiniteSurfaceGroupLocal.Cur_Cut) (hF : ProfiniteSurfaceGroupLocal.Fr_Cut)
    (hT : Tree_Cut p) (hM : Match_Cut p) (hC : Count_Cut p) (hX : Exact_Cut p) (hP : Pre_Cut) (hE : E1_Cut p)
    (hV : Vtx_Cut p) {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E]
    {π : E →* Γ} {g n k : ℕ} {α β : Fin g → π.ker} {x : Fin n → π.ker} (hA : MarkedSurfaceExtensionHypotheses p π α β x) {S : Sk k n} (s1 : S.IsHyperbolicOfGenus g)
    (L : Lev π S) (hR : L.R = ⊥) (hG : L.IsGroupData x) (f : L.IsFieldData) :
    ∃ (y' : GraphFlag k n → π.ker) (hy' : ∀ b : GraphFlag k n, y' b ∈ L.D (S.vx b)) (t' : Fin k → π.ker)
      (a a' : ∀ v : Fin (S.r + 1), Fin (S.gv v) → L.D v) (z : ∀ v : Fin (S.r + 1), Fin (S.nv v) → L.D v),
      Nod p π x g (S.gr L.D y' hy' t' a a' z) ∧ ∀ b : GraphFlag k n, ∃ d : π.ker, Onto 1 d (Cyc (y' b)) (Cyc (L.y b)) := by
  have := ProfiniteSurfaceGroupLocal.TowerChain.as_cpt p hA.2.1
  obtain ⟨R, D, y, hy, t, KK, ac⟩ := L
  obtain rfl : R = ⊥ := hR
  obtain ⟨-, -, g3, g4, g5, g6, g7, g8⟩ := hG
  simp only [Lev.J, sup_bot_eq] at g4 g5
  have g9 : Perm π S.vx D fun b : GraphFlag k n => Cyc (y b) := fun e b => by simpa [Lev.J] using g8 e b
  let j0 : Fin n := ⟨0, hA.2.2.2.1⟩
  have nv : ∀ v : Fin (S.r + 1), 1 ≤ S.nv v := fun v => by
    obtain ⟨b0, _, h, -⟩ := hT _ k n (S.gr D y hy t (fun _ _ => 1) (fun _ _ => 1) fun _ _ => 1) j0 g6
    exact ((S.ev v).symm ⟨b0 v, h v⟩).pos
  have cD : ∀ v : Fin (S.r + 1), CompactSpace (D v) := fun v => isCompact_iff_compactSpace.1 (g3 v).1.isCompact
  have gt : ∀ v : Fin (S.r + 1), IsGaloisTowerRamifiedAtCusps (Qb p) ((ac v).comp (inclusionToNormalizer π (D v))) ⊥ (S.yv D y hy v) (S.gv v) ∧
      Mal ⊥ (S.yv D y hy v) := fun v => by
    have := (f v).2.2
    simp only [Subgroup.bot_subgroupOf] at this
    exact this
  obtain ⟨y', hy', t', a, a', z, b0, ht, m1, m2, m3, m4, m5, m6⟩ := hM _ k n S x D y hy t j0
    (fun v => ⟨(g3 v).1, s1.2 v, FaithfulTowerSystems.generatorSystem_of_faithfulTower p hCur hTy _ _ _ _ _ _ (gt v).1 (gt v).2 (nv v)⟩) g4 g5 g6
  obtain ⟨x1, x2⟩ := hX _ k n g _ α β x j0 b0 ht hA.2.2.2.2.2.1 m1 m2 s1.1 m3 m4 m5
  obtain ⟨e, he⟩ := hF _ g n α β x hA.2.2.2.1 hA.2.2.2.2.2.1
  obtain ⟨p1, p2⟩ := hP _ k n _ x m1 nv x1 fun P _ _ c c1 c2 =>
    (hC _ k n g _ x e j0 b0 ht P c he m1 m2 s1.1 m3 c1 c2).1
  have st : HasHyperbolicVertexGroups (S.gr D y' hy' t' a a' z) x :=
    ⟨fun v => ⟨(m1.1 v).1, (m1.1 v).2.1, p1 v, (m1.1 v).2.2.2⟩, x1, x2⟩
  choose d d1 d2 using m6
  have pm : Perm π S.vx D fun b : GraphFlag k n => Cyc (y' b) := fun e b => by
    obtain ⟨b', f, f1, f2⟩ := g9 e b
    have c1 : f⁻¹ * MulAut.conjNormal e (d b) * f ∈ D (S.vx b') := (f1 _).1 (d1 b)
    refine ⟨b', MulAut.conjNormal e (d b) * f * (d b')⁻¹, fun w => ?_, fun w => ?_⟩
    · rw [f1 w]
      have : (MulAut.conjNormal e (d b) * f * (d b')⁻¹)⁻¹ * MulAut.conjNormal e w *
          (MulAut.conjNormal e (d b) * f * (d b')⁻¹) = (d b' * (f⁻¹ * MulAut.conjNormal e (d b) * f)⁻¹) *
          (f⁻¹ * MulAut.conjNormal e w * f) * ((f⁻¹ * MulAut.conjNormal e (d b) * f) * (d b')⁻¹) := by group
      rw [this, mul_mem_cancel_right (mul_mem c1 (inv_mem (d1 b'))), mul_mem_cancel_left (mul_mem (d1 b') (inv_mem c1))]
    · rw [d2 b w, f2, d2 b']
      simp only [MulAut.one_apply, map_mul, map_inv]
      exact iff_of_eq (congrArg (· ∈ Cyc (y b')) (by group))
  obtain ⟨e1, e2, e3, -⟩ := hE Γ E π k n (S.gr D y' hy' t' a a' z) hA.2.1 (fun v => ⟨(g3 v).1, nv v⟩) g7 pm
  refine ⟨y', hy', t', a, a', z, ⟨st, m2, s1.1, p2, g7, pm, e1, e2, fun v => (e3 v).2, fun v => hV Γ E π k n _ x v (KK v) (ac v)
    (S.yv D y hy v) hA.1 hA.2.1 hA.2.2.1 st nv g7 pm (f v).1 (f v).2.1 (gt v).1 (gt v).2 fun j => ?_⟩, fun b => ⟨d b, d2 b⟩⟩
  have c1 : Cyc (yG (S.gr D y' hy' t' a a' z) v j) = Cyc (z v j) :=
    TreeMatching.procyclic_map_eq_of_eq (Pi.evalMonoidHom (fun _ : Fin (S.nv v) => D v) j) (continuous_apply j) (m1.1 v).2.2.2
  have c2 : d (S.ev v j).1 ∈ D v := by have := d1 (S.ev v j).1; rwa [(S.ev v j).2] at this
  exact as_cc (D := D v) (u := S.yv D y hy v j) (u' := yG (S.gr D y' hy' t' a a' z) v j) c2 (d2 (S.ev v j).1) c1

theorem nodalTheoremProfinite_of_chain (hCh : ChainStatement p) (hTy : TypeTheorem p) (hCur : ProfiniteSurfaceGroupLocal.Cur_Cut) (hF : ProfiniteSurfaceGroupLocal.Fr_Cut) (hLim : Lim_Cut p)
    (hT : Tree_Cut p) (hM : Match_Cut p) (hC : Count_Cut p) (hX : Exact_Cut p) (hP : Pre_Cut) (hE : E1_Cut p)
    (hV : Vtx_Cut p) : NodalTheoremProfinite p := by
  intro hp Γ E _ _ _ _ _ _ π g n α β x hA
  obtain ⟨k, S, L, s1, l1, l2⟩ := hCh hp Γ E π g n α β x hA
  obtain ⟨L1, a1, a2, a3⟩ := hLim Γ E π k n S x L hA.2.1 l1 l2
  obtain ⟨_, _, _, _, _, _, h, -⟩ := as_core hTy hCur hF hT hM hC hX hP hE hV hA s1 L1 a1 a2 a3
  exact ⟨k, _, h⟩

end
end AbsoluteGrothendieck.ProfiniteNodalTheorem.GraphOfGroupsLevels
