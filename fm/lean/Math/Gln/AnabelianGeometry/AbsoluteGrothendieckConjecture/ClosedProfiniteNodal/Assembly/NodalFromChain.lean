import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.NodalIntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.GraphOfGroupsAssembly.TheoremFromChain

namespace AbsoluteGrothendieck.ClosedProfiniteNodalTheorem.NodalAlternative
open AbsoluteGrothendieck.ProfiniteNodalTheorem AbsoluteGrothendieck.ProfiniteNodalTheorem.NodalLevelChain AbsoluteGrothendieck.ProfiniteNodalTheorem.GraphOfGroupsLevels
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ inc prj)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll IsGaloisTowerRamifiedAtCusps Mal IsOpenNormalInExtension IsQuotE)
open AbsoluteGrothendieck.NodalSurfaceGroup (nl)
open AbsoluteGrothendieck.LevelTreeComparison (Op nz cj Im HasCharacterRank Sv cE)
open AbsoluteGrothendieck.ClosedGroupLevels (LevelVertices₂ LevelEdges₂ LevelCusps₂ LevelFlags₂ Tw HasFiniteProcyclicOrbit)
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem as_core0 (hTy : TypeTheorem p) (hCur : ProfiniteSurfaceGroupLocal.Cur_Cut) (hM : Mat_Cut p) (hRe : Rem_Cut) (hK : Mrk_Cut p) (hU : Uni_Cut p)
    (hP : ClosedProfiniteNodalTheorem.Pre_Cut) (hE : E1_Cut p) (hV : Vtx_Cut p) (hp : p ≠ 2) {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E]
    {π : E →* Γ} {g k : ℕ} {α β : Fin g → π.ker} (hA : HasCofinalNodeLevels p π α β (nl π.ker)) (hk : 0 < k) {S : Sk k 0} (s1 : S.IsHyperbolicOfGenus g)
    (L : Lev π S) (hR : L.R = ⊥) (hG : L.IsGroupData (nl π.ker)) (f : L.IsFieldData) :
    ∃ (y' : GraphFlag k 0 → π.ker) (hy' : ∀ b : GraphFlag k 0, y' b ∈ L.D (S.vx b)) (t' : Fin k → π.ker)
      (a a' : ∀ v : Fin (S.r + 1), Fin (S.gv v) → L.D v) (z : ∀ v : Fin (S.r + 1), Fin (S.nv v) → L.D v),
      ProfiniteNodalTheorem.Nod p π (nl π.ker) g (S.gr L.D y' hy' t' a a' z) ∧ ∀ b : GraphFlag k 0, ∃ d : π.ker, Onto 1 d (Cyc (y' b)) (Cyc (L.y b)) := by
  have := ProfiniteSurfaceGroupLocal.TowerChain.as_cpt p hA.2.1
  obtain ⟨R, D, y, hy, t, KK, ac⟩ := L
  obtain rfl : R = ⊥ := hR
  obtain ⟨-, -, g3, g4, g5, g6, g7, g8⟩ := hG
  simp only [Lev.J, sup_bot_eq] at g4 g5
  have g9 : Perm π S.vx D fun b : GraphFlag k 0 => Cyc (y b) := fun e b => by simpa [Lev.J] using g8 e b
  have nv : ∀ v : Fin (S.r + 1), 1 ≤ S.nv v := fun v => by
    classical
    by_contra h0
    have hb : ∀ b : GraphFlag k 0, S.vx b ≠ v := fun b hb => h0 ((S.ev v).symm ⟨b, hb⟩).pos
    have := g6 (fun w _ => if w = v then (1 : ZMod p) else 0) (fun _ => IsLocallyConstant.const _) (fun _ _ _ _ => rfl)
      (fun e _ => by simp only [if_neg (hb _)]) v (S.vx (Sum.inl (⟨0, hk⟩, true))) 1 1
    simp only [if_neg (hb _), if_true] at this
    exact one_ne_zero this
  have cD : ∀ v : Fin (S.r + 1), CompactSpace (D v) := fun v => isCompact_iff_compactSpace.1 (g3 v).1.isCompact
  have gt : ∀ v : Fin (S.r + 1), IsGaloisTowerRamifiedAtCusps (Qb p) ((ac v).comp (inclusionToNormalizer π (D v))) ⊥ (S.yv D y hy v) (S.gv v) ∧
      Mal ⊥ (S.yv D y hy v) := fun v => by
    have := (f v).2.2
    simp only [Subgroup.bot_subgroupOf] at this
    exact this
  obtain ⟨y1, hy1, t1, a1, a1', z1, n1, n2, n3, n4⟩ := hM _ g k α β S D y hy t hA.2.2.2.2.2.1 s1
    (fun v => ⟨(g3 v).1, FaithfulTowerSystems.generatorSystem_of_faithfulTower p hCur hTy _ _ _ _ _ _ (gt v).1 (gt v).2 (nv v)⟩) g4 g6
  obtain ⟨y', hy', t', a, a', z, m1, m2, x1, m4, m5⟩ := hK hRe _ k S D y1 hy1 t1 a1 a1' z1 n1 n2 n3
  have m6 : ∀ b : GraphFlag k 0, ∃ d ∈ D (S.vx b), Onto 1 d (Cyc (y' b)) (Cyc (y b)) := fun b => by
    obtain ⟨d, d1, d2⟩ := n4 b
    obtain ⟨c, c1, c2⟩ := m5 b
    refine ⟨c * d, mul_mem c1 d1, (TreeMatching.procyclic_conj_onto_iff _ _ _).2 ?_⟩
    rw [c2, TreeMatching.procyclic_conj_eq_of_eq c ((TreeMatching.procyclic_conj_onto_iff _ _ _).1 d2)]
    congr 1
    group
  have x2 : ∀ j : Fin 0, IsConj (y' (Sum.inr j)) (nl π.ker j) := fun j => j.elim0
  obtain ⟨p1, p2⟩ := hP _ k 0 _ _ m1 nv x1 m4 (hU hp _ g k α β _ hA.2.2.2.2.2.1 m1 m2 s1.1 x1 m4)
  have st : HasHyperbolicVertexGroups (S.gr D y' hy' t' a a' z) (nl π.ker) :=
    ⟨fun v => ⟨(m1.1 v).1, (m1.1 v).2.1, p1 v, (m1.1 v).2.2.2⟩, x1, x2⟩
  choose d d1 d2 using m6
  have pm : Perm π S.vx D fun b : GraphFlag k 0 => Cyc (y' b) := fun e b => by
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
  obtain ⟨e1, e2, e3, -⟩ := hE Γ E π k 0 (S.gr D y' hy' t' a a' z) hA.2.1 (fun v => ⟨(g3 v).1, nv v⟩) g7 pm
  refine ⟨y', hy', t', a, a', z, ⟨st, m2, s1.1, p2, g7, pm, e1, e2, fun v => (e3 v).2, fun v => hV Γ E π k 0 _ (nl π.ker) v (KK v) (ac v)
    (S.yv D y hy v) hA.1 hA.2.1 hA.2.2.1 st nv g7 pm (f v).1 (f v).2.1 (gt v).1 (gt v).2 fun j => ?_⟩, fun b => ⟨d b, d2 b⟩⟩
  have c1 : Cyc (yG (S.gr D y' hy' t' a a' z) v j) = Cyc (z v j) :=
    TreeMatching.procyclic_map_eq_of_eq (Pi.evalMonoidHom (fun _ : Fin (S.nv v) => D v) j) (continuous_apply j) (m1.1 v).2.2.2
  have c2 : d (S.ev v j).1 ∈ D v := by have := d1 (S.ev v j).1; rwa [(S.ev v j).2] at this
  exact as_cc (D := D v) (u := S.yv D y hy v j) (u' := yG (S.gr D y' hy' t' a a' z) v j) c2 (d2 (S.ev v j).1) c1

end
end AbsoluteGrothendieck.ClosedProfiniteNodalTheorem.NodalAlternative
