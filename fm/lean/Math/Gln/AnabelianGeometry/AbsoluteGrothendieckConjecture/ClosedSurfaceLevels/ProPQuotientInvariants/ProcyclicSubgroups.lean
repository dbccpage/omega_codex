import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Subgroups.Conjugation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.IntermediateTheorems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.TreeAndCurves

namespace AbsoluteGrothendieck.ClosedGroupLevels.ProPQuotientInvariants
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.LevelTreeComparison.Ba
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (Up largest_proL_quotient_holds)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.TowerChain (as_cpt)
noncomputable section
variable (p : ℕ) [Fact p.Prime]
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality
variable {p} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F]

theorem nu_mono {N N' : Subgroup F} (hN' : IsOpen (N' : Set F)) (hle : N' ≤ N) : Op p N' ≤ Op p N := by
  obtain ⟨⟨F1, _, _, _, _, _, _, q, hq⟩, u2⟩ := largest_proL_quotient_holds p F N (Subgroup.isOpen_mono hle hN')
  obtain ⟨F2, _, _, _, _, _, _, q', hq'⟩ := (largest_proL_quotient_holds p F N' hN').1
  have h := (u2 F1 q hq).2.2.2.2 N' F2 q' hle hN' hq'
  rwa [Nq_eq_Op_of_Up hq', Nq_eq_Op_of_Up hq] at h

theorem nu_uniq {g : ℕ} {a b : Fin g → (⊤ : Subgroup F)} (hP : ProP p F) (hS : SurfSys p ⊤ g a b) {c c' d : F}
    (hc : MaxCyc c) (hc' : MaxCyc c') (hd : d ≠ 1) (h : d ∈ Cyc c) (h' : d ∈ Cyc c') : Cyc c = Cyc c' := by
  have hM := NodalSurfaceGroup.nodal_malnormality p F g a b hP hS
  obtain ⟨ε, -, e1, e2, -⟩ := hM.2.2.1 c'
  obtain ⟨t, rfl⟩ := e2.ge h'
  have h1 : c' * ε t * c'⁻¹ = ε t := by rw [← e1, ← map_mul, mul_comm _ t, map_mul, mul_inv_cancel_right]
  have h2 := procyclic_le_of_isClosed₄ (Subgroup.isClosed_topologicalClosure _) (hM.2.1 c c' _ hc hd h (h1.symm ▸ h))
  exact le_antisymm (hc'.2 c h2) h2

theorem mem_pResidual_of_pow_mem (hNum : QuotientGenusAndHomologyAction p) {g n : ℕ} {α β : Fin g → F} {x : Fin n → F} (hn : n = 0) (h3 : 3 ≤ 2 * g + n)
    (hP : ProfiniteSurfaceGroupLocal.PreAll α β x) {N : Subgroup F} (hN : IsOpen (N : Set F)) {s : F} (hs : s ∈ N) {i : ℕ} (hi : i ≠ 0)
    (h : s ^ i ∈ Op p N) : s ∈ Op p N := by
  obtain ⟨⟨F1, _, _, _, _, _, _, q, l2⟩, u2⟩ := largest_proL_quotient_holds p F N hN
  obtain ⟨g1, α1, β1, -, l6⟩ := (hNum F g n α β x N F1 q hn h3 hP hN l2).1
  refine (mem_proPResidual_iff_map_eq_one l2 ⟨s, hs⟩).2 (by_contra fun h1 => ?_)
  obtain ⟨ε, -, e1, -, e2⟩ := (NodalSurfaceGroup.nodal_malnormality p F1 _ _ _ (u2 F1 q l2).1 l6).2.2.1 (q ⟨s, hs⟩)
  have h2 := (mem_proPResidual_iff_map_eq_one l2 (⟨s, hs⟩ ^ i)).1 h
  rw [map_pow, ← e1, ← map_pow, ← ofAdd_nsmul, nsmul_one, map_eq_one_iff _ (e2 h1), ofAdd_eq_one] at h2
  exact hi (Nat.cast_eq_zero.1 h2)

variable (p)
theorem nu_below (hNum : QuotientGenusAndHomologyAction p) (hD : LevelNodeIffTree p) (hO : OneCaseStatement p) (hV : Alv_Cut p) (hL : AliveEdgeGivesNode p) :
    NodeBelowLevel p := by
  intro hp Γ E _ _ _ _ _ _ π g n α β x hA hC N0 N hN hle h0
  have := as_cpt p hA.2.1
  obtain ⟨N', hle', ⟨hN', hn⟩, h'⟩ := hC N hN
  have : Fact (HasFiniteProcyclicOrbit π N0) := ⟨h0⟩
  have : Fact (HasFiniteProcyclicOrbit π N') := ⟨h'⟩
  obtain ⟨⟨V', -, X, hX, -, hI⟩, -⟩ := hV hp Γ E π g n α β x hA N0 N' hN' (hle'.trans hle) fun s _ =>
    Subgroup.mem_normalizer_iff.2 fun a => ⟨hn (s : E) a, fun h => by
      have h1 := hn (s : E)⁻¹ _ h
      rwa [show MulAut.conjNormal (s : E)⁻¹ (s * a * s⁻¹) = a from Subtype.ext (by simp [mul_assoc])] at h1⟩
  have hX' : X ∈ LevelEdges₂ π x N' := hX.resolve_right (by
    rw [(hD hp Γ E π g n α β x hA N' hN').2.2.1]; exact Set.notMem_empty _)
  refine hL hp Γ E π g n α β x hA N N' X hN' hle' hX' fun h => hI (stabiliserImage_eq_proPResidual_iff.2 fun s hs => ?_)
  have : Finite (π.ker ⧸ N') := N'.quotient_finite_of_isOpen hN'
  obtain ⟨i, i1, -, i2⟩ := Subgroup.exists_pow_mem_of_index_ne_zero N'.index_ne_zero_of_finite s
  exact mem_pResidual_of_pow_mem hNum hA.2.2.2.1 hA.2.2.2.2.1 hA.2.2.2.2.2.1 (Subgroup.isOpen_mono hle hN) hs.1 i1.ne'
    (nu_mono hN hle (h (((hO hp Γ E π g n α β x hA N' hN').1 X (Or.inr hX)).2.2.2.le ⟨i2, pow_mem hs.2 i⟩)))

end
end AbsoluteGrothendieck.ClosedGroupLevels.ProPQuotientInvariants
