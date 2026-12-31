import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.TreeFiniteQuotient
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.Steps.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.FormOfFamily
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.TreeAndCurves

noncomputable section
namespace ProPGrothendieck.SO.M
open AbsoluteGrothendieck AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.NodalSurfaceGroup ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SO.U
open ProPGrothendieck.MarkedSurfaceGroups (MarkedGroupWithDouble)
open scoped Classical
variable {p : ℕ} [Fact p.Prime]
theorem exists_continuous_action_on_level {M : MarkedGroupWithDouble p} (l : MarkedLevel M) : ∃ α : M.Q →* MulAut l.Y.Q, (∀ d, Continuous (α d)) ∧ ∀ d (u v : l.O.toSubgroup), v.1 = d * u * d⁻¹ → α d (l.q u) = l.q v := by
  have : CompactSpace l.O.toSubgroup := isCompact_iff_compactSpace.1 l.O.isClosed.isCompact
  let κ : M.Q →* MulAut l.O.toSubgroup := MulAut.conjNormal
  have kc : ∀ d, Continuous (κ d) := fun d => ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  have : ∀ d, ∃ e : l.Y.Q →* l.Y.Q, ∀ u, e (l.q u) = l.q (κ d u) := fun d =>
    ⟨l.q.liftOfSurjective l.sur ⟨l.q.comp (κ d).toMonoidHom, fun u h => l.ker.ge (klA (κ d).toMonoidHom (kc d) (by
      rintro y ⟨_, rfl | ⟨c, q, rfl⟩, m⟩
      · exact ⟨_, .inl rfl, show d * y.1 * d⁻¹ = 1 by rw [show y.1 = 1 from m]; simp⟩
      · exact ⟨_, .inr ⟨c, d * q, rfl⟩, show d * y.1 * d⁻¹ ∈ Cyc _ by simpa [mul_assoc] using conj_mem_cyc_conj_of_mem₂ d m⟩) (l.ker.le h))⟩, l.q.liftOfRightInverse_comp_apply _ _ _⟩
  choose e he using this
  have m : ∀ a b y, e (a * b) y = e a (e b y) := fun a b => l.sur.forall.2 fun u => by rw [he, he, he, map_mul, MulAut.mul_apply]
  have o : ∀ y, e 1 y = y := l.sur.forall.2 fun u => by rw [he, map_one, MulAut.one_apply]
  refine ⟨.mk' (fun d => ⟨⟨e d, e d⁻¹, fun y => by rw [← m, inv_mul_cancel, o], fun y => by rw [← m, mul_inv_cancel, o]⟩, map_mul (e d)⟩) fun a b => MulEquiv.ext (m a b),
    fun d => (l.con.isClosedMap.isQuotientMap l.con l.sur).continuous_iff.2 ((l.con.comp (kc d)).congr fun u => (he d u).symm), fun d u v h => (he d u).trans (congrArg _ (Subtype.ext h.symm))⟩
variable {Y : ClosedProPSurfaceGroup p} (S : Set Y.Q)
def tbR (c : Y.Q) : Prop := MaxCyc c ∧ ∃ a ∈ S, a ∈ Cyc c
variable {S}
theorem orth_of_isLift (n1 : 1 ∉ S) (og : ∀ a ∈ S, ∀ b ∈ S, Og a b) {c c' : Y.Q} (r : tbR S c) (r' : tbR S c') (W : Subgroup Y.Q) (o : IsOpen (W : Set Y.Q)) {g : ℕ} {a b : Fin g → W} (s : SecondMomentDistributions.SurfSys p W g a b)
    {y y'} (k : IsLift W c y) (k' : IsLift W c' y') : Orth p a b y y' := by
  obtain ⟨I, hI⟩ := exists_isIntersectionPairingFamily C.intersection_numbers_exist Y
  obtain ⟨t, u⟩ := k
  obtain ⟨t', u'⟩ := k'
  intro l hl du
  replace u := u.le (self_mem_cyc₃ _)
  replace u' := u'.le (self_mem_cyc₃ _)
  obtain ⟨h1, -, -, -, h5⟩ := hI W o
  obtain ⟨e, he⟩ := h5 g a b ⟨s.1, s.2.1, fun P _ _ h α β r => by simp only [funext_iff]; exact s.2.2 P h α β r⟩
  obtain ⟨w, -, hw⟩ := (h1 ((W : Set Y.Q).indicator l)).1 ⟨(continuousOn_univ.1 (Set.union_compl_self (W : Set Y.Q) ▸ (continuousOn_union_iff_of_isOpen o (W.isClosed_of_isOpen o).isOpen_compl).2
    ⟨hl.1.congr fun _ m => Set.indicator_of_mem m l, continuousOn_const.congr fun _ m => Set.indicator_of_notMem m l⟩)), fun y e => Set.indicator_of_notMem e l, fun y e z e' => by simp [e, e', mul_mem e e', hl.2 y e z e']⟩
  have k := u_ho hI o u'.2
  suffices I W y' y = 0 by
    rw [← Set.indicator_of_mem (s := W) u'.2 l, ← hw, he, hw, ← mul_zero e.1, ← this, ← du _ ⟨k.1.continuousOn, k.2.2⟩]
    simp [AbsoluteGrothendieck.SecondMomentModules.om]
  obtain ⟨-, α, a1, a3⟩ := r
  obtain ⟨-, β, b1, b3⟩ := r'
  exact kf_z hI o (og β b1 α a1) (fun e => n1 (e ▸ a1)) a3 (fun e => n1 (e ▸ b1)) b3 u u'
theorem exists_graphOfGroups_edges_roots (ne : S.Nonempty) (n1 : 1 ∉ S) (og : ∀ a ∈ S, ∀ b ∈ S, Og a b) (cj : ∀ t, ∀ a ∈ S, t * a * t⁻¹ ∈ S) :
    ∃ (k : ℕ) (G : CuspidalGraphOfGroups Y.Q k 0), 0 < k ∧ G.Good p (nl _) Y.g ∧ G.Rig ∧ ∀ c, tbR S c ↔ ∃ e, ConjCyc (G.c e) c := by
  have hP : SecondMomentDistributions.ProP p Y.Q := C.proP_surfaceGroup Y
  have hM := isProPSurfaceGroup_surfaceSystem_top Y.sf
  have tr : ∀ {c c'}, ConjCyc c c' → tbR S c → tbR S c' := fun ⟨t, h⟩ ⟨m, a, u, v⟩ => ⟨ProPTreeDecomposition.VertexGroupAction.maxCyc_of_cyc_eq h (maxCyc_conj_of_maxCyc t m), _, cj t a u, h.ge (conj_mem_cyc_conj_of_mem₂ t v)⟩
  let Z : Setoid {c // tbR S c} := ⟨fun a b => ConjCyc a.1 b.1, fun _ => conjCyc_refl₂ _, conjCyc_symm₂, conjCyc_trans⟩
  have hy : ∀ k (j : Fin k → Quotient Z), Function.Injective j → OrthogonalProcyclicFiniteness₂.orthogonalProcyclicHypotheses p Y.g _ _ fun i => (j i).out.1 := fun k j n =>
    ⟨hP, hM, fun i => (j i).out.2.1, fun i i' e h => e (n (Quotient.out_equiv_out.1 h)), fun W _ o g a b s i i' y y' => orth_of_isLift n1 og (j i).out.2 (j i').out.2 W o s⟩
  have : Finite (Quotient Z) := not_infinite_iff_finite.1 fun _ => by
    obtain ⟨a, b, c, d, e⟩ := hy (4 * Y.g) (fun i => Infinite.natEmbedding _ i) fun i i' h => Fin.ext ((Infinite.natEmbedding _).injective h)
    exact absurd (Top.orthogonalProcyclicFiniteness_holds p Y.Q Y.g _ _ _ _ a b c d e) (by omega)
  obtain ⟨k, ⟨j⟩⟩ := Finite.exists_equiv_fin (Quotient Z)
  have h4 := hy k _ j.symm.injective
  obtain ⟨a, ha⟩ := ne
  obtain ⟨z, z1, z2⟩ := (malnormal_main p Y.Q Y.g _ _ hP hM).1 a fun e => n1 (e ▸ ha)
  have hk : 0 < k := (j ⟦⟨z, z1, a, ha, z2⟩⟧).pos
  obtain ⟨G0, a1, a2, a3, a5, a4⟩ := nodalSurfaceGroup_Pre p Y.odd _ _ _ _ k _ h4 hk
  obtain ⟨G, b1, b2, b3, b6, b4, b5⟩ := nodal_marking_theorem p Y.odd _ _ _ _ k G0 hP hM a1 a2 a3 (nodal_presentation_theorem p _ k G0 hP a1 a2 a5)
  have hc : ∀ e, ConjCyc (j.symm e).out.1 (G.c e) := fun e => (a4 e).imp fun t h => (b5 e).trans h
  have cl : G.Cls (nl _) := ⟨fun e => ⟨(tr (hc e) (j.symm e).out.2).1, not_mem_cusp_nl _⟩, fun e e' n h => h4.2.2.2.1 e e' n (conjCyc_trans (hc e) (conjCyc_trans h (conjCyc_symm₂ (hc e'))))⟩
  refine ⟨k, G, hk, ⟨b1, cl, b2, b3, b6, b4⟩, nodal_rigidity_theorem p Y.odd _ _ _ _ k G hP hM b1 cl b2 b6, fun c => ⟨fun r => ⟨j ⟦⟨c, r⟩⟧, conjCyc_trans (conjCyc_symm₂ (hc _)) ?_⟩,
    fun ⟨e, h⟩ => tr h (tr (hc e) (j.symm e).out.2)⟩⟩
  rw [j.symm_apply_apply]
  exact Quotient.mk_out (s := Z) ⟨c, r⟩
end ProPGrothendieck.SO.M
