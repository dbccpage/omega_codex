import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.DoubleFunctoriality.DoubleGraphOfGroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.NormalisersFlags
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.CrossedMapsCoboundaries.InducedEdgeMap
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.Double.VertexGroupTransport

namespace AbsoluteGrothendieck.MarkedGraphOfGroups.Fn
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ MulAction
noncomputable section

theorem fn_red {D V : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [MulAction D V] {K m : ℕ}
    (c : Fin K → D) (o t' : procyclicCosetSpace c → V) (w : Fin m → V) (Dd : Fin m → Subgroup D) (vo vt : Fin K → Fin m)
    (T : Fin K → D) (hst : ∀ v, stabilizer D (w v) = Dd v) (ho : ∀ e, o (baseEdge c e) = T e • w (vo e))
    (ht : ∀ e, t' (baseEdge c e) = w (vt e)) (hn : ∀ v (z : D), ¬ ∀ d ∈ Dd v, d ∈ Cyc z) : isReducedTree c V o t' := by
  intro e
  constructor
  · by_contra hne
    push Not at hne
    apply hn (vo e) ((T e)⁻¹ * c e * (T e)⁻¹⁻¹)
    intro d hd
    rw [ProPTreeDecomposition.CrossedMapsCoboundaries.mem_cyc_conj_iff₂, inv_inv]
    by_contra hx
    have hd' : d • w (vo e) = w (vo e) := by rw [← mem_stabilizer_iff, hst]; exact hd
    apply hne _ hx
    rw [ho, smul_smul, inv_mul_cancel_right, mul_smul, hd']
  · by_contra hne
    push Not at hne
    apply hn (vt e) (c e)
    intro d hd
    by_contra hx
    have hd' : d • w (vt e) = w (vt e) := by rw [← mem_stabilizer_iff, hst]; exact hd
    exact hne _ hx (by rw [ht, hd'])

def fn_eps {k k' n : ℕ} (ε : Fin k ≃ Fin k') : Fin (k + k + n) ≃ Fin (k' + k' + n) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr (finSumFinEquiv.symm.trans ((Equiv.sumCongr ε ε).trans
    finSumFinEquiv)) (Equiv.refl _)).trans finSumFinEquiv)

section
variable {p : ℕ} [Fact p.Prime]
  {F D F' D' : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D]
  [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F'] [CompactSpace F'] [T2Space F']
  [Group D'] [TopologicalSpace D'] [IsTopologicalGroup D'] [CompactSpace D'] [T2Space D']
  {k k' n : ℕ} {G : CuspidalGraphOfGroups F k n} {G' : CuspidalGraphOfGroups F' k' n} {i i' : F →* D} {j j' : F' →* D'}

theorem conjCyc_doubleGraphTargetGenerator_map (φ : F ≃* F') (Φ : D ≃* D') (ε : Fin k ≃ Fin k') (s : D') (hΦi : ∀ z, Φ (i z) = j (φ z))
    (hΦi' : ∀ z, Φ (i' z) = s * j' (φ z) * s⁻¹) (hj : Continuous j) (hj' : Continuous j')
    (hcc : ∀ e, ConjCyc (G'.c (ε e)) (φ (G.c e)))
    (hleg : ∀ l, ConjCyc (G'.y (Sum.inr l)) (φ (G.y (Sum.inr l)))) (E : Fin (k + k + n)) :
    ConjCyc (doubleGraphTargetGenerator G' j j' (fn_eps ε E)) (Φ (doubleGraphTargetGenerator G i i' E)) := by
  induction E using Fin.addCases with
  | left E1 =>
    induction E1 using Fin.addCases with
    | left e =>
      simp only [fn_eps, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply,
        Sum.map_inl, finSumFinEquiv_apply_left, doubleGraphTargetGenerator, Fin.append_left, hΦi]
      exact ProPTreeDecomposition.DoubleActionExtension.conjCyc_map₂ j hj (hcc e)
    | right e =>
      simp only [fn_eps, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply,
        Sum.map_inl, Sum.map_inr, finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right, doubleGraphTargetGenerator, Fin.append_left, Fin.append_right, hΦi']
      exact conjCyc_trans (ProPTreeDecomposition.DoubleActionExtension.conjCyc_map₂ j' hj' (hcc e)) ⟨s, rfl⟩
  | right l =>
    simp only [fn_eps, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply,
      Sum.map_inr, Equiv.refl_apply, finSumFinEquiv_apply_right, doubleGraphTargetGenerator, Fin.append_right, hΦi']
    exact conjCyc_trans (ProPTreeDecomposition.DoubleActionExtension.conjCyc_map₂ j' hj' (hleg l)) ⟨s, rfl⟩

theorem fn_leg_cc {x : Fin n → F} {x' : Fin n → F'} (φ : F ≃* F') (u : ℤ_[p]ˣ) (hmk : MkBy p x x' φ u)
    (dj : Fin n → F) (hdj : ∀ l, dj l * G.y (Sum.inr l) * (dj l)⁻¹ = x l)
    (dj' : Fin n → F') (hdj' : ∀ l, dj' l * G'.y (Sum.inr l) * (dj' l)⁻¹ = x' l) (l : Fin n) :
    ConjCyc (G'.y (Sum.inr l)) (φ (G.y (Sum.inr l))) := by
  obtain ⟨f, hf⟩ := hmk l
  have h1 := cyc_conj_eq_cyc_conj ((φ (dj l))⁻¹ * f) (cyc_eq_of_padicPower_unit hf)
  refine ⟨(φ (dj l))⁻¹ * f * dj' l, ?_⟩
  rw [show φ (G.y (Sum.inr l)) = (φ (dj l))⁻¹ * f * (f⁻¹ * φ (x l) * f) * ((φ (dj l))⁻¹ * f)⁻¹ by
    rw [← hdj l]; simp only [map_mul, map_inv]; group, h1, ← hdj' l]
  group
end
end
end AbsoluteGrothendieck.MarkedGraphOfGroups.Fn
