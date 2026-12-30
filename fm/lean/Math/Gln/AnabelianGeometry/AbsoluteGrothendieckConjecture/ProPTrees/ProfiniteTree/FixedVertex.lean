import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.ProfiniteTree.CrossedMap

namespace AbsoluteGrothendieck.ProPTreeDecomposition.EffectiveTreeProperty
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {k : ℕ} {c : Fin k → F}
  {V : Type} [TopologicalSpace V] [MulAction F V] [ContinuousSMul F V] {o t : procyclicCosetSpace c → V}

def tr_mu (ho : Continuous o) (ht : Continuous t) (v0 : V) (m : measureModP p (procyclicCosetSpace c)) : measureModP p V where
  toFun a := a v0 + m (edgeJumps p ho ht a)
  map_add' a b := by
    have : edgeJumps p ho ht (a + b) = edgeJumps p ho ht a + edgeJumps p ho ht b := by
      ext e
      simp only [edgeJumps_apply, LocallyConstant.add_apply]
      ring
    rw [this, map_add, LocallyConstant.add_apply]
    ring
  map_smul' s a := by
    have : edgeJumps p ho ht (s • a) = s • edgeJumps p ho ht a := by
      ext e
      simp only [edgeJumps_apply, LocallyConstant.smul_apply, smul_eq_mul]
      ring
    rw [this, map_smul, LocallyConstant.smul_apply, RingHom.id_apply, smul_eq_mul, smul_eq_mul,
      smul_eq_mul]
    ring

theorem tr_mu_inv (hT : isProfiniteTreeModP p c V o t) (v0 : V) (u : F → measureModP p (procyclicCosetSpace c)) (hu : IsTreeCrossedMap p c o t v0 u)
    (m : measureModP p (procyclicCosetSpace c)) (g : F) (hg : u g = measureCoboundary p m g) (a : locallyConstantModP p V) :
    tr_mu p hT.1 hT.2.1 v0 m (LocallyConstant.comap (smulContinuousMap g) a) = tr_mu p hT.1 hT.2.1 v0 m a := by
  have hc : edgeJumps p hT.1 hT.2.1 (LocallyConstant.comap (smulContinuousMap g) a) =
      LocallyConstant.comap (smulContinuousMap g) (edgeJumps p hT.1 hT.2.1 a) := by
    ext e
    show a (g • t e) - a (g • o e) = a (t (g • e)) - a (o (g • e))
    rw [hT.2.2.2.1, hT.2.2.1]
  have h1 := hu g (edgeJumps p hT.1 hT.2.1 a) a (fun e => rfl)
  rw [hg] at h1
  have h2 : measureCoboundary p m g (edgeJumps p hT.1 hT.2.1 a) =
      m (edgeJumps p hT.1 hT.2.1 a) - m (LocallyConstant.comap (smulContinuousMap g) (edgeJumps p hT.1 hT.2.1 a)) := rfl
  show a (g • v0) + m (edgeJumps p hT.1 hT.2.1 (LocallyConstant.comap (smulContinuousMap g) a)) =
    a v0 + m (edgeJumps p hT.1 hT.2.1 a)
  rw [hc]
  linear_combination h2 - h1

theorem coboundaryFixesVertex_holds : CoboundaryFixesVertex p := by
  intro F _ _ _ _ _ _ k c V _ _ _ _ _ _ o t hP hT v0
  refine ⟨exists_isTreeCrossedMap p hT v0, fun u hu Γ _ ⟨m, hm⟩ => ?_⟩
  have := finite_vertex_orbits_of_tree p c o t hT
  let K : Subgroup F → Set V := fun W => {x | ∀ g ∈ Γ, ∃ w ∈ W, w • x = g • x}
  have hK : ∀ W : Subgroup F, W.Normal → IsOpen (W : Set F) → IsClosed (K W) := by
    intro W _ hWo
    have e : K W = ⋂ g : Γ, {x | ∃ w ∈ W, w • id x = (g : F) • x} := by
      ext x
      simp [K]
    rw [e]
    exact isClosed_iInter fun g => tr_closed W (Subgroup.isClosed_of_isOpen W hWo) id _
      continuous_id (continuous_const_smul _)
  have hne : ∀ W : Subgroup F, W.Normal → IsOpen (W : Set F) → (K W).Nonempty := by
    intro W hW hWo
    obtain ⟨x, -, hx⟩ := tr_fp p hP W hWo Γ (tr_mu p hT.1 hT.2.1 v0 m)
      (fun g hg a => tr_mu_inv p hT v0 u hu m g (hm g hg) a) 1 (fun _ _ _ => rfl) (by
        show (1 : locallyConstantModP p V) v0 + m (edgeJumps p hT.1 hT.2.1 1) ≠ 0
        have : edgeJumps p hT.1 hT.2.1 (1 : locallyConstantModP p V) = 0 := by
          ext e
          simp [edgeJumps_apply]
        rw [this, map_zero, add_zero]
        exact one_ne_zero)
    exact ⟨x, hx⟩
  obtain ⟨x, hx⟩ := tr_lim K hK hne (fun W W' h x hx g hg => by
    obtain ⟨w, hw, e⟩ := hx g hg
    exact ⟨w, h hw, e⟩)
  exact ⟨x, fun g hg => tr_sep x (g • x) (fun W hW hWo => hx W hW hWo g hg)⟩
end
end
end AbsoluteGrothendieck.ProPTreeDecomposition.EffectiveTreeProperty
