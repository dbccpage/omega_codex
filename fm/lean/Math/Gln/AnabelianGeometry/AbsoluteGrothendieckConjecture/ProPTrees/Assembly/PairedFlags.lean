import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.PairedFlagStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.ProcyclicUnderAutomorphisms

namespace AbsoluteGrothendieck.ProPTreeDecomposition.Top
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {k r : ℕ}
  {z : Fin k → F} {D : Fin r → Subgroup F} {o t : Fin k → Fin r} {a a' : Fin k → F}
  {nv : Fin r → ℕ} {y : ∀ v, Fin (nv v) → D v}

theorem boundary_flag_of_paired (h : Paired z D o t a a' nv y) (f : Fin k × Bool) (v : Fin r)
    (hv : cond f.2 (t f.1) (o f.1) = v) :
    Bdry (D v) (y v) ((cond f.2 (a' f.1) (a f.1))⁻¹ * z f.1 * cond f.2 (a' f.1) (a f.1)) := by
  obtain ⟨φ, hφ⟩ := h v
  obtain ⟨u, hu, he⟩ := hφ (φ.symm ⟨f, hv⟩)
  rw [Equiv.apply_symm_apply] at he
  refine ⟨φ.symm ⟨f, hv⟩, u⁻¹, (D v).inv_mem hu, ?_⟩
  rw [cyc_conj_eq_cyc_conj u⁻¹ he]
  congr 1
  group

theorem exists_cyc_eq_cyc_conj_of_paired (h : Paired z D o t a a' nv y) (v : Fin r) (e : Fin (nv v)) :
    ∃ s g, Cyc (y v e : F) = Cyc (g * z s * g⁻¹) := by
  obtain ⟨φ, hφ⟩ := h v
  obtain ⟨u, -, he⟩ := hφ e
  refine ⟨(φ e).1.1, u * (cond (φ e).1.2 (a' (φ e).1.1) (a (φ e).1.1))⁻¹, ?_⟩
  rw [he]
  congr 1
  group

theorem sum_eq_two_mul_of_paired (h : Paired z D o t a a' nv y) : ∑ v, nv v = 2 * k := by
  classical
  have h1 : ∀ v, nv v = Fintype.card {f : Fin k × Bool // cond f.2 (t f.1) (o f.1) = v} := by
    intro v
    obtain ⟨φ, -⟩ := h v
    rw [← Fintype.card_congr φ, Fintype.card_fin]
  rw [Finset.sum_congr rfl fun v _ => h1 v, ← Fintype.card_sigma,
    Fintype.card_congr (Equiv.sigmaFiberEquiv fun f : Fin k × Bool => cond f.2 (t f.1) (o f.1))]
  simp [mul_comm]

theorem graphOf_of_paired {n : ℕ} {x : Fin n → F} {gv : Fin r → ℕ} {α β : ∀ v, Fin (gv v) → D v}
    (h : Paired z D o t a a' nv y) (h1 : ∀ v, IsClosed (D v : Set F) ∧ MarkSys p (α v) (β v) (y v))
    (h2 : ∀ b, ∃ s, z s = x b)
    (h3 : ∀ b : Fin r → F → ZMod p, (∀ v, IsLocallyConstant (b v)) →
      (∀ v g, ∀ d ∈ D v, b v (g * d) = b v g) →
      (∀ s g, b (o s) (g * a s) = b (t s) (g * a' s)) → ∀ v v' g g', b v g = b v' g') :
    GraphOf p x z D o t a a' gv nv α β y :=
  ⟨h1, h2, fun s => ⟨boundary_flag_of_paired h (s, false) _ rfl, boundary_flag_of_paired h (s, true) _ rfl⟩, exists_cyc_eq_cyc_conj_of_paired h, h3⟩
end

theorem cond_flag_snd_eq {k : ℕ} {X : Type} (w : Fin k × Bool → X) (f : Fin k × Bool) :
    cond f.2 (w (f.1, true)) (w (f.1, false)) = w f := by
  obtain ⟨s, _ | _⟩ := f <;> rfl

theorem actsOnReducedProPTree_of_existsTreeNoPartCoboundary (hTD : ExistsTreeNoPartCoboundary p) (hR : ExistsRepresentatives p) (hV : VertexGroupsMarkedByEdges p) : ActsOnReducedProPTree p := by
  intro hp F _ _ _ _ _ _ g a b k c H hk
  obtain ⟨V, _, _, _, _, _, _, o, t, hT, hRd, hN⟩ := hTD F g a b k c H
  obtain ⟨R, r, ωs, xs, hRe⟩ := hR F k c V o t hT
  exact ⟨V, _, inferInstance, inferInstance, inferInstance, _, inferInstance, o, t, hT, hRd, R, r, ωs, xs,
    hRe, hV hp F g a b k c V o t H hk hT hRd hN R r ωs xs hRe⟩

theorem treeStabilisersFree_of_actsOnReducedProPTree (hK : ActsOnReducedProPTree p) (hC : ConnectednessViaSurjection p) : TreeStabilisersFree p := by
  intro hp F _ _ _ _ _ _ g a b k c H hk
  obtain ⟨V, _, _, _, _, _, _, o, t, hT, -, R, r, ωs, xs, hRe, gv, nv, α, β, y, hM, hc⟩ :=
    hK hp F g a b k c H hk
  have hP : Paired c (fun ω => stabilizer F (r ω)) (fun s => ωs (s, false)) (fun s => ωs (s, true))
      (fun s => xs (s, false)) (fun s => xs (s, true)) nv y := by
    intro v
    obtain ⟨φ, hφ⟩ := (hM v).2
    refine ⟨φ.trans (Equiv.subtypeEquivRight fun f => by rw [cond_flag_snd_eq]), fun e => ?_⟩
    obtain ⟨u, hu, he⟩ := hφ e
    refine ⟨u, hu, ?_⟩
    rw [he, cond_flag_snd_eq xs]
    rfl
  refine ⟨R, _, _, _, _, _, gv, nv, α, β, y, graphOf_of_paired p hP (fun v => ⟨?_, (hM v).1⟩) (fun b => b.elim0) ?_,
    sum_eq_two_mul_of_paired hP, hc⟩
  · exact isClosed_eq (continuous_id.smul continuous_const) continuous_const
  · intro bb h1 h2 h3
    exact hC F k c V o t hT R r ωs xs hRe F (MonoidHom.id F) continuous_id Function.surjective_id bb h1
      h2 h3
end
end AbsoluteGrothendieck.ProPTreeDecomposition.Top
