import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.GroupStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.GraphContraction.VertexFlagGroups

namespace AbsoluteGrothendieck.LevelTreeComparison.Gd
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.MarkedGraphOfGroups.Pt
noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  {k k' k'' n : ℕ} {x : Fin n → F}

def IsGraphContraction (G : CuspidalGraphOfGroups F k n) (G' : CuspidalGraphOfGroups F k' n) (φ : Fin (G'.r + 1) → Fin (G.r + 1)) : Prop :=
  Function.Injective φ ∧ (∀ v, G'.D v = G.D (φ v)) ∧ (∀ w, Big p G w ↔ ∃ v, φ v = w ∧ Big p G' v) ∧
    (∀ b' : GraphFlag k' n, ∃ b : GraphFlag k n, G.vx b = φ (G'.vx b') ∧ Cyc (G'.y b') = Cyc (G.y b)) ∧
    ∀ b : GraphFlag k n, ∃ b' : GraphFlag k' n, ConjCyc (G'.y b') (G.y b)

theorem isGraphContraction_refl (G : CuspidalGraphOfGroups F k n) : IsGraphContraction p G G id :=
  ⟨Function.injective_id, fun _ => rfl, fun w => ⟨fun h => ⟨w, rfl, h⟩, fun ⟨_, h, h'⟩ => h ▸ h'⟩,
    fun b => ⟨b, rfl, rfl⟩, fun b => ⟨b, 1, by simp⟩⟩

theorem isGraphContraction_trans {G : CuspidalGraphOfGroups F k n} {G' : CuspidalGraphOfGroups F k' n} {G'' : CuspidalGraphOfGroups F k'' n} {φ : Fin (G'.r + 1) → Fin (G.r + 1)}
    {ψ : Fin (G''.r + 1) → Fin (G'.r + 1)} (h : IsGraphContraction p G G' φ) (h' : IsGraphContraction p G' G'' ψ) :
    IsGraphContraction p G G'' (φ ∘ ψ) := by
  refine ⟨h.1.comp h'.1, fun v => (h'.2.1 v).trans (h.2.1 _), fun w => (h.2.2.1 w).trans ⟨?_, ?_⟩, fun b => ?_,
    fun b => ?_⟩
  · rintro ⟨v, rfl, hv⟩
    obtain ⟨u, rfl, hu⟩ := (h'.2.2.1 v).1 hv
    exact ⟨u, rfl, hu⟩
  · rintro ⟨u, rfl, hu⟩
    exact ⟨ψ u, rfl, (h'.2.2.1 _).2 ⟨u, rfl, hu⟩⟩
  · obtain ⟨b1, a1, a2⟩ := h'.2.2.2.1 b
    obtain ⟨b2, a3, a4⟩ := h.2.2.2.1 b1
    exact ⟨b2, by rw [a3, a1]; rfl, a2.trans a4⟩
  · obtain ⟨b1, a1⟩ := h.2.2.2.2 b
    obtain ⟨b2, a2⟩ := h'.2.2.2.2 b1
    exact ⟨b2, conjCyc_trans a2 a1⟩

def flagInclusion (n : ℕ) (ε : Fin k' → Fin k) : GraphFlag k' n → GraphFlag k n := Sum.map (Prod.map ε id) id

variable (G : CuspidalGraphOfGroups F k n) {r : ℕ} (φ : Fin (r + 1) → Fin (G.r + 1)) (ρ : Fin (G.r + 1) → Fin (r + 1))
  (σ : Fin (G.r + 1) → F) (ε : Fin k' → Fin k) (hσ : ∀ v, ∀ d ∈ G.D v, σ v * d * (σ v)⁻¹ ∈ G.D (φ (ρ v)))
  (E : ∀ v, {b : GraphFlag k n // G.vx b = φ v} ≃ {b : GraphFlag k' n // ρ (G.vx (flagInclusion n ε b)) = v})

def contractedGraph : CuspidalGraphOfGroups F k' n where
  r := r
  D v := G.D (φ v)
  vx b := ρ (G.vx (flagInclusion n ε b))
  y b := σ (G.vx (flagInclusion n ε b)) * G.y (flagInclusion n ε b) * (σ (G.vx (flagInclusion n ε b)))⁻¹
  hy _ := hσ _ _ (G.hy _)
  t e := σ (G.vt (ε e)) * G.t (ε e) * (σ (G.vo (ε e)))⁻¹
  gv v := G.gv (φ v)
  nv v := G.nv (φ v)
  α v := G.α (φ v)
  β v := G.β (φ v)
  z v := G.z (φ v)
  ev v := (G.ev (φ v)).trans (E v)

theorem contractedGraph_big_iff (hE : ∀ v b, Cyc ((contractedGraph G φ ρ σ ε hσ E).y (E v b).1) = Cyc (G.y b.1)) (v : Fin (r + 1)) :
    Big p (contractedGraph G φ ρ σ ε hσ E) v ↔ Big p G (φ v) :=
  and_congr Iff.rfl (forall_congr' fun j => exists_congr fun d => and_congr Iff.rfl
    (Eq.congr_right (cyc_conj_eq_cyc_conj d (hE v (G.ev _ j)))))

theorem C_str (hE : ∀ v b, Cyc ((contractedGraph G φ ρ σ ε hσ E).y (E v b).1) = Cyc (G.y b.1)) (hS : IsStructureWithBivalentVertices p G x) :
    IsStructureWithBivalentVertices p (contractedGraph G φ ρ σ ε hσ E) x := by
  refine ⟨fun v => ⟨(hS.1 _).1, (hS.1 (φ v)).2.imp (contractedGraph_big_iff p G φ ρ σ ε hσ E hE v).2 fun h =>
    ⟨h.1, h.2.1, fun b hb => ?_⟩⟩, fun e => ?_, fun j => conjCyc_trans (hS.2.2 j) ⟨_, rfl⟩⟩
  · have h1 := hE v ((E v).symm ⟨b, hb⟩)
    rw [Equiv.apply_symm_apply] at h1
    exact (h.2.2 _ ((E v).symm ⟨b, hb⟩).2).trans h1.symm
  · show σ (G.vt (ε e)) * G.t (ε e) * (σ (G.vo (ε e)))⁻¹ *
      (σ (G.vo (ε e)) * G.y (Sum.inl (ε e, false)) * (σ (G.vo (ε e)))⁻¹) *
      (σ (G.vt (ε e)) * G.t (ε e) * (σ (G.vo (ε e)))⁻¹)⁻¹ *
      (σ (G.vt (ε e)) * G.y (Sum.inl (ε e, true)) * (σ (G.vt (ε e)))⁻¹) = 1
    rw [eq_inv_of_mul_eq_one_right (hS.2.1 (ε e))]
    group

theorem C_conn (hε : ∀ e, (∃ e', ε e' = e) ∨
      (ρ (G.vo e) = ρ (G.vt e) ∧ σ (G.vt e) * G.t e * (σ (G.vo e))⁻¹ = 1)) (hρ : ∀ v, ρ (φ v) = v)
    (hC : G.Conn p) : (contractedGraph G φ ρ σ ε hσ E).Conn p := by
  intro b h1 h2 h3 v v' f f'
  have h := hC (fun u g => b (ρ u) (g * (σ u)⁻¹))
    (fun u => (h1 _).comp_continuous (continuous_id.mul continuous_const))
    (fun u g d hd => by
      rw [← h2 (ρ u) (g * (σ u)⁻¹) _ (hσ u d hd)]
      congr 1
      group)
    (fun e g => by
      rcases hε e with ⟨e, rfl⟩ | ⟨a1, a2⟩
      · refine Eq.trans ?_ (h3 e (g * (σ (G.vt (ε e)))⁻¹))
        show b (ρ (G.vo (ε e))) _ = b (ρ (G.vo (ε e))) (_ * (σ (G.vt (ε e)) * G.t (ε e) * (σ (G.vo (ε e)))⁻¹))
        congr 1
        group
      · show b (ρ (G.vo e)) _ = b (ρ (G.vt e)) _
        rw [a1, mul_assoc g, eq_inv_of_mul_eq_one_right ((mul_assoc _ _ _).symm.trans a2)])
    (φ v) (φ v') (f * σ (φ v)) (f' * σ (φ v'))
  simp only [mul_inv_cancel_right] at h
  rwa [hρ v, hρ v'] at h

end
end AbsoluteGrothendieck.LevelTreeComparison.Gd
