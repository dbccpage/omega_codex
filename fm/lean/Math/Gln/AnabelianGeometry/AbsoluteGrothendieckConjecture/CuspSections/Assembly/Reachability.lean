import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.SharpCount.SurfaceGroupHomomorphisms
namespace AbsoluteGrothendieck.TruncatedMagnusSeries.Top
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProPTreeDecomposition AbsoluteGrothendieck.TruncatedMagnusSeries
variable (p : ℕ) [Fact p.Prime]

theorem top_reach_all {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {n k r : ℕ}
    {x : Fin n → F} {z : Fin k → F} {D : Fin r → Subgroup F} {o t : Fin k → Fin r} {a a' : Fin k → F}
    {gv nv : Fin r → ℕ} {α β : ∀ v, Fin (gv v) → D v} {y : ∀ v, Fin (nv v) → D v}
    (hG : GraphOf p x z D o t a a' gv nv α β y) (P : Fin r → F → Prop) (v0 : Fin r) (g0 : F)
    (h0 : P v0 g0) (hE : ∀ s g, P (o s) (g * a s) ↔ P (t s) (g * a' s)) : ∀ v, ∃ g, P v g := by
  classical
  have hc := hG.2.2.2.2
  intro v
  have key := hc (fun v _ => if ∃ g, P v g then 1 else 0) (fun v => IsLocallyConstant.const _)
    (fun _ _ _ _ => rfl) (fun s g => by
      have : (∃ g, P (o s) g) ↔ ∃ g, P (t s) g := by
        constructor
        · rintro ⟨g, hg⟩
          exact ⟨_, (hE s (g * (a s)⁻¹)).1 (by simpa using hg)⟩
        · rintro ⟨g, hg⟩
          exact ⟨_, (hE s (g * (a' s)⁻¹)).2 (by simpa using hg)⟩
      simp only [this]) v v0 1 1
  simp only [if_pos (⟨g0, h0⟩ : ∃ g, P v0 g)] at key
  by_contra hn
  rw [if_neg hn] at key
  exact zero_ne_one key

theorem top_reach : JumpsGenerateGroup p := by
  classical
  intro F _ _ _ _ _ _ n k r x z D o t a a' gv nv α β y hP hG K P v0 g0 hK h0 hE hD hJ
  have hc := hG.2.2.2.2
  choose γ hγ using top_reach_all p hG P v0 g0 h0 hE
  by_contra hne
  obtain ⟨w, hw⟩ : ∃ w, w ∉ K := by
    by_contra h
    exact hne (eq_top_iff.2 fun w _ => by_contra fun h' => h ⟨w, h'⟩)
  obtain ⟨m, ⟨hml, hmm⟩, ⟨u, hu⟩, hmK⟩ := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SharpEdgeCount.frattini_exists_hom_zmod_vanishing_on_closed_proper p hP K hK hw
  have hm1 : m 1 = 0 := hmK 1 K.one_mem
  have hmi : ∀ g, m g⁻¹ = - m g := fun g => by
    have := hmm g⁻¹ g
    rw [inv_mul_cancel, hm1] at this
    exact eq_neg_of_add_eq_zero_left this.symm
  have key := hc (fun v g => m g - m (γ v)) (fun v => hml.comp fun c => c - m (γ v))
    (fun v g d hd => by
      show m (g * d) - _ = m g - _
      rw [hmm, hmK d (hD v _ (hγ v) hd), add_zero])
    (fun s g => by
      have h1 := (hE s (γ (o s) * (a s)⁻¹)).1 (by simpa using hγ (o s))
      have h2 := hmK _ (hJ _ _ _ (hγ (t s)) h1)
      rw [hmm, hmm, hmm, hmi, hmi] at h2
      show m (g * a s) - _ = m (g * a' s) - _
      rw [hmm, hmm]
      linear_combination (-1 : ZMod p) * h2) v0 v0 u 1
  simp only [hm1] at key
  exact hu (by linear_combination key)

end AbsoluteGrothendieck.TruncatedMagnusSeries.Top
