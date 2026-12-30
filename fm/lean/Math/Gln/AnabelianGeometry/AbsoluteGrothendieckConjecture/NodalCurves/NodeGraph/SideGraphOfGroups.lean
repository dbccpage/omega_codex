import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.NodeGraph.VertexFlagCount

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem pre_build {F X Φ : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {g n k r : ℕ}
    (x : Fin n → F) (c : Fin k → F) (S : X → Subgroup F) (gv nv : X → ℕ)
    (α β : ∀ ω : X, Fin (gv ω) → S ω) (y : ∀ ω : X, Fin (nv ω) → S ω) (ωs : Φ → X) (a cf : Φ → F)
    (ι : Fin (r + 1) → X) (fl : GraphFlag k n → Φ) (vx : GraphFlag k n → Fin (r + 1))
    (hvx : ∀ b : GraphFlag k n, ι (vx b) = ωs (fl b))
    (E : ∀ v : Fin (r + 1), {f : Φ // ωs f = ι v} ≃ {b : GraphFlag k n // vx b = v})
    (hE : ∀ (v : Fin (r + 1)) (f : {f : Φ // ωs f = ι v}), fl (E v f).1 = f.1)
    (hc : ∀ (e : Fin k) (s : Bool), cf (fl (Sum.inl (e, s))) = c e)
    (hx : ∀ j : Fin n, cf (fl (Sum.inr j)) = x j)
    (h1 : ∀ ω : X, IsClosed (S ω : Set F) ∧ MarkSys p (α ω) (β ω) (y ω) ∧
      ∃ φ : Fin (nv ω) ≃ {f : Φ // ωs f = ω}, ∀ e : Fin (nv ω), ∃ u ∈ S ω, Cyc (y ω e : F) =
        Cyc (u * ((a (φ e))⁻¹ * cf (φ e) * a (φ e)) * u⁻¹))
    (h2 : ∀ f : Φ, (a f)⁻¹ * cf f * a f ∈ S (ωs f))
    (hcnt : (∑ v : Fin (r + 1), gv (ι v)) + k = g + r)
    (hcon : ∀ b : Fin (r + 1) → F → ZMod p, (∀ v : Fin (r + 1), IsLocallyConstant (b v)) →
      (∀ (v : Fin (r + 1)) (f : F), ∀ d ∈ S (ι v), b v (f * d) = b v f) →
      (∀ (e : Fin k) (z : F), b (vx (Sum.inl (e, false))) (z * a (fl (Sum.inl (e, false)))) =
        b (vx (Sum.inl (e, true))) (z * a (fl (Sum.inl (e, true))))) →
      ∀ (v v' : Fin (r + 1)) (f f' : F), b v f = b v' f') :
    ∃ G : CuspidalGraphOfGroups F k n, G.Str p x ∧ G.Conn p ∧ G.Cnt g ∧ ∀ e : Fin k, ConjCyc (c e) (G.c e) := by
  choose hcl hmk φ hφ using h1
  have hinv : ∀ w : F, Cyc w⁻¹ = Cyc w := fun w => by
    unfold Cyc
    rw [Subgroup.zpowers_inv]
  let y0 : GraphFlag k n → F := fun b => (a (fl b))⁻¹ * cf (fl b) * a (fl b)
  let Y : GraphFlag k n → F := fun b => match b with
    | Sum.inl (_, true) => (y0 b)⁻¹
    | _ => y0 b
  have hY : ∀ b : GraphFlag k n, Y b = y0 b ∨ Y b = (y0 b)⁻¹ := by
    rintro (⟨e, _ | _⟩ | j)
    exacts [Or.inl rfl, Or.inr rfl, Or.inl rfl]
  have hy : ∀ b : GraphFlag k n, Y b ∈ S (ι (vx b)) := fun b => by
    rw [hvx]
    rcases hY b with h | h <;> rw [h]
    exacts [h2 _, inv_mem (h2 _)]
  refine ⟨⟨r, fun v => S (ι v), vx, Y, hy,
    fun e => (a (fl (Sum.inl (e, true))))⁻¹ * a (fl (Sum.inl (e, false))), fun v => gv (ι v),
    fun v => nv (ι v), fun v => α (ι v), fun v => β (ι v), fun v => y (ι v),
    fun v => (φ (ι v)).trans (E v)⟩, ⟨fun v => ⟨hcl _, hmk _, fun j => ?_⟩, fun e => ?_, fun j => ?_⟩,
    fun b q1 q2 q3 => hcon b q1 q2 fun e z => ?_, hcnt, fun e => ?_⟩
  · obtain ⟨u, hu, h⟩ := hφ (ι v) j
    refine ⟨u, hu, ?_⟩
    show Cyc (y (ι v) j : F) = Cyc (u * Y (E v (φ (ι v) j)).1 * u⁻¹)
    have h0 : y0 (E v (φ (ι v) j)).1 = (a (φ (ι v) j))⁻¹ * cf (φ (ι v) j) * a (φ (ι v) j) := by
      simp only [y0, hE]
    rcases hY (E v (φ (ι v) j)).1 with q | q
    · rw [q, h0, h]
    · rw [q, h0, h, ← hinv]
      congr 1
      group
  · show (a (fl (Sum.inl (e, true))))⁻¹ * a (fl (Sum.inl (e, false))) * y0 (Sum.inl (e, false)) *
      ((a (fl (Sum.inl (e, true))))⁻¹ * a (fl (Sum.inl (e, false))))⁻¹ * (y0 (Sum.inl (e, true)))⁻¹ = 1
    simp only [y0, hc]
    group
  · refine ⟨(a (fl (Sum.inr j)))⁻¹, ?_⟩
    show Cyc (y0 (Sum.inr j)) = _
    simp only [y0, hx, inv_inv]
  · have := q3 e (z * a (fl (Sum.inl (e, true))))
    change b (vx (Sum.inl (e, false))) (z * a (fl (Sum.inl (e, true))) *
      ((a (fl (Sum.inl (e, true))))⁻¹ * a (fl (Sum.inl (e, false))))) = _ at this
    rw [mul_assoc, mul_inv_cancel_left] at this
    exact this
  · refine ⟨(a (fl (Sum.inl (e, true))))⁻¹, ?_⟩
    show Cyc (y0 (Sum.inl (e, true)))⁻¹ = _
    rw [hinv]
    simp only [y0, hc, inv_inv]
end
end AbsoluteGrothendieck.MarkedGraphOfGroups
