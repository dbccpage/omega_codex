import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.NodeGraph.Statements

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F D : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  [T2Space D] [TotallyDisconnectedSpace D] {n G : ℕ} {x : Fin n → F} {A B : Fin G → (⊤ : Subgroup D)}
  {i i' : F →* D} {r : D →* F} {t : Fin n → D} {c0 : Fin n}

theorem pre_swap (hP : ProP p F) (hD : Dbl p x A B i i' r t c0) :
    ∃ (r0 : D →* F) (τ : D ≃* D), Continuous r0 ∧ (∀ z, r0 (i z) = z) ∧ (∀ z, r0 (i' z) = z) ∧
      (∀ c, r0 (t c) = 1) ∧ Continuous τ ∧ (∀ z, τ (i z) = i' z) ∧ (∀ z, τ (i' z) = i z) ∧
      (∀ c, τ (t c) = (t c)⁻¹) ∧ (∀ d, τ (τ d) = d) ∧ ∀ d, r0 (τ d) = r0 d := by
  have hPD : ProP p D := hD.1
  have hc0 : t c0 = 1 := hD.2.2.2.2.2.2.2.1
  have hrel : ∀ c, i (x c) = t c * i' (x c) * (t c)⁻¹ := hD.2.2.2.2.2.2.2.2.1
  have hUP := hD.2.2.2.2.2.2.2.2.2.1
  obtain ⟨r0, ⟨h1, h2, h3, h4⟩, hu0⟩ := hUP F hP (MonoidHom.id F) (MonoidHom.id F) 1
    continuous_id continuous_id rfl (fun c => by simp)
  obtain ⟨h, ⟨hc, hi, hi', ht⟩, -⟩ := hUP D hPD i' i (fun c => (t c)⁻¹) hD.2.2.2.1 hD.2.2.1
    (by show (t c0)⁻¹ = 1; rw [hc0, inv_one]) (fun c => by rw [hrel c]; group)
  have ht' : ∀ c, h (t c) = (t c)⁻¹ := ht
  have e : h.comp h = MonoidHom.id D := ExistsUnique.unique (hUP D hPD i i' t hD.2.2.1 hD.2.2.2.1 hc0 hrel)
    (y₁ := h.comp h) (y₂ := MonoidHom.id D)
    ⟨hc.comp hc, fun z => by simp [hi, hi'], fun z => by simp [hi, hi'], fun c => by simp [ht', map_inv]⟩
    ⟨continuous_id, fun z => rfl, fun z => rfl, fun c => rfl⟩
  have hinv : ∀ d, h (h d) = d := fun d => by simpa using DFunLike.congr_fun e d
  have hr : r0.comp h = r0 := hu0 (r0.comp h) ⟨h1.comp hc, fun z => by simp [hi, h3], fun z => by simp [hi', h2],
    fun c => by simp [ht', map_inv, h4]⟩
  refine ⟨r0, { toFun := h, invFun := h, left_inv := hinv, right_inv := hinv, map_mul' := h.map_mul },
    h1, h2, h3, h4, hc, hi, hi', ht', hinv, fun d => ?_⟩
  exact DFunLike.congr_fun hr d
end
end
end AbsoluteGrothendieck.MarkedGraphOfGroups
