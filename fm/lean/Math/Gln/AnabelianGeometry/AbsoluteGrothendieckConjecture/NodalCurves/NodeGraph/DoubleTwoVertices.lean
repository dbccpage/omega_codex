import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.NodeGraph.TreeStabilisers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.DoubleFunctoriality.DoubleGenerators

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProPTreeDecomposition AbsoluteGrothendieck.MarkedGraphOfGroups.Fn MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {F D : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D] [TotallyDisconnectedSpace D]
  {n G : ℕ} {x : Fin n → F} {A B : Fin G → (⊤ : Subgroup D)} {j : Fin 2 → (F →* D)} {r : D →* F}
  {t : Fin n → D} {c0 : Fin n}

theorem two_vertex_double_connected (hD : Dbl p x A B (j 0) (j 1) r t c0) (b : Fin 2 → D → ZMod p)
    (hb : ∀ v : Fin 2, IsLocallyConstant (b v))
    (h1 : ∀ (v : Fin 2) (f : D), ∀ d ∈ (j v).range, b v (f * d) = b v f)
    (h2 : ∀ (e : Fin n) (f : D), b 1 (f * t e) = b 0 f) (v v' : Fin 2) (f f' : D) : b v f = b v' f' := by
  have h0 : ∀ f : D, b 1 f = b 0 f := fun f => by
    have := h2 c0 f
    rwa [hD.2.2.2.2.2.2.2.1, mul_one] at this
  let H : Subgroup D :=
    { carrier := {d | ∀ f : D, b 0 (f * d) = b 0 f}
      mul_mem' := fun {a a'} ha ha' f => by rw [← mul_assoc, ha', ha]
      one_mem' := fun f => by rw [mul_one]
      inv_mem' := fun {a} ha f => by rw [← ha (f * a⁻¹), inv_mul_cancel_right] }
  have hH : IsClosed (H : Set D) := by
    have e : (H : Set D) = ⋂ f : D, {d | b 0 (f * d) = b 0 f} := by
      ext d
      rw [Set.mem_iInter]
      exact Iff.rfl
    rw [e]
    exact isClosed_iInter fun f =>
      ((hb 0).comp_continuous (continuous_const.mul continuous_id)).isClosed_fiber (b 0 f)
  have hall := fn_gen hD H hH (fun z f => h1 0 f _ ⟨z, rfl⟩)
    (fun z f => by rw [← h0, ← h0]; exact h1 1 f _ ⟨z, rfl⟩) (fun c f => by rw [← h0]; exact h2 c f)
  have hc : ∀ (v : Fin 2) (f : D), b v f = b 0 1 := by
    intro v f
    have h3 : b 0 f = b 0 1 := by
      have := hall f 1
      rwa [one_mul] at this
    induction v using Fin.cases with
    | zero => exact h3
    | succ w =>
      rw [Subsingleton.elim w 0]
      exact (h0 f).trans h3
  rw [hc, hc v']

theorem two_vertex_double_presentation (hD : Dbl p x A B (j 0) (j 1) r t c0) (P : Type) [Group P] [Finite P] (hP : IsPGroup p P)
    (φ : ∀ v : Fin 2, (j v).range →* P) (s : Fin n → P) (hφ : ∀ v : Fin 2, IsLocallyConstant (φ v))
    (h : ∀ e : Fin n, s e * (φ 1 ((j 1).rangeRestrict (x e)))⁻¹ * (s e)⁻¹ * φ 0 ((j 0).rangeRestrict (x e)) = 1) :
    ∃ (ψ : D →* P) (q : Fin 2 → P), IsLocallyConstant ψ ∧
      (∀ (v : Fin 2) (d : (j v).range), ψ d = q v * φ v d * (q v)⁻¹) ∧
      ∀ e : Fin n, ψ (t e) = q 0 * s e * (q 1)⁻¹ := by
  letI : TopologicalSpace P := ⊥
  haveI : DiscreteTopology P := ⟨rfl⟩
  have c0' : Continuous (j 0).rangeRestrict := hD.2.2.1.subtype_mk _
  have c1 : Continuous (j 1).rangeRestrict := hD.2.2.2.1.subtype_mk _
  obtain ⟨ψ, ⟨hψ, a0, a1, a2⟩, -⟩ := hD.2.2.2.2.2.2.2.2.2.1 P (proP_of_finite_isPGroup hP) ((φ 0).comp (j 0).rangeRestrict)
    ((MulAut.conj (s c0)).toMonoidHom.comp ((φ 1).comp (j 1).rangeRestrict)) (fun e => s e * (s c0)⁻¹)
    ((hφ 0).continuous.comp c0')
    ((continuous_of_discreteTopology (f := MulAut.conj (s c0))).comp ((hφ 1).continuous.comp c1))
    (mul_inv_cancel _) (fun e => by
      have h3 := eq_inv_of_mul_eq_one_right (h e)
      show φ 0 _ = s e * (s c0)⁻¹ * (s c0 * φ 1 ((j 1).rangeRestrict (x e)) * (s c0)⁻¹) * (s e * (s c0)⁻¹)⁻¹
      rw [h3]
      group)
  refine ⟨ψ, ![1, s c0], (IsLocallyConstant.iff_continuous _).2 hψ, ?_, fun e => ?_⟩
  · rintro v ⟨_, z, rfl⟩
    induction v using Fin.cases with
    | zero =>
      show ψ (j 0 z) = 1 * φ 0 ((j 0).rangeRestrict z) * 1⁻¹
      rw [a0, one_mul, inv_one, mul_one]
      rfl
    | succ w =>
      obtain rfl := Subsingleton.elim w 0
      exact a1 z
  · show ψ (t e) = 1 * s e * (s c0)⁻¹
    rw [a2, one_mul]
end
end AbsoluteGrothendieck.MarkedGraphOfGroups
