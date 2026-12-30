import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.ProLQuotients.ExistenceAndFactorisation

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.ProLQuotients
open AbsoluteGrothendieck.ProfiniteNodalTheorem (PresAll)
open AbsoluteGrothendieck.NodalDataConverse (NodalGraphShape Grd)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {G F1 : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Group F1] [TopologicalSpace F1] [T2Space F1] {k n : ℕ} {S : NodalGraphShape k n} (A : Grd G S)

def flagElementInVertexGroup (w : Fin (S.r + 1)) (b : S.Fa w) : A.D w := ⟨A.y b.1, by have h := A.hy b.1; rwa [b.2] at h⟩

theorem proP_quotient_universal_property {D1 : Fin (S.r + 1) → Type} [∀ w : Fin (S.r + 1), Group (D1 w)]
    [∀ w : Fin (S.r + 1), TopologicalSpace (D1 w)] {q : G →* F1} (hq : gr_UP p q)
    (r : ∀ w : Fin (S.r + 1), A.D w →* D1 w) (hr : ∀ w : Fin (S.r + 1), Continuous (r w) ∧ Function.Surjective (r w))
    (i : ∀ w : Fin (S.r + 1), D1 w →* F1) (hi : ∀ w : Fin (S.r + 1), Continuous (i w) ∧ ∀ d : A.D w, i w (r w d) = q d)
    (d : ∀ w : Fin (S.r + 1), S.Fa w → A.D w)
    (he : ∀ e : Fin k, A.t e * A.y (Sum.inl (e, false)) * (A.t e)⁻¹ * A.y (Sum.inl (e, true)) = 1)
    (hP : PresAll A.gr) :
    NodalDataConverse.IsProPFundamentalGroup p (fun (w : Fin (S.r + 1)) (b : S.Fa w) => r w (d w b * flagElementInVertexGroup A w b * (d w b)⁻¹)) i
      fun e : Fin k => q (d _ (S.ft e) * A.t e * (d _ (S.fo e) : G)⁻¹) := by
  refine ⟨fun w => (hi w).1, fun e => ?_, fun P _ _ hp φ s hφ hc => ?_⟩
  · simp only [(hi _).2, ← map_inv, ← map_mul]
    rw [← map_one q]
    congr 1
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, flagElementInVertexGroup]
    rw [eq_inv_of_mul_eq_one_right (he e)]
    group
  let φ' : ∀ w : Fin (S.r + 1), A.D w →* P := fun w => (φ w).comp (r w)
  let s' : Fin k → P := fun e => (φ' _ (d _ (S.ft e)))⁻¹ * s e * φ' _ (d _ (S.fo e))
  obtain ⟨a, ⟨a1, a2, a3, a4⟩, hu⟩ := hP P φ' s' (fun w => (hφ w).comp_continuous (hr w).1) fun e => by
    have h := hc e
    simp only [map_mul, map_inv] at h
    change (φ _ (r _ (d _ (S.ft e))))⁻¹ * s e * φ _ (r _ (d _ (S.fo e))) * φ _ (r _ (flagElementInVertexGroup A _ (S.fo e))) *
      ((φ _ (r _ (d _ (S.ft e))))⁻¹ * s e * φ _ (r _ (d _ (S.fo e))))⁻¹ * φ _ (r _ (flagElementInVertexGroup A _ (S.ft e))) = 1
    generalize φ _ (r _ (d _ (S.ft e))) = x1 at h ⊢
    generalize φ _ (r _ (d _ (S.fo e))) = x2 at h ⊢
    generalize φ _ (r _ (flagElementInVertexGroup A _ (S.ft e))) = x3 at h ⊢
    generalize φ _ (r _ (flagElementInVertexGroup A _ (S.fo e))) = x4 at h ⊢
    calc _ = x1⁻¹ * (s e * (x2 * x4 * x2⁻¹) * (s e)⁻¹ * (x1 * x3 * x1⁻¹)) * x1 := by group
      _ = 1 := by rw [h]; group
  obtain ⟨ψ, ψ1, ψ2⟩ := gr_up_fac q hq P a.1 hp a1
  have a5 : ∀ (w : Fin (S.r + 1)) (x : A.D w), a.1 x = a.2 w * φ' w x * (a.2 w)⁻¹ := a3
  have a6 : ∀ e : Fin k, a.1 (A.t e) = a.2 (S.vt e) * s' e * (a.2 (S.vo e))⁻¹ := a4
  refine ⟨(ψ, a.2), ⟨ψ1, a2, fun w x => ?_, fun e => ?_⟩, fun b ⟨b1, b2, b3, b4⟩ => ?_⟩
  · obtain ⟨x, rfl⟩ := (hr w).2 x
    rw [(hi w).2, ψ2]
    exact a5 w x
  · simp only [ψ2, map_mul, map_inv, a5, a6, s']
    group
  have b5 : ∀ (w : Fin (S.r + 1)) (x : A.D w), b.1 (q x) = b.2 w * φ' w x * (b.2 w)⁻¹ := fun w x =>
    (hi w).2 x ▸ b3 w (r w x)
  have key := hu (b.1.comp q, b.2) ⟨b1.comp_continuous hq.1, b2, b5, fun e => by
    have h := b4 e
    simp only [map_mul, map_inv, b5] at h
    change b.1 (q (A.t e)) = b.2 (S.vt e) * s' e * (b.2 (S.vo e))⁻¹
    rw [mul_inv_eq_iff_eq_mul, ← eq_inv_mul_iff_mul_eq] at h
    rw [h]
    simp only [s']
    group⟩
  subst key
  refine Prod.ext (MonoidHom.ext fun x => ?_) rfl
  obtain ⟨x, rfl⟩ := hq.2.1 x
  exact (ψ2 x).symm

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
