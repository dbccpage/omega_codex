import Gln.AnabelianGeometry.CoveringTowers.Algebra.Burnside
import Gln.AnabelianGeometry.CoveringTowers.Exact.Image.Defs

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Image

open Matrix

variable {ι ι' L L' H : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Field L] [Field L']
  [Group H]

section Projection

variable (hι : (Fintype.card ι : L) ≠ 0)

def tracelessProjection : Matrix ι ι L →ₗ[L] traceless ι L :=
  (LinearMap.id - ((Fintype.card ι : L)⁻¹ • traceLinearMap ι L L).smulRight 1).codRestrict _ fun x => by
    simp [mul_right_comm _ x.trace, hι]

theorem coe_tracelessProjection (x : Matrix ι ι L) :
    (tracelessProjection hι x : Matrix ι ι L) = x - ((Fintype.card ι : L)⁻¹ * x.trace) • 1 := rfl

theorem tracelessProjection_coe (x : traceless ι L) : tracelessProjection hι x = x :=
  Subtype.ext (by simp [coe_tracelessProjection, mem_traceless.1 x.2])

def sandwich : Matrix ι ι L →ₗ[L] Matrix ι ι L →ₗ[L] Module.End L (traceless ι L) :=
  .mk₂ L (fun u w => tracelessProjection hι ∘ₗ LinearMap.mulLeftRight L (u, w) ∘ₗ (traceless ι L).subtype)
    (fun _ _ _ => LinearMap.ext fun _ => by simp [add_mul]) (fun _ _ _ => LinearMap.ext fun _ => by simp)
    (fun _ _ _ => LinearMap.ext fun _ => by simp [mul_add]) fun _ _ _ => LinearMap.ext fun _ => by simp

theorem sandwich_apply (u w : Matrix ι ι L) (x : traceless ι L) :
    sandwich hι u w x = tracelessProjection hι (u * x * w) := rfl

theorem sandwich_eq_adjoint (σ : H →* Matrix ι ι L) (e : H) : sandwich hι (σ e) (σ e⁻¹) = adjoint σ e :=
  LinearMap.ext fun x => tracelessProjection_coe hι (adjoint σ e x)

theorem trace_sandwich (u w : Matrix ι ι L) :
    LinearMap.trace L _ (sandwich hι u w) = u.trace * w.trace - (Fintype.card ι : L)⁻¹ * (u * w).trace := by
  have h : (LinearMap.mulLeftRight L (u, w) ∘ₗ (traceless ι L).subtype) ∘ₗ tracelessProjection hι =
      LinearMap.mulLeftRight L (u, w) - ((Fintype.card ι : L)⁻¹ • traceLinearMap ι L L).smulRight (u * w) :=
    LinearMap.ext fun x => by simp [coe_tracelessProjection, mul_sub, sub_mul]
  rw [sandwich, LinearMap.mk₂_apply, LinearMap.trace_comp_comm', h, map_sub, LinearMap.trace_smulRight,
    LinearMap.trace_eq_matrix_trace L (stdBasis L ι ι)]
  congr 1
  simp only [trace, diag, Fintype.sum_prod_type, Finset.sum_mul_sum, LinearMap.toMatrix_apply,
    stdBasis_eq_single]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [stdBasis, mul_apply, single_apply, ite_and]

end Projection

theorem finrank_traceless (hι : (Fintype.card ι : L) ≠ 0) :
    Module.finrank L (traceless ι L) + 1 = Fintype.card ι ^ 2 := by
  refine (Module.Dual.finrank_ker_add_one_of_ne_zero (f := traceLinearMap ι L L) fun h => hι ?_).trans ?_
  · simpa using LinearMap.congr_fun h 1
  · simp [Module.finrank_matrix, sq]

theorem trace_adjoint (hι : (Fintype.card ι : L) ≠ 0) (σ : H →* Matrix ι ι L) (e : H) :
    LinearMap.trace L _ (adjoint σ e) = (σ e).trace * (σ e⁻¹).trace - 1 := by
  rw [← sandwich_eq_adjoint hι, trace_sandwich, ← map_mul]
  simp [hι]

theorem span_adjoint_eq_top_iff (hι : (Fintype.card ι : L) ≠ 0) (σ : H →* Matrix ι ι L) {n : ℕ}
    (hn : n + 1 = Fintype.card ι ^ 2) :
    Submodule.span L (Set.range (adjoint σ)) = ⊤ ↔ ∃ c : Fin n × Fin n → H,
      (of fun i j => (σ (c i * c j)).trace * (σ (c i * c j)⁻¹).trace - 1).det ≠ 0 := by
  have b := Module.finBasisOfFinrankEq L (traceless ι L)
    (Nat.succ_injective ((finrank_traceless hι).trans hn.symm))
  rw [← Burnside.span_linearEquiv_eq_top_iff (LinearMap.toMatrix b b),
    Burnside.span_eq_top_iff_discriminant_ne_zero]
  simp only [Burnside.discriminant, ← LinearMap.toMatrix_mul, ← LinearMap.trace_eq_matrix_trace,
    ← map_mul, trace_adjoint hι]

theorem span_adjoint_eq_top_of_ker_le {A : Type} [CommRing A] {φ : A →+* L} {φ' : A →+* L'}
    (hφ : ∀ a, φ' a = 0 → φ a = 0) (hι : (Fintype.card ι : L) ≠ 0) (hc : Fintype.card ι' = Fintype.card ι)
    {σ : H →* Matrix ι ι L} {σ' : H →* Matrix ι' ι' L'}
    (hτ : ∀ e, ∃ a, (σ e).trace = φ a ∧ (σ' e).trace = φ' a)
    (h : Submodule.span L (Set.range (adjoint σ)) = ⊤) :
    Submodule.span L' (Set.range (adjoint σ')) = ⊤ := by
  choose τ h₁ h₂ using hτ
  have hι' : (Fintype.card ι' : L') ≠ 0 := mt (by simpa [hc] using hφ (Fintype.card ι)) hι
  obtain ⟨c, h⟩ := (span_adjoint_eq_top_iff hι σ (finrank_traceless hι)).1 h
  refine (span_adjoint_eq_top_iff hι' σ' (hc ▸ finrank_traceless hι)).2 ⟨c, mt ?_ h⟩
  simp only [h₁, h₂]
  simpa only [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map, of_apply, map_sub, map_mul, map_one]
    using hφ (of fun i j => τ (c i * c j) * τ (c i * c j)⁻¹ - 1).det

end MainClauses.AnabelianReciprocity.Tower.Exact.Image
