import Mathlib
import Gln.AnabelianGeometry.Foundations.Lattices.IdempotentConjugation.CompatibleMatrices

noncomputable section

namespace PadicSections
namespace G
namespace PrimitiveUnitTarget

open TruncatedWittModel WordOperatorAppend WordRepresentedFamily RestrictedMatrixDescent Matrix

variable {W : Type} [CommRing W] {p : W} {Sg : Type}
variable (M : Model W p Sg) (e k : ∀ κ, M.L κ →ₗ[PowerQuotientRing W p κ] M.L κ)
  (hk : ∀ κ, e κ * k κ * e κ = k κ) (he : ∀ κ, e κ * e κ = e κ)
  (b : ∀ κ, Module.Basis (Fin 2) (PowerQuotientRing W p κ) (LinearMap.range (e κ)))

include he in
theorem e_fix (κ : ℕ) (y : LinearMap.range (e κ)) : e κ (y : M.L κ) = y := by
  obtain ⟨_, z, rfl⟩ := y
  exact LinearMap.congr_fun (he κ) z

include hk he in
theorem e_k (κ : ℕ) (v : M.L κ) : e κ (k κ v) = k κ v := by
  conv_lhs => rw [← hk κ]
  conv_rhs => rw [← hk κ]
  exact LinearMap.congr_fun (he κ) _

include he in
theorem nonscalar (c : ℕ) (hns : ∀ r : PowerQuotientRing W p c, k c ≠ r • e c) :
    ¬ (RestrictionMatrix M e k hk b c 1 0 = 0 ∧ RestrictionMatrix M e k hk b c 0 1 = 0 ∧
      RestrictionMatrix M e k hk b c 0 0 = RestrictionMatrix M e k hk b c 1 1) := by
  rintro ⟨h10, h01, hd⟩
  apply hns (RestrictionMatrix M e k hk b c 0 0)
  have hM : RestrictionMatrix M e k hk b c = (RestrictionMatrix M e k hk b c 0 0) • (1 : Matrix (Fin 2) (Fin 2) (PowerQuotientRing W p c)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h10, h01, hd]
  have hK : restrictToRange M e k hk c = (RestrictionMatrix M e k hk b c 0 0) • LinearMap.id := by
    apply (LinearMap.toMatrix (b c) (b c)).injective
    rw [LinearEquiv.map_smul, LinearMap.toMatrix_id]
    exact hM
  refine LinearMap.ext fun x => ?_
  have hee : e c (e c x) = e c x := LinearMap.congr_fun (he c) x
  have hkx : k c x = k c (e c x) := by
    conv_lhs => rw [← hk c]
    conv_rhs => rw [← hk c]
    show e c (k c (e c x)) = e c (k c (e c (e c x)))
    rw [hee]
  rw [LinearMap.smul_apply, hkx]
  change (restrictToRange M e k hk c ⟨e c x, LinearMap.mem_range_self _ _⟩ : M.L c) = _
  rw [hK]
  rfl

include he in
theorem bad_target (hA : M.IsNonemptyWordModel)
    (hb : ∀ κ i, M.ps κ ((b (κ + 1) i : M.L (κ + 1)) : M.A (κ + 1)) = ((b κ i : M.L κ) : M.A κ))
    (hw : ∀ κ, ∃ w, Rep M κ (k κ) w ∧ Rep M (κ + 1) (k (κ + 1)) w) (c κ : ℕ) (hcκ : c ≤ κ)
    (Y : Fin 2 → PowerQuotientRing W p κ)
    (hY : ∀ r : PowerQuotientRing W p c, RestrictionMatrix M e k hk b c *ᵥ (fun i => phi κ c hcκ (Y i)) ≠
      r • (fun i => phi κ c hcκ (Y i)))
    (y : LinearMap.range (e κ)) (hy : ⇑((b κ).repr y) = Y) :
    ∀ (r : PowerQuotientRing W p κ) (z : M.L κ), k κ y - r • (y : M.L κ) ≠
      (Ideal.Quotient.mk (Ideal.span {p ^ κ}) (p ^ c) : PowerQuotientRing W p κ) • z := by
  intro r z hz
  set π : PowerQuotientRing W p κ := Ideal.Quotient.mk (Ideal.span {p ^ κ}) (p ^ c) with hπd
  have h1 : restrictToRange M e k hk κ y - r • y =
      π • (⟨e κ z, LinearMap.mem_range_self _ _⟩ : LinearMap.range (e κ)) := by
    apply Subtype.ext
    have := congrArg (e κ) hz
    rw [map_sub, map_smul, map_smul, e_k M e k hk he, e_fix M e he] at this
    exact this
  have h2 := congrArg (fun v => ⇑((b κ).repr v)) h1
  simp only [map_sub, map_smul, Finsupp.coe_sub, Finsupp.coe_smul] at h2
  rw [← LinearMap.toMatrix_mulVec_repr (b κ) (b κ), hy] at h2
  apply hY (phi κ c hcκ r)
  funext i
  have h3 := congrArg (fun v => phi κ c hcκ (v i)) h2
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub,
    map_mul] at h3
  have hπ : phi κ c hcκ π = 0 := by
    rw [hπd, phi_mk]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  have hmd := mat_down M e k hk b hA hb hw c κ hcκ
  simp only [RestrictionMatrix] at hmd ⊢
  rw [hπ, zero_mul, sub_eq_zero, RingHom.map_mulVec, hmd] at h3
  simpa [Function.comp_def] using h3

theorem prim_unit (κ : ℕ) (bb : Module.Basis (Fin 2) (PowerQuotientRing W p κ) (LinearMap.range (e κ)))
    (hdiv : ∀ a : PowerQuotientRing W p κ, IsUnit a ∨
      ∃ t, a = (Ideal.Quotient.mk (Ideal.span {p ^ κ}) p : PowerQuotientRing W p κ) * t)
    (x : M.L κ) (hx : e κ x = x)
    (hprim : ¬ ∃ y : M.L κ, x = (Ideal.Quotient.mk (Ideal.span {p ^ κ}) p : PowerQuotientRing W p κ) • y) :
    IsUnit (bb.repr ⟨x, x, hx⟩ 0) ∨ IsUnit (bb.repr ⟨x, x, hx⟩ 1) := by
  by_contra h
  push Not at h
  obtain ⟨h0, h1⟩ := h
  obtain ⟨t0, ht0⟩ := (hdiv _).resolve_left h0
  obtain ⟨t1, ht1⟩ := (hdiv _).resolve_left h1
  apply hprim
  refine ⟨((t0 • bb 0 + t1 • bb 1 : LinearMap.range (e κ)) : M.L κ), ?_⟩
  have hs := bb.sum_repr ⟨x, x, hx⟩
  rw [Fin.sum_univ_two, ht0, ht1] at hs
  have := congrArg (fun z : LinearMap.range (e κ) => (z : M.L κ)) hs
  simp only at this
  rw [← this]
  simp [mul_smul, smul_add]

end PrimitiveUnitTarget
end G
end PadicSections
