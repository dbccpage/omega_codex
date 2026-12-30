import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierStableForms.GaloisTransport
import Gln.AnabelianGeometry.Foundations.Curves.AutomorphismAction.PushforwardDimension
import Gln.AnabelianGeometry.Foundations.Curves.ConverseTheorem.Part01

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem derivation_unique_of_pow_eq_zero {F : Type} [Field F] (p : ℕ) (t₀ : F) (δ₁ δ₂ : F → F)
    (hexp : ∀ f : F, ∃ a : Fin p → F, f = ∑ i, a i ^ p * t₀ ^ (i : ℕ))
    (hadd₁ : ∀ x y, δ₁ (x + y) = δ₁ x + δ₁ y) (hadd₂ : ∀ x y, δ₂ (x + y) = δ₂ x + δ₂ y)
    (hmul₁ : ∀ x y, δ₁ (x * y) = x * δ₁ y + y * δ₁ x) (hmul₂ : ∀ x y, δ₂ (x * y) = x * δ₂ y + y * δ₂ x)
    (hp₁ : ∀ x, δ₁ (x ^ p) = 0) (hp₂ : ∀ x, δ₂ (x ^ p) = 0)
    (ht : δ₁ t₀ = δ₂ t₀) : ∀ f, δ₁ f = δ₂ f := by
  have hone : ∀ δ : F → F, (∀ x y, δ (x * y) = x * δ y + y * δ x) → δ 1 = 0 := by
    intro δ hm
    have h := hm 1 1
    simp only [one_mul] at h
    have : δ 1 + δ 1 = δ 1 + 0 := by rw [add_zero]; exact h.symm
    exact add_left_cancel this
  have hpow : ∀ n : ℕ, δ₁ (t₀ ^ n) = δ₂ (t₀ ^ n) := by
    intro n
    induction n with
    | zero => rw [pow_zero, hone δ₁ hmul₁, hone δ₂ hmul₂]
    | succ n ih => rw [pow_succ, hmul₁, hmul₂, ih, ht]
  intro f
  obtain ⟨a, rfl⟩ := hexp f
  let φ₁ : F →+ F := AddMonoidHom.mk' δ₁ hadd₁
  let φ₂ : F →+ F := AddMonoidHom.mk' δ₂ hadd₂
  have e1 : δ₁ (∑ i, a i ^ p * t₀ ^ (i : ℕ)) = φ₁ (∑ i, a i ^ p * t₀ ^ (i : ℕ)) := rfl
  have e2 : δ₂ (∑ i, a i ^ p * t₀ ^ (i : ℕ)) = φ₂ (∑ i, a i ^ p * t₀ ^ (i : ℕ)) := rfl
  rw [e1, e2, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  show δ₁ (a i ^ p * t₀ ^ (i : ℕ)) = δ₂ (a i ^ p * t₀ ^ (i : ℕ))
  rw [hmul₁, hmul₂, hp₁, hp₂, hpow]

theorem derivation_lift_comm (hDe2 : DerivationStatementTwo) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω)
    (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) (σ : Ω ≃ₐ[K] Ω) (f : C.F) :
    Δ.dr ((C.lift σ).σ f) = (C.lift σ).σ (Δ.dr f) := by
  have : CharP K p := hU.1
  have : CharP C.F p := charP_of_injective_algebraMap (algebraMap K C.F).injective p
  set l := C.lift σ with hl
  have hl2 : ∀ f ∈ C.F₀, l.σ f = f := (hC.2.2.2.2.2.2.1 σ).2
  have hde := hDe2 p K k Ω hp hU C hC Δ
  have hexp : ∀ f : C.F, ∃ a : Fin p → C.F, f = ∑ i, a i ^ p * Δ.t₀ ^ (i : ℕ) := fun f =>
    (hde.2.1 Δ.t₀ (by rw [Δ.h₁]; exact one_ne_zero) f).exists
  have hdrp : ∀ y : C.F, Δ.dr (y ^ p) = 0 := by
    intro y
    rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  have key := derivation_unique_of_pow_eq_zero p Δ.t₀ (fun f => l.σ.symm (Δ.dr (l.σ f))) (fun f => Δ.dr f) hexp
    (fun x y => by simp only [map_add])
    (fun x y => map_add _ x y)
    (fun x y => by
      simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, RingEquiv.symm_apply_apply])
    (fun x y => by rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul])
    (fun x => by simp only [map_pow, hdrp, map_zero])
    hdrp
    (by simp only [hl2 _ Δ.h₀, Δ.h₁, map_one])
  have this : l.σ.symm (Δ.dr (l.σ f)) = Δ.dr f := key f
  rw [← this, RingEquiv.apply_symm_apply]

theorem push_canonicalDivisor (hDe2 : DerivationStatementTwo) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω)
    (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) (σ : Ω ≃ₐ[K] Ω) : B.HDiv.push (C.lift σ) Δ.K₀ = Δ.K₀ := by
  set l := C.lift σ with hl
  ext W
  obtain ⟨V, rfl⟩ : ∃ V, B.HPlace.push l V = W := ⟨_, B.HPlace.push_inv l W⟩
  rw [B.HDiv.push_apply]
  obtain ⟨τ, hτ⟩ := PadicSections.G.SUnitFiniteGeneration.unif_ex hC.1 V
  have hτ' := DivisorPushAutomorphism.unif_push l hτ
  have e1 := Δ.hK V τ hτ
  have e2 := Δ.hK _ _ hτ'
  rw [derivation_lift_comm hDe2 hp hU C hC Δ σ] at e2
  have e3 : (B.HPlace.push l V).1.valuation (l.σ (Δ.dr τ)) =
      (B.HPlace.push l V).1.valuation (l.σ τ) ^ (-Δ.K₀ V) := by
    rw [← map_zpow₀, B.HPlace.push_eq_iff, RingEquiv.symm_apply_apply, map_zpow₀,
      RingEquiv.symm_apply_apply, map_zpow₀]
    exact e1
  rw [e3] at e2
  have hne : l.σ τ ≠ 0 := ne_zero_of_isUnif₆ _ _ hτ'
  have hpos : 0 < (B.HPlace.push l V).1.valuation (l.σ τ) :=
    zero_lt_iff.2 ((map_ne_zero _).2 hne)
  have h1 : (B.HPlace.push l V).1.valuation (l.σ τ) ≠ 1 := ne_of_lt hτ'.1
  have this : -Δ.K₀ (B.HPlace.push l V) = -Δ.K₀ V := (zpow_right_injective₀ hpos h1) e2.symm
  omega

theorem galoisMovesForms_of_derivation (hDe2 : DerivationStatementTwo) : GaloisMovesForms := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ σ hσ D x hx
  have hx' := (DivisorPushAutomorphism.mem_riemannRochSpace_iff_mem_push (C.lift σ) _ x).1 hx
  show (C.lift σ).σ x ∈ B.LSp (Δ.K₀ + B.HDiv.push (C.lift σ) D)
  rw [map_add, push_canonicalDivisor hDe2 hp hU C hC.1 Δ σ] at hx'
  exact hx'

end PadicSections.G.Mv
