import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CoverPairing.LinearPullback
import Gln.AnabelianGeometry.Foundations.Curves.CoverEigenforms.CartierIterates

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.G.ThetaVarieties

namespace QuadraticDifferentialProducts

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem cartier_iterate_intertwine {C C' : Cv k Ω} (p : ℕ) (Δ : CoordinateDerivation₂ C) (Δ' : CoordinateDerivation₂ C') (A : Δ.FormsWithBoundedPoles 0 →ₗ[Ω] Δ'.FormsWithBoundedPoles 0)
    (hA : ∀ h h' : Δ.FormsWithBoundedPoles 0, (h' : C.F) = Δ.CartierOperator p h → ((A h' : Δ'.FormsWithBoundedPoles 0) : C'.F) = Δ'.CartierOperator p (A h))
    (hOm : ∀ h ∈ Δ.FormsWithBoundedPoles 0, Δ.CartierOperator p h ∈ Δ.FormsWithBoundedPoles 0) (e : ℕ) :
    ∀ h : Δ.FormsWithBoundedPoles 0, ∃ he : Δ.FormsWithBoundedPoles 0, (he : C.F) = (Δ.CartierOperator p)^[e] h ∧
      ((A he : Δ'.FormsWithBoundedPoles 0) : C'.F) = (Δ'.CartierOperator p)^[e] (A h) := by
  induction e with
  | zero => intro h; exact ⟨h, rfl, rfl⟩
  | succ e ih =>
    intro h
    obtain ⟨he, h1, h2⟩ := ih h
    refine ⟨⟨Δ.CartierOperator p he, hOm he he.2⟩, ?_, ?_⟩
    · show Δ.CartierOperator p he = _
      rw [Function.iterate_succ_apply', h1]
    · rw [hA he ⟨Δ.CartierOperator p he, hOm he he.2⟩ rfl, Function.iterate_succ_apply', h2]

theorem isCharacterEigenvector_zpow_mul {C Cm : Cv k Ω} {G : Type} [Group G] (j : C.F →ₐ[Ω] Cm.F) (ρ : G →* (Cm.F ≃ₐ[Ω] Cm.F))
    (hj : ∀ g (x : C.F), ρ g (j x) = j x) (χ : G →* Ωˣ) (y : Cm.F) (hy : IsCharacterEigenvector ρ χ y) (z : ℤ)
    (w : C.F) : IsCharacterEigenvector ρ (χ ^ z) (y ^ z * j w) := by
  intro g
  have e1 : ρ g (y ^ z * j w) = (ρ g y) ^ z * j w := by rw [map_mul, map_zpow₀, hj]
  rw [e1, hy g, Algebra.smul_def, mul_zpow, mul_assoc, Algebra.smul_def, ← map_zpow₀]
  congr 2
  simp

theorem character_pow_eq_self_of_modEq_one {G : Type} [CommGroup G] [Fintype G] (χ : G →* Ωˣ) (q : ℕ)
    (hq : q ≡ 1 [MOD Fintype.card G]) : χ ^ q = χ := by
  have hone : χ ^ Fintype.card G = 1 := by
    refine MonoidHom.ext fun g => ?_
    rw [MonoidHom.pow_apply, MonoidHom.one_apply, ← map_pow, pow_card_eq_one, map_one]
  rw [pow_eq_pow_mod _ hone, hq, ← pow_eq_pow_mod _ hone, pow_one]

theorem n_choice (p M c' : ℕ) (hp : p.Prime) (hM : ¬ p ∣ M) :
    ∃ N : ℕ, c' ≤ N ∧ p ^ N ≡ 1 [MOD M] := by
  have hcop : Nat.Coprime p M := (Nat.Prime.coprime_iff_not_dvd hp).mpr hM
  have hM0 : M ≠ 0 := fun h => hM (h ▸ dvd_zero p)
  have ht : 1 ≤ Nat.totient M := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hM0)
  refine ⟨Nat.totient M * (c' + 1), ?_, ?_⟩
  · nlinarith
  · rw [pow_mul]
    have := (Nat.ModEq.pow_totient hcop).pow (c' + 1)
    rwa [one_pow] at this

theorem mem_two {C : Cv k Ω} (Δ : CoordinateDerivation₂ C) (D : C.Dv) (n : ℕ) (a b : C.F) (ha : a ∈ Δ.FormsWithBoundedPoles (n • D))
    (hb : b ∈ Δ.FormsWithBoundedPoles (n • (-D))) : a * b ∈ B.LSp (2 • Δ.K₀) := by
  have := PadicSections.G.PuncturedLineFrobeniusOrbits.mul_mem_riemannRochSpace_add₃ ha hb
  have e : Δ.K₀ + n • D + (Δ.K₀ + n • (-D)) = 2 • Δ.K₀ := by rw [smul_neg, two_nsmul]; abel
  rw [e] at this
  exact this

theorem mul_mem_riemannRochSpace_two_canonical {C : Cv k Ω} (Δ : CoordinateDerivation₂ C) (a b : C.F) (ha : a ∈ Δ.FormsWithBoundedPoles 0) (hb : b ∈ Δ.FormsWithBoundedPoles 0) :
    a * b ∈ B.LSp (2 • Δ.K₀) := by
  have := PadicSections.G.PuncturedLineFrobeniusOrbits.mul_mem_riemannRochSpace_add₃ ha hb
  have e : Δ.K₀ + 0 + (Δ.K₀ + 0) = 2 • Δ.K₀ := by rw [two_nsmul]; abel
  rw [e] at this
  exact this

end QuadraticDifferentialProducts

end PadicSections.G.Mv
