import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.CurveAutomorphisms
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part18

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.G.ThetaVarieties

namespace CartierIterateAdditive

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

theorem cartier_iterate_add (Δ : CoordinateDerivation₂ C) (p : ℕ) (hadd : ∀ h h' : C.F, Δ.CartierOperator p (h + h') = Δ.CartierOperator p h + Δ.CartierOperator p h')
    (e : ℕ) : ∀ h h' : C.F, (Δ.CartierOperator p)^[e] (h + h') = (Δ.CartierOperator p)^[e] h + (Δ.CartierOperator p)^[e] h' := by
  induction e with
  | zero => intro h h'; rfl
  | succ e ih => intro h h'; rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, hadd]

theorem cartier_zero (Δ : CoordinateDerivation₂ C) (p : ℕ) (hadd : ∀ h h' : C.F, Δ.CartierOperator p (h + h') = Δ.CartierOperator p h + Δ.CartierOperator p h') :
    Δ.CartierOperator p 0 = 0 := by
  have := hadd 0 0; simp at this; exact this

def cartierIterateAddHom (Δ : CoordinateDerivation₂ C) (p : ℕ) (hadd : ∀ h h' : C.F, Δ.CartierOperator p (h + h') = Δ.CartierOperator p h + Δ.CartierOperator p h') (e : ℕ) :
    C.F →+ C.F :=
  AddMonoidHom.mk' ((Δ.CartierOperator p)^[e]) (cartier_iterate_add Δ p hadd e)

theorem cartierIterateAddHom_apply (Δ : CoordinateDerivation₂ C) (p : ℕ) (hadd : ∀ h h' : C.F, Δ.CartierOperator p (h + h') = Δ.CartierOperator p h + Δ.CartierOperator p h')
    (e : ℕ) (h : C.F) : cartierIterateAddHom Δ p hadd e h = (Δ.CartierOperator p)^[e] h := rfl

def ca1 (Δ : CoordinateDerivation₂ C) (p : ℕ) (hadd : ∀ h h' : C.F, Δ.CartierOperator p (h + h') = Δ.CartierOperator p h + Δ.CartierOperator p h') :
    C.F →+ C.F :=
  AddMonoidHom.mk' (Δ.CartierOperator p) hadd

theorem cartierAddHom_apply (Δ : CoordinateDerivation₂ C) (p : ℕ) (hadd : ∀ h h' : C.F, Δ.CartierOperator p (h + h') = Δ.CartierOperator p h + Δ.CartierOperator p h')
    (h : C.F) : ca1 Δ p hadd h = Δ.CartierOperator p h := rfl

theorem cartier_iterate_pow_smul (Δ : CoordinateDerivation₂ C) (p : ℕ) (hfp : ∀ f h : C.F, Δ.CartierOperator p (f ^ p * h) = f * Δ.CartierOperator p h) (e : ℕ) :
    ∀ (μ : Ω) (h : C.F), (Δ.CartierOperator p)^[e] ((μ ^ p ^ e) • h) = μ • (Δ.CartierOperator p)^[e] h := by
  induction e with
  | zero => intro μ h; simp
  | succ e ih =>
    intro μ h
    have step : Δ.CartierOperator p ((μ ^ p ^ e) ^ p • h) = (μ ^ p ^ e) • Δ.CartierOperator p h := by
      rw [Algebra.smul_def, Algebra.smul_def, map_pow, hfp]
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, pow_succ, pow_mul, step, ih]

theorem cartier_iterate_mem_regular (Δ : CoordinateDerivation₂ C) (p : ℕ) (hOm : ∀ (D : C.Dv) (h : C.F), h ∈ Δ.FormsWithBoundedPoles (p • D) → Δ.CartierOperator p h ∈ Δ.FormsWithBoundedPoles D)
    (e : ℕ) : ∀ h ∈ Δ.FormsWithBoundedPoles 0, (Δ.CartierOperator p)^[e] h ∈ Δ.FormsWithBoundedPoles 0 := by
  induction e with
  | zero => intro h hh; exact hh
  | succ e ih => intro h hh; rw [Function.iterate_succ_apply']; exact hOm 0 _ (by rw [smul_zero]; exact ih h hh)

theorem frob_fix {p : ℕ} [CharP Ω p] (hp : p.Prime) (e : ℕ) (x : Ω)
    (hx : ∃ n m : ℕ, x = -((n : Ω) * ((m : Ω))⁻¹) ∨ x = ((m : Ω))⁻¹) : x ^ p ^ e = x := by
  haveI : Fact p.Prime := ⟨hp⟩
  have key : ∀ y : Ω, iterateFrobenius Ω p e y = y ^ p ^ e := fun y => by rw [iterateFrobenius_def]
  obtain ⟨n, m, h | h⟩ := hx <;> subst h <;> rw [← key] <;> simp [map_neg, map_mul, map_inv₀, map_natCast]

theorem cartier_iterate_comm {G : Type} [Group G] (Δ : CoordinateDerivation₂ C) (p : ℕ) (ρ : G →* (C.F ≃ₐ[Ω] C.F))
    (hc : ∀ g (h : C.F), Δ.CartierOperator p (ρ g h) = ρ g (Δ.CartierOperator p h)) (e : ℕ) :
    ∀ g (h : C.F), (Δ.CartierOperator p)^[e] (ρ g h) = ρ g ((Δ.CartierOperator p)^[e] h) := by
  induction e with
  | zero => intro g h; rfl
  | succ e ih => intro g h; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hc]

theorem eg_iterate_cartier_of_eg_pow {k : Type} [Field k] [Algebra k Ω] {Cm : Cv k Ω} {G : Type} [CommGroup G]
    (Δm : CoordinateDerivation₂ Cm) (p : ℕ) (ρ : G →* (Cm.F ≃ₐ[Ω] Cm.F))
    (hfp : ∀ f h : Cm.F, Δm.CartierOperator p (f ^ p * h) = f * Δm.CartierOperator p h)
    (hc : ∀ g (h : Cm.F), Δm.CartierOperator p (ρ g h) = ρ g (Δm.CartierOperator p h)) (N : ℕ) (χ'' : G →* Ωˣ) (H : Cm.F)
    (hE : IsCharacterEigenvector ρ (χ'' ^ (p ^ N)) H) : IsCharacterEigenvector ρ χ'' ((Δm.CartierOperator p)^[N] H) := by
  intro g
  rw [← cartier_iterate_comm Δm p ρ hc N g H, hE g, MonoidHom.pow_apply, Units.val_pow_eq_pow_val]
  exact cartier_iterate_pow_smul Δm p hfp N _ H

theorem cartier_eh_comm {G : Type} [Group G] [Fintype G] (Δ : CoordinateDerivation₂ C) (p : ℕ) (ρ : G →* (C.F ≃ₐ[Ω] C.F))
    (hadd : ∀ h h' : C.F, Δ.CartierOperator p (h + h') = Δ.CartierOperator p h + Δ.CartierOperator p h')
    (hc : ∀ g (h : C.F), Δ.CartierOperator p (Δ.sh (ρ g) h) = Δ.sh (ρ g) (Δ.CartierOperator p h)) (ε : G → ℤ) (h : C.F) :
    Δ.CartierOperator p (Δ.eh ρ ε h) = Δ.eh ρ ε (Δ.CartierOperator p h) := by
  unfold CoordinateDerivation₂.eh
  rw [← cartierAddHom_apply Δ p hadd (∑ g : G, ε g • Δ.sh (ρ g) h), map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [map_zsmul, cartierAddHom_apply, hc]

theorem eps_inj {G : Type} [Group G] [Fintype G] (Δ : CoordinateDerivation₂ C) (p : ℕ) (ρ : G →* (C.F ≃ₐ[Ω] C.F))
    (ε : G → ℤ) (hadd : ∀ h h' : C.F, Δ.CartierOperator p (h + h') = Δ.CartierOperator p h + Δ.CartierOperator p h')
    (hc : ∀ g (h : C.F), Δ.CartierOperator p (Δ.sh (ρ g) h) = Δ.sh (ρ g) (Δ.CartierOperator p h))
    (hOm : ∀ (D : C.Dv) (h : C.F), h ∈ Δ.FormsWithBoundedPoles (p • D) → Δ.CartierOperator p h ∈ Δ.FormsWithBoundedPoles D)
    (hOd : ∀ h ∈ Δ.FormsWithBoundedPoles 0, Δ.CartierOperator p (Δ.eh ρ ε h) = 0 → Δ.eh ρ ε h = 0)
    (hG0 : ((Fintype.card G : ℕ) : Ω) ≠ 0) (N : ℕ) :
    ∀ H ∈ Δ.FormsWithBoundedPoles 0, Δ.eh ρ ε H = Fintype.card G • H → (Δ.CartierOperator p)^[N] H = 0 → H = 0 := by
  have hcard : ∀ x : C.F, Fintype.card G • x = 0 → x = 0 := by
    intro x hx
    rw [← Nat.cast_smul_eq_nsmul Ω] at hx
    exact (smul_eq_zero.mp hx).resolve_left hG0
  induction N with
  | zero => intro H _ _ h0; exact h0
  | succ N ih =>
    intro H hH he h0
    rw [Function.iterate_succ_apply] at h0
    have hH1 : Δ.CartierOperator p H ∈ Δ.FormsWithBoundedPoles 0 := hOm 0 H (by rw [smul_zero]; exact hH)
    have he1 : Δ.eh ρ ε (Δ.CartierOperator p H) = Fintype.card G • Δ.CartierOperator p H := by
      rw [← cartier_eh_comm Δ p ρ hadd hc, he, ← cartierAddHom_apply Δ p hadd, map_nsmul, cartierAddHom_apply]
    have h1 := ih (Δ.CartierOperator p H) hH1 he1 h0
    have h2 : Δ.CartierOperator p (Δ.eh ρ ε H) = 0 := by
      rw [he, ← cartierAddHom_apply Δ p hadd, map_nsmul, cartierAddHom_apply, h1, smul_zero]
    have h3 := hOd H hH h2
    rw [he] at h3
    exact hcard H h3

end CartierIterateAdditive

end PadicSections.G.Mv
