import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part05

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace ThetaCharacterAdditivity

theorem automorphyCharacter_add {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (T : ThetaVarietyData K Ω) (l : T.Λ) (X Y : T.M) :
    T.χv l (X + Y) = T.χv l X * T.χv l Y := by
  unfold ThetaVarietyData.χv
  rw [map_add, toMul_add, Units.val_mul]

theorem cl_add {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (T : ThetaVarietyData K Ω) (y : T.M) (l : T.Λ) :
    ZarhinThetaJacobians.cl T (y + l) = ZarhinThetaJacobians.cl T y := by
  refine (QuotientAddGroup.eq).2 ?_
  simp

theorem good {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h)
    (F : Finset T.M) : ∃ A : T.M, ∀ X ∈ F, T.ϑ (X + A) ≠ 0 := by
  obtain ⟨A, -, hA⟩ := hT.o11 F {1} (by
    intro n hn hd
    rw [Finset.mem_singleton] at hn
    subst hn
    have : (p : ℤ) = 1 ∨ (p : ℤ) = -1 := Int.isUnit_iff.1 (isUnit_of_dvd_one hd)
    rcases this with h1 | h1
    · exact hp.one_lt.ne' (by exact_mod_cast h1)
    · have : (0 : ℤ) ≤ p := Int.natCast_nonneg p
      omega)
  exact ⟨A, fun X hX => by simpa using hA X hX 1 (Finset.mem_singleton_self 1)⟩

theorem aut {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h)
    {C : Cv K Ω} {π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} {a : T.M} {D : C.Dv} {e : T.M → C.F} {c : C.CurvePlace₂ → T.M → Ωˣ}
    (hK : Kvc C T π a D e c) (V : C.CurvePlace₂) (y : T.M) (hy : π V = ZarhinThetaJacobians.cl T y) (l : T.Λ) :
    (c V (y + l) : Ω) * T.χv l a = c V y := by
  obtain ⟨A, hA⟩ := good hp hT {y, y + a}
  have h1 : T.ϑ (y + A) ≠ 0 := hA y (by simp)
  have h2 : T.ϑ (y + a + A) ≠ 0 := hA (y + a) (by simp)
  have hy' : π V = ZarhinThetaJacobians.cl T (y + l) := by rw [cl_add, hy]
  have e1 := (hT.o1 (y + A) l)
  have e2 := (hT.o1 (y + a + A) l)
  have h1' : T.ϑ (y + l + A) ≠ 0 := by
    rw [show y + l + A = y + A + l by abel, e1]
    exact mul_ne_zero (mul_ne_zero (Units.ne_zero _) (by unfold ThetaVarietyData.χv; exact Units.ne_zero _)) h1
  have k1 := (hK V y A (un C V) hy rfl h1).2
  have k2 := (hK V (y + l) A (un C V) hy' rfl h1').2
  rw [k1] at k2
  rw [show y + l + A = y + A + l by abel, show y + l + a + A = y + a + A + l by abel, e1, e2,
    show y + a + A = y + A + a by abel, automorphyCharacter_add] at k2
  have hc : (T.c l : Ω) ≠ 0 := Units.ne_zero _
  have hχ : T.χv l (y + A) ≠ 0 := by unfold ThetaVarietyData.χv; exact Units.ne_zero _
  rw [show y + A + a = y + a + A by abel] at k2
  field_simp at k2
  have : (c V y : Ω) * (T.ϑ (y + a + A) / T.ϑ (y + A)) =
      ((c V (y + l) : Ω) * T.χv l a) * (T.ϑ (y + a + A) / T.ϑ (y + A)) := by
    field_simp
    linear_combination k2
  exact (mul_right_cancel₀ (div_ne_zero h2 h1) this).symm

end ThetaCharacterAdditivity

end PadicSections.G.Mv
