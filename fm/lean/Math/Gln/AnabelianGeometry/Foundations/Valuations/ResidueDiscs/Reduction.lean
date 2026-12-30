import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.PicardTorsion.GluingStatements

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusTraceConstantExtension

open B V UnramifiedGaloisCover

def MemInertiaGroupOfValuation {K Om : Type} [Field K] [Field Om] [Algebra K Om] (O : ValuationSubring Om)
    (τ : Om ≃ₐ[K] Om) : Prop :=
  (∀ x : Om, x ∈ O ↔ τ x ∈ O) ∧ ∀ x ∈ O, O.valuation (τ x - x) < 1

def ValueAtValuationRing : Prop :=
  ConstantPlacesFixed →
  ∀ (k K : Type) [Field k] [IsAlgClosed k] [Field K] [Algebra k K], IsFunField k K →
    ∀ (Q : ℕ) (s : ConstantPreservingAut₃ k K), IsFrobeniusSemilinearFiniteOrbits Q s →
    ∀ l c : ℕ, l.Prime → 1 ≤ c → (l : k) ≠ 0 →
    ∀ (Om : Type) [Field Om] [Algebra K Om] [IsAlgClosure K Om] [Algebra k Om]
      [IsScalarTower k K Om] (F : Type) [Field F] [Algebra Om F] [Algebra K F]
      (act : (Om ≃ₐ[K] Om) → ConstantPreservingAut₃ Om F) (eta xP : HPlace Om F) (cP : HPlace k K → HPlace Om F)
      (ev : F → Om) (P0 P1 : HPlace k K) (g : F) (E : HDiv Om F)
      (Tl : Pic0Tors k K (l ^ c) → DegreeZeroDivisors k K) (tl : Pic0Tors k K (l ^ c) → K),
      SetDat k K Om F s Q act eta xP cP → TorsionEvaluationData (l ^ c) act eta xP cP ev P0 P1 g E Tl tl →
    ∀ (T : (Om ≃ₐ[K] Om) → Pic0Tors k K (l ^ c)) (v : (Om ≃ₐ[K] Om) → F),
      (∀ σ τ, T (σ * τ) = T σ + T τ) → (∀ σ, v σ ≠ 0 ∧
        IsDivOf Om F (v σ) (HDiv.push (act σ) E - E - conDiv cP (Tl (T σ) : HDiv k K))) →
      ∀ (O : ValuationSubring Om) (V : HPlace k K), O.comap (algebraMap K Om) = V.1 →
        ∀ t : K, IsUnif V t → ∃ α β : Om, α ≠ 0 ∧ β ≠ 0 ∧ ev g = α * β ^ (l ^ c) ∧
          O.valuation α = O.valuation (algebraMap K Om t) ^ iV s Q P0 P1 V ∧
          ∀ τ : Om ≃ₐ[K] Om, MemInertiaGroupOfValuation O τ → T τ = 0 →
            O.valuation (τ β * ev (v τ) - β) < O.valuation β

def DecompositionFixesUnramifiedCover : Prop :=
  ∀ (k K F' Om : Type) [Field k] [Field K] [Algebra k K] [Field F'] [Algebra k F'] [Algebra K F']
    [IsScalarTower k K F'] [Field Om] [Algebra K Om], UnramifiedGaloisCover₂ k K F' →
    ∀ (j : F' →ₐ[K] Om) (rs : (Om ≃ₐ[K] Om) → (F' ≃ₐ[K] F')),
      (∀ σ (x : F'), σ (j x) = j (rs σ x)) →
    ∀ (O : ValuationSubring Om) (V : HPlace k K), O.comap (algebraMap K Om) = V.1 →
    ∀ τ : Om ≃ₐ[K] Om, (∀ x : Om, x ∈ O ↔ τ x ∈ O) → ∀ x : F', τ (j x) = j x

def TameInertiaValueGroup : Prop :=
  ∀ (k K : Type) [Field k] [IsAlgClosed k] [Field K] [Algebra k K], IsFunField k K →
    ∀ (Om : Type) [Field Om] [Algebra K Om] [IsAlgClosure K Om] (O : ValuationSubring Om)
      (V : HPlace k K), O.comap (algebraMap K Om) = V.1 → ∀ t : K, IsUnif V t →
    ∀ x : Om, x ≠ 0 →
      (∀ τ : Om ≃ₐ[K] Om, MemInertiaGroupOfValuation O τ → O.valuation (τ x - x) < O.valuation x) →
      ∃ (a : ℤ) (m : ℕ), O.valuation x ^ (ringChar k ^ m) = O.valuation (algebraMap K Om t) ^ a

theorem ne_zero_of_isUnif₅ {k K : Type} [Field k] [Field K] [Algebra k K] {V : HPlace k K} {t : K}
    (ht : IsUnif V t) : t ≠ 0 := by
  intro h0
  obtain ⟨y, hy⟩ : ∃ y : K, y ∉ V.1 := by
    by_contra hcon
    push Not at hcon
    exact V.2.2 (eq_top_iff.2 fun y _ => hcon y)
  have hy0 : y ≠ 0 := fun h => hy (h ▸ V.1.zero_mem)
  have h1 : V.1.valuation y⁻¹ < 1 := by
    have : 1 < V.1.valuation y := by
      by_contra hc; push Not at hc; exact hy ((V.1.valuation_le_one_iff y).1 hc)
    rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ this
  have h2 := ht.2 y⁻¹ h1
  rw [h0, map_zero] at h2
  exact inv_ne_zero hy0 ((Valuation.zero_iff _).1 (le_antisymm h2 zero_le))

theorem valuation_formula_of_value_fix_tame (hV : ValueAtValuationRing) (hF : DecompositionFixesUnramifiedCover) (hT : TameInertiaValueGroup) :
    ConstantPlacesFixed → KummerElementValuation := by
  intro hC k K _ _ _ _ hK Q s hs l c hl hc hlk Om _ _ _ _ _ F _ _ _ act eta xP cP ev P0 P1 g E Tl tl
    hSet hE F' _ _ _ _ hU ζ kp j rs h0 T v hTadd hv hT0 b hb O V hOV t ht
  obtain ⟨α, β, hα, hβ, hg, hvα, hin⟩ := hV hC k K hK Q s hs l c hl hc hlk Om F act eta xP cP ev
    P0 P1 g E Tl tl hSet hE T v hTadd hv O V hOV t ht
  have hfix : ∀ τ : Om ≃ₐ[K] Om, MemInertiaGroupOfValuation O τ → ∀ x : F', τ (j x) = j x :=
    fun τ hτ => hF k K F' Om hU j rs h0.2.2.2.2.2.2.2.1 O V hOV τ hτ.1
  have hb0 : O.valuation b ≠ 0 := (Valuation.ne_zero_iff _).2 hb.1
  obtain ⟨a, m, ha⟩ := hT k K hK Om O V hOV t ht (β * b) (mul_ne_zero hβ hb.1) (by
    intro τ hτ
    have hτb : ev (v τ) * b = τ b := hb.2 τ (hfix τ hτ)
    have key := hin τ hτ (hT0 τ (hfix τ hτ))
    have e1 : τ (β * b) - β * b = (τ β * ev (v τ) - β) * b := by
      rw [map_mul, ← hτb]; ring
    rw [e1, map_mul, map_mul]
    exact mul_lt_mul_of_pos_right key (zero_lt_iff.2 hb0))
  refine ⟨a, m, ?_⟩
  have hw : O.valuation (algebraMap K Om t) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 (ne_zero_of_isUnif₅ ht))
  have e2 : ev g * b ^ (l ^ c) = α * (β * b) ^ (l ^ c) := by rw [hg]; ring
  rw [e2, map_mul, map_pow, mul_pow, ← pow_mul, mul_comm (l ^ c) (ringChar k ^ m), pow_mul, ha, hvα,
    zpow_add₀ hw]
  push_cast
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm (iV s Q P0 P1 V),
    mul_comm a]
  push_cast
  rfl

end FrobeniusTraceConstantExtension
end G
end PadicSections
