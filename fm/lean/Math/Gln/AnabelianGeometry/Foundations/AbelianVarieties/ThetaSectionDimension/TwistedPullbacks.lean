import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.BaseChange
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationByP.Reduction
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaSectionDimension.LimitInequality

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def TwistedPullbackEigensections : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (L : IntermediateField K Ω) (n : ℕ) (A : T.M) (m : ℕ), IsAlgClosedFiniteTrdeg L → 2 ≤ n → T.IsFixedOverSubfield L A → 2 ≤ m →
    ¬ p ∣ m → Nat.Coprime m n →
    m ^ (2 * h) * Module.finrank L (Submodule.span L (T.Sec L n A)) ≤
      Module.finrank L (Submodule.span L (T.Sec L (m ^ 2 * n) (m • A)))

section
variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
  [Algebra K Ω] [IsScalarTower K k Ω] {h : ℕ} (T : ThetaVarietyData K Ω)

theorem mem_sections_of_mem_span (hS0d : S0d) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h)
    (L : IntermediateField K Ω) (hL : IsAlgClosedFiniteTrdeg L) (n : ℕ) (A : T.M) (hn : 2 ≤ n) (hA : T.IsFixedOverSubfield L A)
    (f : T.M → Ω) (hf : f ∈ Submodule.span L (T.Sec L n A)) : f ∈ T.Sec L n A := by
  obtain ⟨h0, hadd, hsm⟩ := hS0d p K k Ω hp hU h T hT L hL n A hn hA
  induction hf using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact h0
  | add x y _ _ hx hy => exact hadd x y hx hy
  | smul c x _ hx => exact hsm c c.2 x hx

theorem finrank_span_sections_mono (hS0a : S0a) (hS0b : S0b) (hS0d : S0d) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (hT : T.IsThetaVariety p k h) (L : IntermediateField K Ω) (hL : IsAlgClosedFiniteTrdeg L) (N N' : ℕ) (A C : T.M)
    (hN : 2 ≤ N) (hNN : N + 2 ≤ N') (hA : T.IsFixedOverSubfield L A) (hC : T.IsFixedOverSubfield L C) :
    Module.finrank L (Submodule.span L (T.Sec L N A)) ≤
      Module.finrank L (Submodule.span L (T.Sec L N' (A + C))) := by
  have hS := hS0a p K k Ω hp hU h T hT L hL
  obtain ⟨B, hBf, hBs, hBn⟩ := hS.2.2.2 (N' - N) C {0} (by omega) hC
  have hg : T.ThetaTranslateProduct B ∈ T.Sec L (N' - N) C := by
    have := hS.1 (N' - N) B (by omega) hBf; rwa [hBs] at this
  have hg0 : T.ThetaTranslateProduct B 0 ≠ 0 := hBn 0 (Finset.mem_singleton_self 0)
  have hAC : T.IsFixedOverSubfield L (A + C) := fun σ hσ => by rw [smul_add, hA σ hσ, hC σ hσ]
  obtain ⟨Cc, hCc⟩ := hT.o13
  have hfin := (hCc L N' (A + C) hL hAC (by omega)).1
  let φ : Submodule.span L (T.Sec L N A) →ₗ[L] Submodule.span L (T.Sec L N' (A + C)) :=
    { toFun := fun f => ⟨f.1 * T.ThetaTranslateProduct B, by
        apply Submodule.subset_span
        have hf := mem_sections_of_mem_span T hS0d hp hU hT L hL N A hN hA f.1 f.2
        have := hS.2.1 N (N' - N) A C f.1 (T.ThetaTranslateProduct B) hN (by omega) hA hC hf hg
        rwa [show N + (N' - N) = N' by omega] at this⟩
      map_add' := fun f f' => by ext X; simp [add_mul]
      map_smul' := fun c f => by ext X; simp [mul_assoc] }
  apply LinearMap.finrank_le_finrank_of_injective (f := φ)
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro f hf
  rw [LinearMap.mem_ker] at hf
  have hf0 : f.1 * T.ThetaTranslateProduct B = 0 := congrArg Subtype.val hf
  by_contra hne
  have hne' : f.1 ≠ 0 := fun h0 => hne (Subtype.ext h0)
  obtain ⟨X, hX⟩ := hT.o6c L hL
  have hfS := mem_sections_of_mem_span T hS0d hp hU hT L hL N A hN hA f.1 f.2
  have h1 := (hS0b p K k Ω hp hU h T hT L hL N A f.1 hN hA hfS).1 hne' X hX
  have hgne : T.ThetaTranslateProduct B ≠ 0 := fun h0 => hg0 (by rw [h0]; rfl)
  have h2 := (hS0b p K k Ω hp hU h T hT L hL (N' - N) C (T.ThetaTranslateProduct B) (by omega) hC hg).1 hgne X hX
  have := congrFun hf0 X
  simp only [Pi.mul_apply, Pi.zero_apply] at this
  exact mul_ne_zero h1 h2 this

end

end PadicSections.G.Mv
