import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.Sections.GenusZero

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B

def SecHyp (P : ∀ (p : ℕ) (K : Type) [Field K], Set (ValuationSubring K) →
      Set (ValuationSubring (HE.Cl K)) → Prop)
    (p l n : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (a : Fin n → Option (HE.Cl K)) (s : HE.GK K → (MarkedLineTower l a ≃+* MarkedLineTower l a))
    (S₀ : Set (ValuationSubring K)) (PL : Set (ValuationSubring (HE.Cl K))) : Prop :=
  p.Prime ∧ l.Prime ∧ p ≠ l ∧ 3 ≤ n ∧ B.IsFunField ka K ∧
  PtNorm a ∧ (∀ (g : HE.GK K) i, Option.map (⇑g) (a i) = a i) ∧
  (∃ i x, a i = some x ∧ x ∉ HE.kSet (K := K) p) ∧
  (∀ g₁ g₂ x, s (g₁ * g₂) x = s g₁ (s g₂ x)) ∧
  (∀ g, FixesLineCoordinate l a (s g)) ∧ (∀ g (x : HE.Cl K), s g (cM l a x) = cM l a (g x)) ∧
  (∀ x : MarkedLineTower l a, IsOpen {g : HE.GK K | s g x = x}) ∧
  S₀.Finite ∧
  (∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S₀ → ∀ g, HE.InertAt g u →
      ∀ (σ : MarkedLineGaloisGroup l a) x, s g (σ x) = σ (s g x)) ∧
  P p K S₀ PL ∧
  (∀ u ∈ PL, ∃ d : ℕ, HE.DegIs p u d ∧ ∃ g : HE.GK K, HE.Fr p g u d ∧
    ∃ a' : Fin n → Option (kF (K := K) p), PtNorm a' ∧
    (∀ i, Option.map (fun x => x ^ (p ^ d)) (a' i) = a' i) ∧
    ∃ al : MarkedLineGaloisGroup l a' ≃ₜ* MarkedLineGaloisGroup l a, SecMark l a' a al ∧
    ∃ ph : MarkedLineTower l a' ≃+* MarkedLineTower l a', FixesLineCoordinate l a' ph ∧ ActsAsPowOnConstants l a' (p ^ d) ph ∧
      (∀ σ σ' : MarkedLineGaloisGroup l a', twIsConj ph σ σ' → ∀ x, (al σ') (s g x) = s g ((al σ) x)) ∧
      ∃ W' : towerPlace (kF (K := K) p) (RatFunc (kF (K := K) p)) (AlgebraicClosure (RatFunc (kF (K := K) p)))
          l (ptS a'), SecOff l a' W' ∧ ∀ x, ph x ∈ W'.1 ↔ x ∈ W'.1)

def SecFixBy {K : Type} [Field K] {l n : ℕ} {a : Fin n → Option (HE.Cl K)}
    (s : HE.GK K → (MarkedLineTower l a ≃+* MarkedLineTower l a)) (H : Set (HE.GK K))
    (W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a)) : Prop :=
  SecOff l a W ∧ ∀ g ∈ H, ∀ x, s g x ∈ W.1 ↔ x ∈ W.1

def SecExH (P : ∀ (p : ℕ) (K : Type) [Field K], Set (ValuationSubring K) →
      Set (ValuationSubring (HE.Cl K)) → Prop) : Prop :=
  ∀ (p l n : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (a : Fin n → Option (HE.Cl K)) (s : HE.GK K → (MarkedLineTower l a ≃+* MarkedLineTower l a)) S₀ PL,
    SecHyp P p l n ka K a s S₀ PL →
    ∃ H : Subgroup (HE.GK K), IsOpen (H : Set (HE.GK K)) ∧ H.Normal ∧ ∃ W, SecFixBy s H W

def SectionAtMostOneFixedPlace (P : ∀ (p : ℕ) (K : Type) [Field K], Set (ValuationSubring K) →
      Set (ValuationSubring (HE.Cl K)) → Prop) : Prop :=
  ∀ (p l n : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (a : Fin n → Option (HE.Cl K)) (s : HE.GK K → (MarkedLineTower l a ≃+* MarkedLineTower l a)) S₀ PL,
    SecHyp P p l n ka K a s S₀ PL →
    ∀ H : Subgroup (HE.GK K), IsOpen (H : Set (HE.GK K)) → H.Normal →
    ∀ W W', SecFixBy s H W → SecFixBy s H W' → W = W'

def SecKeep : Prop :=
  ∀ (K : Type) [Field K] (l n : ℕ) (a : Fin n → Option (HE.Cl K)) (g : HE.GK K)
    (gh : MarkedLineTower l a ≃+* MarkedLineTower l a), (∀ i, Option.map (⇑g) (a i) = a i) → FixesLineCoordinate l a gh →
    (∀ x : HE.Cl K, gh (cM l a x) = cM l a (g x)) →
    ∀ W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a),
      SecOff l a W → ∃ W' : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a),
        SecOff l a W' ∧ ∀ x, x ∈ W'.1 ↔ gh.symm x ∈ W.1

theorem secGlue_one {K : Type} [Field K] {l n : ℕ} {a : Fin n → Option (HE.Cl K)}
    (s : HE.GK K → (MarkedLineTower l a ≃+* MarkedLineTower l a)) (hm : ∀ g₁ g₂ x, s (g₁ * g₂) x = s g₁ (s g₂ x))
    (x : MarkedLineTower l a) : s 1 x = x := by
  have h := hm 1 1 ((s 1).symm x)
  simp only [mul_one, RingEquiv.apply_symm_apply] at h
  exact h.symm

theorem secGlue_symm {K : Type} [Field K] {l n : ℕ} {a : Fin n → Option (HE.Cl K)}
    (s : HE.GK K → (MarkedLineTower l a ≃+* MarkedLineTower l a)) (hm : ∀ g₁ g₂ x, s (g₁ * g₂) x = s g₁ (s g₂ x))
    (g : HE.GK K) (x : MarkedLineTower l a) : (s g).symm x = s g⁻¹ x := by
  apply (s g).injective
  rw [RingEquiv.apply_symm_apply, ← hm, mul_inv_cancel, secGlue_one s hm]

theorem secWith_of (P : ∀ (p : ℕ) (K : Type) [Field K], Set (ValuationSubring K) →
      Set (ValuationSubring (HE.Cl K)) → Prop)
    (hE : SecExH P) (hU : SectionAtMostOneFixedPlace P) (hK : SecKeep) : SecWith P := by
  intro p l n hp hl hpl hn ka K _ _ _ _ _ hKf a ha hfix hnc s hm hT hc ho S₀ hS hUr PL hP hPt
  have hH : SecHyp P p l n ka K a s S₀ PL :=
    ⟨hp, hl, hpl, hn, hKf, ha, hfix, hnc, hm, hT, hc, ho, hS, hUr, hP, hPt⟩
  obtain ⟨H, hHo, hHn, W, hW⟩ := hE p l n ka K a s S₀ PL hH
  have hall : ∀ g x, s g x ∈ W.1 ↔ x ∈ W.1 := by
    intro g
    obtain ⟨W', hW'off, hW'⟩ := hK K l n a g⁻¹ (s g⁻¹) (fun i => hfix g⁻¹ i) (hT g⁻¹) (hc g⁻¹) W hW.1
    have hfx : SecFixBy s H W' := by
      refine ⟨hW'off, fun h hh x => ?_⟩
      rw [hW', hW', secGlue_symm s hm, secGlue_symm s hm, inv_inv]
      have hc' : g * h * g⁻¹ ∈ H := hHn.conj_mem h hh g
      rw [← hm g h, show g * h = (g * h * g⁻¹) * g by group, hm]
      exact hW.2 _ hc' _
    have hEq : W' = W := hU p l n ka K a s S₀ PL hH H hHo hHn W' W hfx hW
    intro x
    have := hW' x
    rw [hEq, secGlue_symm s hm, inv_inv] at this
    exact this.symm
  refine ⟨W, ⟨hW.1, hall⟩, fun W₂ hW₂ => ?_⟩
  exact hU p l n ka K a s S₀ PL hH H hHo hHn W₂ W ⟨hW₂.1, fun g _ x => hW₂.2 g x⟩ hW

end HR
end G
end PadicSections
