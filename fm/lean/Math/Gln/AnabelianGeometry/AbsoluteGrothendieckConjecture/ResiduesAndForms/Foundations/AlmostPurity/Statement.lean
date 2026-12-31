import Mathlib

open scoped NNReal ENNReal

namespace AbsoluteGrothendieck.ResiduesAndForms.C.AlmostPurity

def trG (G : Type*) [Group G] [Fintype G] {L : Type*} [Field L] [MulSemiringAction G L]
    (x : L) : L :=
  ∑ g : G, g • x

noncomputable def wAct (p : ℕ) [Fact p.Prime] {G : Type*} [Group G] {L : Type*} [Field L]
    [MulSemiringAction G L] (g : G) : WittVector p L →+* WittVector p L :=
  WittVector.map (MulSemiringAction.toRingHom G L g)

def almostPure_perfect : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] {L : Type*} [Field L] [CharP L p] [PerfectRing L p] (G : Type*) [Group G] [Fintype G] [MulSemiringAction G L] [FaithfulSMul G L] (v : Valuation L ℝ≥0) (hv : ∀ (g : G) (x : L), v (g • x) = v x) (c : ℝ≥0) (hc : c < 1),
    ∃ x : L, v x ≤ 1 ∧ c < v (trG G x)

def teich_trace : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] {L : Type*} [Field L] [CharP L p] [PerfectRing L p] (G : Type*) [Group G] [Fintype G] [MulSemiringAction G L] (v : Valuation L ℝ≥0) (hv : ∀ (g : G) (x : L), v (g • x) = v x) (x : L) (hx : v x ≤ 1),
    ∃ z : WittVector p L, (∀ k, v (z.coeff k) ≤ 1) ∧
      ∑ g : G, wAct p g (WittVector.teichmuller p x) =
        WittVector.teichmuller p (trG G x) + (p : WittVector p L) * z

def t1_witt : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] {L : Type*} [Field L] [CharP L p] [PerfectRing L p] (G : Type*) [Group G] [Fintype G] [MulSemiringAction G L] [FaithfulSMul G L] (v : Valuation L ℝ≥0) (hv : ∀ (g : G) (x : L), v (g • x) = v x) (c : ℝ≥0) (hc : c < 1),
    ∃ x : L, v x ≤ 1 ∧ ∃ y : L, y = trG G x ∧ (∀ g : G, g • y = y) ∧ c < v y ∧ v y ≤ 1 ∧
      ∃ z : WittVector p L, (∀ k, v (z.coeff k) ≤ 1) ∧
        ∑ g : G, wAct p g (WittVector.teichmuller p x) =
          WittVector.teichmuller p y + (p : WittVector p L) * z

noncomputable def wAbs {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] (v : Valuation L ℝ≥0)
    (n : ℕ) (x : WittVector p L) : ℝ≥0∞ :=
  ⨆ k : ℕ, ((((p : ℝ≥0) ^ k)⁻¹ * v (x.coeff k) ^ ((p : ℝ) ^ (-((k : ℝ) + n + 2))) : ℝ≥0) : ℝ≥0∞)

def wAbs_le : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {L : Type*} [Field L] (v : Valuation L ℝ≥0) (x : WittVector p L) (δ : ℝ) (h : wAbs v 0 x ≤ ENNReal.ofReal ((p : ℝ) ^ (-δ))) (n : ℕ),
    wAbs v n x ≤ ENNReal.ofReal ((p : ℝ) ^ (-δ / (p : ℝ) ^ n))

open scoped Classical in
def almostPure_hyp_witness : Prop :=
  Nontrivial (GaloisField 2 2 ≃ₐ[ZMod 2] GaloisField 2 2) ∧
      FaithfulSMul (GaloisField 2 2 ≃ₐ[ZMod 2] GaloisField 2 2) (GaloisField 2 2) ∧
      ∀ (g : GaloisField 2 2 ≃ₐ[ZMod 2] GaloisField 2 2) (x : GaloisField 2 2),
        (1 : Valuation (GaloisField 2 2) ℝ≥0) (g • x) = (1 : Valuation (GaloisField 2 2) ℝ≥0) x

end AbsoluteGrothendieck.ResiduesAndForms.C.AlmostPurity
