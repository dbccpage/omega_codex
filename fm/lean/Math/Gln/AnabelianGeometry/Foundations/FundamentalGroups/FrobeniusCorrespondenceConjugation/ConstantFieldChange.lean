import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceConjugation.ConjugatesInLevelZero

noncomputable section

namespace PadicSections
namespace G
namespace PartnerConstantSubfield

open HE ConstantsValuationRigidity PartnerTransport PrimeConstantsFixed

set_option linter.unusedSectionVars false

variable {p : ℕ} [hp : Fact p.Prime]

theorem j_zero_one {E E' : Type} [Field E] [Field E'] {A : Set E} {B : Set E'} (j : E → E')
    (h0 : (0 : E) ∈ A) (h1 : (1 : E) ∈ A) (hj : Set.InjOn j A) (hjm : Set.MapsTo j A B)
    (hjr : ∀ a ∈ A, ∀ b ∈ A, j (a + b) = j a + j b ∧ j (a * b) = j a * j b) :
    j 0 = 0 ∧ j 1 = 1 := by
  have hz : j 0 = 0 := by
    have := (hjr 0 h0 0 h0).1
    rw [add_zero] at this
    have h2 : j 0 + j 0 = j 0 + 0 := by rw [← this, add_zero]
    exact add_left_cancel h2
  refine ⟨hz, ?_⟩
  have hm := (hjr 1 h1 1 h1).2
  rw [mul_one] at hm
  have hne : j 1 ≠ 0 := by
    intro h
    have : (1 : E) = 0 := hj h1 h0 (by rw [h, hz])
    exact one_ne_zero this
  have : j 1 * j 1 = j 1 * 1 := by rw [← hm, mul_one]
  exact mul_left_cancel₀ hne this

theorem j_pow {E E' : Type} [Field E] [Field E'] {A : Set E} (j : E → E')
    (hA1 : (1 : E) ∈ A) (hAm : ∀ a ∈ A, ∀ b ∈ A, a * b ∈ A) (hj1 : j 1 = 1)
    (hjr : ∀ a ∈ A, ∀ b ∈ A, j (a * b) = j a * j b) {y : E} (hy : y ∈ A) (k : ℕ) :
    y ^ k ∈ A ∧ j (y ^ k) = j y ^ k := by
  induction k with
  | zero => simpa using ⟨hA1, hj1⟩
  | succ k ih =>
    refine ⟨by rw [pow_succ]; exact hAm _ ih.1 _ hy, ?_⟩
    rw [pow_succ, hjr _ ih.1 _ hy, ih.2, pow_succ]

theorem act_eq {K : Type} [Field K] {g : GK K} {u : ValuationSubring (Cl K)} {n : ℕ}
    (h : Fr p g u n) : act g u = u := by
  ext a
  show g.symm a ∈ u ↔ a ∈ u
  rw [← h.2.1 (g.symm a), AlgEquiv.apply_symm_apply]

theorem mem_cFix {K : Type} [Field K] (D : Datum K) (e1 : D.Om → RatFuncZModClosure p) (k0 : Set D.Om)
    (σ : RatFuncZModGaloisGroup p) (h : ∀ z ∈ k0, σ (e1 z) = e1 z) : σ ∈ ConstantsFixingSubgroup₂ p D e1 k0 := by
  unfold ConstantsFixingSubgroup₂
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro y hy
  induction hy using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨z, hz, rfl⟩ := hx
    exact h z hz
  | algebraMap x => exact σ.commutes x
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]

theorem sigma_pow {σ : RatFuncZModGaloisGroup p} (hσ : ∀ c ∈ kSet (K := RatFunc (ZMod p)) p, σ c = c ^ p) (a : ℕ)
    {y : RatFuncZModClosure p} (hy : y ∈ kSet (K := RatFunc (ZMod p)) p) : (σ ^ a) y = y ^ (p ^ a) := by
  induction a generalizing y with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, AlgEquiv.mul_apply, ih (cs_map σ hy), hσ y hy, ← pow_mul, pow_succ,
      Nat.mul_comm]

def levelConstantsCharP {K : Type} [Field K] (l : ℕ) (D : Datum K) (hc : (p : D.Om) = 0) (m b : ℕ) :
    Subfield D.Om :=
  have : CharP D.Om p := ringChar.of_eq (CharP.ringChar_of_prime_eq_zero hp.out hc)
  { carrier := LevelConstants p l D m b
    zero_mem' := ⟨(LevelCompositumField l D m b).zero_mem, cs_zero (p := p) (F := D.Om)⟩
    one_mem' := ⟨(LevelCompositumField l D m b).one_mem, cs_one (p := p) (F := D.Om)⟩
    add_mem' := fun ha hb => ⟨(LevelCompositumField l D m b).add_mem ha.1 hb.1, cs_add (p := p) ha.2 hb.2⟩
    mul_mem' := fun ha hb => ⟨(LevelCompositumField l D m b).mul_mem ha.1 hb.1, cs_mul (p := p) ha.2 hb.2⟩
    neg_mem' := fun {a} ha => ⟨(LevelCompositumField l D m b).neg_mem ha.1, by
      have := cs_sub (p := p) (cs_zero (p := p) (F := D.Om)) ha.2
      rw [zero_sub] at this
      exact this⟩
    inv_mem' := fun a ha => ⟨(LevelCompositumField l D m b).inv_mem ha.1, by
      obtain ⟨n, hn, h⟩ := ha.2
      exact ⟨n, hn, by rw [inv_pow, h]⟩⟩ }

theorem mem_levelConstantsCharP {K : Type} [Field K] (l : ℕ) (D : Datum K) (hc : (p : D.Om) = 0) (m b : ℕ)
    (z : D.Om) : z ∈ levelConstantsCharP l D hc m b ↔ z ∈ LevelConstants p l D m b := Iff.rfl

end PartnerConstantSubfield
end G
end PadicSections

end
