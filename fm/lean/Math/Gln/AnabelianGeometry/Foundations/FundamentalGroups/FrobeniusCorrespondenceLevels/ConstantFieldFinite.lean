import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceLevels.ConjugationInvariance
import Gln.AnabelianGeometry.Foundations.FrobeniusConjugacy

noncomputable section

namespace PadicSections
namespace G
namespace LevelConstantsFiniteness
open HE FrobeniusOnConstants

variable {K : Type} [Field K] (p l : ℕ) [hp : Fact p.Prime] (D : Datum K)

def constantsSubfield [CharP D.Om p] : Subfield D.Om where
  carrier := algebraicConstants p D
  zero_mem' := ⟨1, le_rfl, zero_pow (pow_pos hp.out.pos 1).ne'⟩
  one_mem' := ⟨1, le_rfl, one_pow _⟩
  add_mem' := by
    rintro x y ⟨a, ha, hx⟩ ⟨b, hb, hy⟩
    refine ⟨a * b, Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
    rw [add_pow_char_pow, pow_iter p a x hx b, Nat.mul_comm a b, pow_iter p b y hy a]
  neg_mem' := by
    rintro x ⟨a, ha, hx⟩
    refine ⟨a, ha, ?_⟩
    have := sub_pow_char_pow (p := p) (0 : D.Om) x (n := a)
    rw [zero_sub, zero_pow (pow_pos hp.out.pos a).ne', zero_sub, hx] at this
    exact this
  mul_mem' := by
    rintro x y ⟨a, ha, hx⟩ ⟨b, hb, hy⟩
    refine ⟨a * b, Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
    rw [mul_pow, pow_iter p a x hx b, Nat.mul_comm a b, pow_iter p b y hy a]
  inv_mem' := by
    rintro x ⟨a, ha, hx⟩
    exact ⟨a, ha, by rw [inv_pow, hx]⟩

theorem levelConstants_finite (hCF : LevelZeroConjugationFacts.AlgebraicConstantsFinite) [CharP D.Om p] (hl : 0 < l) (hO : OmAx l D)
    (m b : ℕ) : (LevelConstants p l D m b).Finite := by
  classical
  obtain ⟨s0, hs0⟩ := hO.2.2.2.2.1 m
  let Rf : Finset D.Om := (Polynomial.nthRoots (l ^ b) (1 : D.Om)).toFinset
  have hRf : ((Rf : Set D.Om)) = {x | x ^ (l ^ b) = 1} := by
    ext x
    simp [Rf, Polynomial.mem_nthRoots (pow_pos hl b)]
  have hLf : LevelCompositumField l D m b = Subfield.closure ((s0 ∪ Rf : Finset D.Om) : Set D.Om) := by
    rw [Finset.coe_union, Subfield.closure_union, hRf, hs0]
    rfl
  refine (hCF p D.Om (s0 ∪ Rf)).subset ?_
  intro c hc
  exact ⟨hLf ▸ hc.1, hc.2⟩

theorem exists_index (hE : EvAx p D) {T : Set D.Om} (hT : T.Finite) : ∃ i, ∀ x ∈ T, x ∈ D.R i := by
  choose f hf using hE.2.1
  obtain ⟨N, hN⟩ := (hT.image f).bddAbove
  exact ⟨N, fun x hx => hE.1 (hN ⟨x, hx, rfl⟩) (hf x)⟩

theorem pow_mem_kSet₄ {E : Type} [Field E] {c : Cl E} (hc : c ∈ kSet (K := E) p) (k : ℕ) :
    c ^ k ∈ kSet (K := E) p := by
  obtain ⟨a, ha, hca⟩ := hc
  exact ⟨a, ha, by rw [← pow_mul, mul_comm, pow_mul, hca]⟩

section J
variable {E F : Type} [Field E] [Field F] (j : Cl E → Cl F)
  (hj : Set.InjOn j (kSet (K := E) p))
  (hjr : ∀ x ∈ kSet (K := E) p, ∀ y ∈ kSet (K := E) p, j (x + y) = j x + j y ∧ j (x * y) = j x * j y)
include hj hjr

theorem j_zero : j 0 = 0 := by
  have h0 : (0 : Cl E) ∈ kSet (K := E) p := ⟨1, le_rfl, zero_pow (pow_pos hp.out.pos 1).ne'⟩
  have := (hjr 0 h0 0 h0).1
  rw [add_zero] at this
  exact (left_eq_add.mp this)

theorem j_one : j 1 = 1 := by
  have h0 : (0 : Cl E) ∈ kSet (K := E) p := ⟨1, le_rfl, zero_pow (pow_pos hp.out.pos 1).ne'⟩
  have h1 : (1 : Cl E) ∈ kSet (K := E) p := ⟨1, le_rfl, one_pow _⟩
  have hm := (hjr 1 h1 1 h1).2
  rw [mul_one] at hm
  have hne : j 1 ≠ 0 := by
    intro h
    have := hj h1 h0 (h.trans (j_zero p j hj hjr).symm)
    exact one_ne_zero this
  have : j 1 * (j 1 - 1) = 0 := by rw [mul_sub, ← hm, mul_one, sub_self]
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h hne
  · exact sub_eq_zero.mp h

theorem j_pow {c : Cl E} (hc : c ∈ kSet (K := E) p) : ∀ k : ℕ, j (c ^ k) = j c ^ k
  | 0 => by simpa using j_one p j hj hjr
  | k + 1 => by
      rw [pow_succ, (hjr _ (pow_mem_kSet₄ p hc k) _ hc).2, j_pow hc k, pow_succ]

end J

theorem mem_constantFixer_of_forall_fixed (e1 : D.Om → RatFuncZModClosure p) (k0 : Set D.Om) (σ : RatFuncZModGaloisGroup p)
    (h : ∀ z ∈ k0, σ (e1 z) = e1 z) : σ ∈ ConstantsFixingSubgroup₂ p D e1 k0 := by
  rw [ConstantsFixingSubgroup₂, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
      obtain ⟨z, hz, rfl⟩ := hx
      exact h z hz
  | algebraMap x => exact σ.commutes x
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]

end LevelConstantsFiniteness
end G
end PadicSections

end
