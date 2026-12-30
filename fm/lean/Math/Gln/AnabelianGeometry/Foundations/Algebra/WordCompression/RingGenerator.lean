import Gln.AnabelianGeometry.Foundations.Algebra.PolynomialModel.Part01
import Gln.AnabelianGeometry.Foundations.Algebra.RankTwoStablePart.IdempotentPower

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open Polynomial HE KummerReductionSourceData

theorem closure_eq_top_of_closure_reduction_eq_top {R F : Type} [CommRing R] [CommRing F] (red : R →+* F) (hred : Function.Surjective red)
    (n : ℕ) (κ : ℕ) (hPk : (n : R) ^ κ = 0) (hker : ∀ r, red r = 0 → ∃ s, r = (n : R) * s)
    (ρ : R) (hρ : Subring.closure {red ρ} = ⊤) : Subring.closure {ρ} = ⊤ := by
  set S := Subring.closure ({ρ} : Set R)
  have hmap : S.map red = ⊤ := by rw [RingHom.map_closure, Set.image_singleton, hρ]
  have hres : ∀ r, ∃ s ∈ S, ∃ t, r = s + (n : R) * t := by
    intro r
    have : red r ∈ S.map red := by rw [hmap]; trivial
    obtain ⟨s, hs, hrs⟩ := this
    obtain ⟨t, ht⟩ := hker (r - s) (by rw [map_sub, hrs, sub_self])
    exact ⟨s, hs, t, by rw [← ht]; ring⟩
  have key : ∀ k, ∀ r, ∃ s ∈ S, ∃ t, r = s + (n : R) ^ k * t := by
    intro k
    induction k with
    | zero => intro r; exact ⟨0, S.zero_mem, r, by simp⟩
    | succ k ih =>
      intro r
      obtain ⟨s, hs, t, rfl⟩ := ih r
      obtain ⟨s', hs', t', rfl⟩ := hres t
      refine ⟨s + (n : R) ^ k * s', S.add_mem hs (S.mul_mem (S.pow_mem (natCast_mem S n) k) hs'), t', ?_⟩
      ring
  rw [eq_top_iff]
  intro r _
  obtain ⟨s, hs, t, rfl⟩ := key κ r
  rw [hPk, zero_mul, add_zero]; exact hs

theorem mem_closure_of_mul_eq_one_of_finite {F : Type} [CommRing F] [Finite F] (a b : F) (h : a * b = 1) :
    a ∈ Subring.closure ({b} : Set F) := by
  obtain ⟨n, hn, hidem⟩ := exists_pow_mul_pow_eq_self_of_finite b
  have hab : ∀ k : ℕ, a ^ k * b ^ k = 1 := fun k => by rw [← mul_pow, h, one_pow]
  have h1 : b ^ n = 1 := by
    calc b ^ n = (a ^ n * b ^ n) * b ^ n := by rw [hab, one_mul]
      _ = a ^ n * (b ^ n * b ^ n) := by ring
      _ = 1 := by rw [hidem, hab]
  have : a = b ^ (n - 1) := by
    calc a = a * b ^ n := by rw [h1, mul_one]
      _ = a * b * b ^ (n - 1) := by rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel hn]
      _ = b ^ (n - 1) := by rw [h, one_mul]
  rw [this]
  exact Subring.pow_mem _ (Subring.subset_closure (Set.mem_singleton _)) _

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem closure_singleton_cK_eq_top (X : Src K) (om : TeichmullerMapData X.k p) (κ : ℕ) :
    Subring.closure ({cK X om κ} : Set (BaseWittLevelRing X om κ)) = ⊤ := by
  rw [eq_top_iff]
  rintro r -
  obtain ⟨⟨x, hx⟩, rfl⟩ := Ideal.Quotient.mk_surjective r
  set S := Subring.closure ({cK X om κ} : Set (BaseWittLevelRing X om κ))
  refine Subring.closure_induction (p := fun y hy => (Ideal.Quotient.mk _ (⟨y, hy⟩ : W0 X om) : BaseWittLevelRing X om κ) ∈ S)
    ?_ ?_ ?_ ?_ ?_ ?_ hx
  · rintro y (⟨z, -, rfl⟩ | hy)
    · have := mk_padicInt_eq_natCast_appr X om κ z
      simp only at this ⊢
      rw [this]; exact natCast_mem S _
    · rw [Set.mem_singleton_iff] at hy
      subst hy
      exact Subring.subset_closure (Set.mem_singleton _)
  · exact S.zero_mem
  · exact S.one_mem
  · intro y z hy hz h1 h2
    have : (⟨y + z, Subring.add_mem _ hy hz⟩ : W0 X om) = ⟨y, hy⟩ + ⟨z, hz⟩ := rfl
    simp only [this, map_add]; exact S.add_mem h1 h2
  · intro y hy h1
    have : (⟨-y, Subring.neg_mem _ hy⟩ : W0 X om) = -⟨y, hy⟩ := rfl
    simp only [this, map_neg]; exact S.neg_mem h1
  · intro y z hy hz h1 h2
    have : (⟨y * z, Subring.mul_mem _ hy hz⟩ : W0 X om) = ⟨y, hy⟩ * ⟨z, hz⟩ := rfl
    simp only [this, map_mul]; exact S.mul_mem h1 h2

end Hzk
end G
end PadicSections
