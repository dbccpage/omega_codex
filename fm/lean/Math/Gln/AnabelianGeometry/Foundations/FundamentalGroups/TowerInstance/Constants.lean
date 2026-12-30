import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZero
import Gln.AnabelianGeometry.Foundations.Valuations.PlacesOfLine.FrobeniusPeriodicSubfield

noncomputable section

namespace PadicSections
namespace G
namespace CcHypTwoB

open HR

variable {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP (HE.Cl K) p]

theorem kF_eq : kF (K := K) p = FrobeniusPeriodicSubfield.sub (F := HE.Cl K) p :=
  le_antisymm (Subfield.closure_le.2 fun _ hx => hx) fun _ hx => Subfield.subset_closure hx

theorem mem_closureConstants {x : HE.Cl K} : x ∈ kF (K := K) p ↔ ∃ n : ℕ, 1 ≤ n ∧ x ^ (p ^ n) = x := by
  rw [kF_eq]; rfl

theorem isAlgClosed_closureConstants : IsAlgClosed (kF (K := K) p) := by
  apply IsAlgClosed.of_exists_root
  intro P hm _
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root (P.map (kF (K := K) p).subtype) (by
    rw [Polynomial.degree_map]; exact (Polynomial.degree_pos_of_irreducible ‹_›).ne')
  have hP0 : P.map (kF (K := K) p).subtype ≠ 0 := Polynomial.map_ne_zero hm.ne_zero
  have hmem := FrobeniusPeriodicSubfield.mem_of_root (F := HE.Cl K) p hP0 (fun n => by
    rw [Polynomial.coeff_map, ← kF_eq]; exact (P.coeff n).2) hy
  rw [← kF_eq] at hmem
  refine ⟨⟨y, hmem⟩, ?_⟩
  apply (kF (K := K) p).subtype_injective
  rw [map_zero, ← hy, Polynomial.eval_map]
  exact (Polynomial.eval₂_at_apply (p := P) (kF (K := K) p).subtype ⟨y, hmem⟩).symm

theorem map_mem (g : HE.GK K) {x : HE.Cl K} (hx : x ∈ kF (K := K) p) : g x ∈ kF (K := K) p := by
  obtain ⟨n, hn, h⟩ := (mem_closureConstants p).1 hx
  exact (mem_closureConstants p).2 ⟨n, hn, by rw [← map_pow, h]⟩

def gk (g : HE.GK K) (c : kF (K := K) p) : kF (K := K) p := ⟨g c, map_mem p g c.2⟩

theorem gk_surjective₂ (g : HE.GK K) : Function.Surjective (gk p g) := fun c =>
  ⟨⟨g.symm c, map_mem p g.symm c.2⟩, Subtype.ext (by simp [gk])⟩

theorem gk_iterate_apply (g : HE.GK K) (J : ℕ) (c : kF (K := K) p) :
    (((gk p g)^[J] c : kF (K := K) p) : HE.Cl K) = (g ^ J) c := by
  induction J with
  | zero => rfl
  | succ J ih => rw [Function.iterate_succ_apply', pow_succ', AlgEquiv.mul_apply, ← ih]; rfl

theorem kF_le (u : ValuationSubring (HE.Cl K)) {x : HE.Cl K} (hx : x ∈ kF (K := K) p) : x ∈ u := by
  obtain ⟨n, hn, h⟩ := (mem_closureConstants p).1 hx
  rw [← ValuationSubring.valuation_le_one_iff]
  by_contra h1
  push Not at h1
  have h2 : 1 < p ^ n := Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt
  have h3 : u.valuation x ^ 1 < u.valuation x ^ (p ^ n) := pow_lt_pow_right₀ h1 h2
  rw [pow_one, ← map_pow, h] at h3
  exact lt_irrefl _ h3

theorem kF_unit (u : ValuationSubring (HE.Cl K)) {x : HE.Cl K} (hx : x ∈ kF (K := K) p)
    (h : u.valuation x < 1) : x = 0 := by
  by_contra h0
  have h1 := kF_le p u ((kF (K := K) p).inv_mem hx)
  rw [← ValuationSubring.valuation_le_one_iff, map_inv₀] at h1
  have h0' : u.valuation x ≠ 0 := (Valuation.ne_zero_iff _).2 h0
  exact absurd h (not_lt.2 ((inv_le_one₀ (zero_lt_iff.2 h0')).1 h1))

theorem gk_apply_of_frobenius {g : HE.GK K} {u : ValuationSubring (HE.Cl K)} {d : ℕ} (hF : HE.Fr p g u d)
    (c : kF (K := K) p) : ((gk p g c : kF (K := K) p) : HE.Cl K) = (c : HE.Cl K) ^ (p ^ d) := by
  have h := hF.2.2 c (kF_le p u c.2)
  have hm : g c - (c : HE.Cl K) ^ (p ^ d) ∈ kF (K := K) p :=
    (kF (K := K) p).sub_mem (map_mem p g c.2) ((kF (K := K) p).pow_mem c.2 _)
  exact sub_eq_zero.1 (kF_unit p u hm h)

theorem finite_fixedPoints_gk_iterate {g : HE.GK K} {u : ValuationSubring (HE.Cl K)} {d : ℕ} (hF : HE.Fr p g u d)
    (M : ℕ) (hM : 1 ≤ M) : {c | (gk p g)^[M] c = c}.Finite := by
  have hI : ∀ (N : ℕ) (c : kF (K := K) p), (gk p g)^[N] c = c ^ (p ^ (d * N)) := by
    intro N
    induction N with
    | zero => intro c; simp
    | succ N ih =>
      intro c
      rw [Function.iterate_succ_apply', ih]
      apply Subtype.ext
      rw [gk_apply_of_frobenius p hF, Nat.mul_succ, pow_add, pow_mul]
      simp only [SubmonoidClass.coe_pow]
      rw [← pow_mul]
  have h1 : 1 < p ^ (d * M) :=
    Nat.one_lt_pow (Nat.mul_ne_zero (by have := hF.1; omega) (by omega)) (Fact.out : p.Prime).one_lt
  classical
  refine ((Polynomial.X ^ (p ^ (d * M)) - Polynomial.X : Polynomial (kF (K := K) p)).roots.toFinset.finite_toSet).subset ?_
  intro c hc
  simp only [Set.mem_ofPred_eq, hI] at hc
  simp only [Multiset.mem_toFinset, Finset.mem_coe]
  rw [Polynomial.mem_roots (FiniteField.X_pow_card_sub_X_ne_zero _ h1)]
  simp [hc]

end CcHypTwoB
end G
end PadicSections
