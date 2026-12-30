import Gln.AnabelianGeometry.Foundations.Valuations.DecompositionGroups.TrivialValuation

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open IntermediateField Polynomial

variable {K : Type} [Field K] {p : ℕ} [hp : Fact p.Prime] [hc : CharP (HE.Cl K) p]

omit hc in
theorem exists_constant_near_of_valuation_pow_sub_lt_one (w : ValuationSubring (HE.Cl K)) {x : HE.Cl K} (hx : x ∈ w) (n : ℕ) (hn : 1 ≤ n)
    (hv : w.valuation (x ^ p ^ n - x) < 1) : ∃ c ∈ HE.kSet (K := K) p, w.valuation (x - c) < 1 := by
  set N := p ^ n with hN
  have h2 : 2 ≤ N := by
    calc 2 ≤ p := hp.out.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ n := Nat.pow_le_pow_right hp.out.pos hn
  let P : (HE.Cl K)[X] := X ^ N - X
  have hmon : P.Monic := Polynomial.monic_X_pow_sub (by rw [Polynomial.degree_X]; exact_mod_cast (by omega : 1 < N))
  have hprod := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon IsAlgClosed.card_roots_eq_natDegree
  have he : (P.roots.map fun a => x - a).prod = x ^ N - x := by
    have := congrArg (Polynomial.eval x) hprod
    simpa [P, Polynomial.eval_multiset_prod, Multiset.map_map] using this
  by_contra hno
  push_neg at hno
  have hall : ∀ a ∈ P.roots, w.valuation (x - a) = 1 := by
    intro a ha
    have hr : a ^ N - a = 0 := by
      have := (Polynomial.mem_roots hmon.ne_zero).mp ha
      simpa [P, Polynomial.IsRoot] using this
    have hk : a ∈ HE.kSet (K := K) p := ⟨n, hn, sub_eq_zero.mp hr⟩
    exact le_antisymm ((w.valuation_le_one_iff _).mpr (w.sub_mem hx (constant_mem_valuationSubring₃ w hk))) (hno a hk)
  have h1 : w.valuation (x ^ N - x) = 1 := by
    rw [← he, map_multiset_prod, Multiset.map_map]
    refine Multiset.prod_eq_one fun y hy => ?_
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hy
    exact hall a ha
  rw [h1] at hv
  exact lt_irrefl _ hv

omit hc in
theorem exists_constant_residue [CharP K p] {ka : Type} [Field ka] [Finite ka] [Algebra ka K] (hK : B.IsFunField ka K)
    (w : ValuationSubring (HE.Cl K)) (hw : w ≠ ⊤) :
    ∀ x ∈ w, ∃ c ∈ HE.kSet (K := K) p, w.valuation (x - c) < 1 := by
  intro x hx
  let F : IntermediateField K (HE.Cl K) := adjoin K {x}
  have hfd : FiniteDimensional K F := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  have : Algebra.IsAlgebraic F (HE.Cl K) := Algebra.IsAlgebraic.tower_top (K := K) F
  let X : Cv K := ⟨F, ∅⟩
  set v := w.comap (algebraMap F (HE.Cl K)) with hvd
  have hv : v ≠ ⊤ := fun h => hw (valuationSubring_eq_top_of_comap_eq_top₄ (E := F) w h)
  obtain ⟨hfin, -⟩ := exists_place_over_and_frobenius_element p hK X hfd v hv
  have : CharP F p := charP_of_injective_algebraMap (algebraMap K F).injective p
  have hRc : CharP (IsLocalRing.ResidueField v) p := by
    rw [CharP.charP_iff_prime_eq_zero hp.out]
    have h0 : (p : v) = 0 := by
      apply Subtype.ext
      push_cast
      exact CharP.cast_eq_zero F p
    rw [← map_natCast (IsLocalRing.residue v), h0, map_zero]
  letI := Fintype.ofFinite (IsLocalRing.ResidueField v)
  obtain ⟨n, -, hn⟩ := FiniteField.card (IsLocalRing.ResidueField v) p
  let xF : F := ⟨x, mem_adjoin_simple_self K x⟩
  have hxv : xF ∈ v := hx
  let a : v := ⟨xF, hxv⟩
  have hr : IsLocalRing.residue v (a ^ p ^ (n : ℕ) - a) = 0 := by
    rw [map_sub, map_pow, ← hn, FiniteField.pow_card, sub_self]
  have hm := (IsLocalRing.residue_eq_zero_iff _).mp hr
  rw [ValuationSubring.valuation_lt_one_iff] at hm
  refine exists_constant_near_of_valuation_pow_sub_lt_one w hx n n.pos ?_
  set y : F := xF ^ p ^ (n : ℕ) - xF with hyd
  have hy : v.valuation y < 1 := by simpa [a, hyd] using hm
  have hyc : ((y : F) : HE.Cl K) = x ^ p ^ (n : ℕ) - x := by simp [hyd, xF]
  rw [← hyc]
  by_cases h0 : y = 0
  · rw [h0]; simp
  have h0' : ((y : F) : HE.Cl K) ≠ 0 := by simpa using h0
  rw [valuation_lt_one_iff_inv_not_mem _ h0] at hy
  rw [valuation_lt_one_iff_inv_not_mem _ h0']
  intro hi
  apply hy
  show algebraMap F (HE.Cl K) y⁻¹ ∈ w
  simpa using hi

end AffineCurveCorrespondences
end G
end PadicSections
