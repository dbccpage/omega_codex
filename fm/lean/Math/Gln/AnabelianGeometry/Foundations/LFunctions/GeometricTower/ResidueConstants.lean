import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.Main

noncomputable section

namespace PadicSections
namespace G
namespace ResidueCongruentConstant

open Polynomial

theorem iter_pow {R : Type*} [CommRing R] (p d : ℕ) [ExpChar R p] (k : ℕ) (x : R) :
    (⇑(iterateFrobenius R p d))^[k] x = x ^ ((p ^ d) ^ k) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, iterateFrobenius_def, ← pow_mul, ← pow_succ']

theorem periodic {F : Type*} [Field F] (φ : F →+* F) (Q : F[X]) (hQ : Q ≠ 0)
    (hfix : Q.map φ = Q) (x : F) (hx : Q.eval x = 0) : ∃ k, 1 ≤ k ∧ φ^[k] x = x := by
  have hmem : ∀ n : ℕ, φ^[n] x ∈ {y | Q.eval y = 0} := by
    intro n
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      simp only [Set.mem_ofPred_eq] at ih ⊢
      rw [← hfix, eval_map, eval₂_at_apply, ih, map_zero]
  have hfin : {y | Q.eval y = 0}.Finite := by
    classical
    refine (Q.roots.toFinset.finite_toSet).subset ?_
    intro y hy
    simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hQ, IsRoot.def]
    exact hy
  obtain ⟨m, n, hmn, he⟩ := hfin.exists_lt_map_eq_of_forall_mem (f := fun n => φ^[n] x) hmem
  refine ⟨n - m, by omega, ?_⟩
  have e : n = m + (n - m) := by omega
  rw [e, Function.iterate_add_apply] at he
  exact (φ.injective.iterate m) he.symm

theorem fac {L : Type*} [Field L] [IsAlgClosed L] (s : ValuationSubring L) (a : L) (N : ℕ)
    (hN : 2 ≤ N) (h : s.valuation (a ^ N - a) < 1) :
    ∃ c : L, c ^ N = c ∧ s.valuation (a - c) < 1 := by
  set P : L[X] := X ^ N - X with hP
  have hm : P.Monic :=
    monic_X_pow_sub (degree_X_le.trans_lt (by exact_mod_cast (by omega : 1 < N)))
  have hprod := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm
    IsAlgClosed.card_roots_eq_natDegree
  have he : (P.roots.map fun c => a - c).prod = a ^ N - a := by
    have h1 := congrArg (eval a) hprod
    rw [eval_multiset_prod, Multiset.map_map] at h1
    simpa [P, Function.comp_def] using h1
  by_contra hno
  push Not at hno
  apply (not_le.2 h)
  rw [← he, map_multiset_prod]
  apply Multiset.one_le_prod_of_one_le
  intro x hx
  rw [Multiset.map_map, Multiset.mem_map] at hx
  obtain ⟨c, hc, rfl⟩ := hx
  rw [mem_roots hm.ne_zero, IsRoot.def, hP, eval_sub, eval_pow, eval_X, sub_eq_zero] at hc
  exact hno c hc

end ResidueCongruentConstant
end G
end PadicSections

namespace PadicSections
namespace G
namespace ResidueCongruentConstant

open Polynomial

theorem valuation_pow_card_residueField_sub_lt_one {K : Type} [Field K] (s : ValuationSubring (HE.Cl K))
    [Fintype (IsLocalRing.ResidueField (HE.below s))] (y : K) (hy : y ∈ HE.below s) :
    s.valuation (algebraMap K (HE.Cl K) y ^ Fintype.card (IsLocalRing.ResidueField (HE.below s)) -
      algebraMap K (HE.Cl K) y) < 1 := by
  let y' : HE.below s := ⟨y, hy⟩
  have h1 : IsLocalRing.residue (HE.below s)
      (y' ^ Fintype.card (IsLocalRing.ResidueField (HE.below s)) - y') = 0 := by
    rw [map_sub, map_pow, FiniteField.pow_card, sub_self]
  rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff] at h1
  have h2 := (comap_valuation_lt_one_iff_map (algebraMap K (HE.Cl K)) s _).1 h1
  simpa [y'] using h2

theorem res_pow {p : ℕ} (hp : p.Prime) {ka K : Type} [Field ka] [Finite ka] [CharP ka p]
    [Field K] [Algebra ka K] (hK : B.IsFunField ka K) (s : ValuationSubring (HE.Cl K))
    (hs : s ≠ ⊤) (a : HE.Cl K) (ha : a ∈ s) :
    ∃ n : ℕ, 1 ≤ n ∧ s.valuation (a ^ (p ^ n) - a) < 1 := by
  classical
  haveI := finite_residueField_below hK s hs
  set A := HE.below s with hA
  set R := IsLocalRing.ResidueField A
  have : Fact p.Prime := ⟨hp⟩
  have hpK : (p : K) = 0 := by
    rw [← map_natCast (algebraMap ka K), CharP.cast_eq_zero, map_zero]
  have hpA : (p : A) = 0 := Subtype.ext (by simpa using hpK)
  have : CharP R p := (CharP.charP_iff_prime_eq_zero hp).2 (by
    rw [← map_natCast (IsLocalRing.residue A), hpA, map_zero])
  letI : Fintype R := Fintype.ofFinite R
  obtain ⟨d, -, hd⟩ := FiniteField.card R p
  set kS := IsLocalRing.ResidueField s
  have hps : (p : s) = 0 := Subtype.ext (by
    change ((p : ℕ) : HE.Cl K) = 0
    rw [← map_natCast (algebraMap K (HE.Cl K)), hpK, map_zero])
  have : CharP kS p := (CharP.charP_iff_prime_eq_zero hp).2 (by
    rw [← map_natCast (IsLocalRing.residue s), hps, map_zero])
  have : ExpChar kS p := ExpChar.prime hp
  let φ := iterateFrobenius kS p d
  let ι : A.toSubring →+* s :=
    ((algebraMap K (HE.Cl K)).comp A.toSubring.subtype).codRestrict s (fun x => x.2)
  set f := minpoly K a
  have hf0 : f ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral a)
  obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image f.support (fun i => A.valuation (f.coeff i))
    (nonempty_support_iff.2 hf0)
  set u := f.coeff i0
  have hu : u ≠ 0 := mem_support_iff.1 hi0
  set g : K[X] := C u⁻¹ * f
  have hgc : ∀ i, g.coeff i ∈ A := by
    intro i
    rw [coeff_C_mul]
    by_cases hfi : f.coeff i = 0
    · rw [hfi, mul_zero]; exact A.zero_mem
    rw [← A.valuation_le_one_iff, map_mul, map_inv₀,
      inv_mul_le_iff₀ ((Valuation.pos_iff _).2 hu), mul_one]
    exact hmax i (mem_support_iff.2 hfi)
  have gp : (↑g.coeffs : Set K) ⊆ A.toSubring := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := mem_coeffs_iff.1 hx
    exact hgc i
  set P := g.toSubring A.toSubring gp
  set Q := P.map ((IsLocalRing.residue s).comp ι)
  have hP0 : P.coeff i0 = 1 := Subtype.ext (by
    rw [coeff_toSubring, coeff_C_mul, inv_mul_cancel₀ hu]; rfl)
  have hQ0 : Q ≠ 0 := by
    intro h
    have := congrArg (fun q => q.coeff i0) h
    simp only [Q, coeff_map, hP0, map_one, coeff_zero] at this
    exact one_ne_zero this
  have hfix : Q.map φ = Q := by
    ext i
    simp only [Q, coeff_map, RingHom.comp_apply]
    rw [iterateFrobenius_def, ← hd, ← map_pow, ← sub_eq_zero, ← map_sub,
      IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
    exact valuation_pow_card_residueField_sub_lt_one s _ (P.coeff i).2
  set x : s := ⟨a, ha⟩
  have hPa : eval x (P.map ι) = 0 := by
    apply Subtype.ext
    have e1 : (P.map ι).map s.subtype = g.map (algebraMap K (HE.Cl K)) := by
      rw [map_map, show s.subtype.comp ι = (algebraMap K (HE.Cl K)).comp A.toSubring.subtype
        from rfl, ← map_map, map_toSubring]
    change s.subtype (eval x (P.map ι)) = 0
    rw [← eval₂_at_apply, ← eval_map, e1, eval_map_algebraMap]
    simp only [g, map_mul, aeval_C, mul_eq_zero]
    exact Or.inr (minpoly.aeval K a)
  have hQx : Q.eval (IsLocalRing.residue s x) = 0 := by
    rw [show Q = (P.map ι).map (IsLocalRing.residue s) by rw [map_map], eval_map,
      eval₂_at_apply, hPa, map_zero]
  obtain ⟨k, hk, hper⟩ := periodic φ Q hQ0 hfix _ hQx
  rw [iter_pow, ← map_pow, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
    ValuationSubring.valuation_lt_one_iff] at hper
  refine ⟨d * k, Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero d.ne_zero (by omega)), ?_⟩
  rw [pow_mul]
  simpa [x] using hper

theorem res_const {p : ℕ} (hp : p.Prime) {ka K : Type} [Field ka] [Finite ka] [CharP ka p]
    [Field K] [Algebra ka K] (hK : B.IsFunField ka K) (s : ValuationSubring (HE.Cl K))
    (hs : s ≠ ⊤) (a : HE.Cl K) (ha : a ∈ s) :
    ∃ c ∈ HE.kSet (K := K) p, s.valuation (a - c) < 1 := by
  obtain ⟨n, hn, h⟩ := res_pow hp hK s hs a ha
  obtain ⟨c, hc, hv⟩ := fac s a (p ^ n)
    (hp.two_le.trans (Nat.le_self_pow (by omega) p)) h
  exact ⟨c, ⟨n, hn, hc⟩, hv⟩

end ResidueCongruentConstant
end G
end PadicSections
