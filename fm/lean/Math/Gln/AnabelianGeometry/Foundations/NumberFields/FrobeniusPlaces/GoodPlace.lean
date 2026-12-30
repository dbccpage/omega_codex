import Mathlib
import Gln.AnabelianGeometry.Foundations.NumberFields.FrobeniusPlaces.GoodPlaceStatement
import Gln.AnabelianGeometry.Foundations.Valuations.AttainedBound.DependentFormBasic

noncomputable section

namespace PadicSections
namespace G

open GenusZeroSpecialisation HR

section
variable {K : Type} [Field K]

theorem degreeOnePlace_res₂ {p : ℕ} {u : ValuationSubring (HE.Cl K)} {g : HE.GK K} (hF : HE.Fr p g u 1)
    (a : HE.Cl K) (ha : a ∈ u) :
    IsLocalRing.residue u ⟨g a, (hF.2.1 a).2 ha⟩ = (IsLocalRing.residue u ⟨a, ha⟩) ^ p := by
  have hv := hF.2.2 a ha
  rw [pow_one] at hv
  have hmem : g a - a ^ p ∈ u := (u.valuation_le_one_iff _).1 hv.le
  have hm : (⟨g a - a ^ p, hmem⟩ : u) ∈ IsLocalRing.maximalIdeal u :=
    (u.valuation_lt_one_iff _).2 hv
  have h0 := (IsLocalRing.residue_eq_zero_iff _).2 hm
  have e : (⟨g a, (hF.2.1 a).2 ha⟩ : u) = ⟨g a - a ^ p, hmem⟩ + (⟨a, ha⟩ : u) ^ p :=
    Subtype.ext (by simp)
  rw [e, map_add, h0, zero_add, map_pow]

theorem degreeOnePlace_pow {p : ℕ} {u : ValuationSubring (HE.Cl K)} {g : HE.GK K} (hF : HE.Fr p g u 1)
    (k : ℕ) (a : HE.Cl K) (ha : a ∈ u) (hk : (g ^ k) a ∈ u) :
    IsLocalRing.residue u ⟨(g ^ k) a, hk⟩ = (IsLocalRing.residue u ⟨a, ha⟩) ^ (p ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : (g ^ k) a ∈ u := by
      clear ih hk
      induction k with
      | zero => simpa using ha
      | succ k ih2 =>
        rw [pow_succ', AlgEquiv.mul_apply]; exact (hF.2.1 _).2 ih2
    have e : (⟨(g ^ (k + 1)) a, hk⟩ : u) = ⟨g ((g ^ k) a), (hF.2.1 _).2 hk'⟩ :=
      Subtype.ext (by show (g ^ (k + 1)) a = g ((g ^ k) a); rw [pow_succ', AlgEquiv.mul_apply])
    rw [e, degreeOnePlace_res₂ hF _ hk', ih hk', ← pow_mul, pow_succ]

theorem degreeOnePlace_add {p : ℕ} {u : ValuationSubring (HE.Cl K)} {g : HE.GK K} (hF : HE.Fr p g u 1)
    (x y : ClosureResidueField u) : (x + y) ^ p = x ^ p + y ^ p := by
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective x
  obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective y
  have ha := degreeOnePlace_res₂ hF a.1 a.2
  have hb := degreeOnePlace_res₂ hF b.1 b.2
  have hab := degreeOnePlace_res₂ hF (a.1 + b.1) (add_mem a.2 b.2)
  have e : (⟨g (a.1 + b.1), (hF.2.1 _).2 (add_mem a.2 b.2)⟩ : u) =
      ⟨g a.1, (hF.2.1 _).2 a.2⟩ + ⟨g b.1, (hF.2.1 _).2 b.2⟩ := Subtype.ext (by simp)
  rw [e, map_add, ha, hb] at hab
  rw [← map_add]
  have e2 : (⟨a.1 + b.1, add_mem a.2 b.2⟩ : u) = a + b := rfl
  rw [e2] at hab
  exact hab.symm

theorem degreeOnePlace_char {p : ℕ} (hp : p.Prime) {u : ValuationSubring (HE.Cl K)} {g : HE.GK K}
    (hF : HE.Fr p g u 1) : CharP (ClosureResidueField u) p := by
  have : IsAlgClosed (ClosureResidueField u) := GrdNineADropBasic_res_algClosed u
  refine (CharP.charP_iff_prime_eq_zero hp).2 ?_
  have hf : ((Polynomial.X + 1) ^ p - Polynomial.X ^ p - 1 : Polynomial (ClosureResidueField u)) = 0 :=
    Polynomial.funext (fun r => by simp [degreeOnePlace_add hF r 1])
  have := congrArg (fun q => q.coeff 1) hf
  simpa [Polynomial.coeff_X_add_one_pow, Polynomial.coeff_X_pow, Polynomial.coeff_one,
    hp.one_lt.ne] using this

theorem degreeOnePlace_per (g : HE.GK K) (c : HE.Cl K) : ∃ n : ℕ, 0 < n ∧ (g ^ n) c = c := by
  have hi : IsIntegral K c := Algebra.IsIntegral.isIntegral c
  have h0 : minpoly K c ≠ 0 := minpoly.ne_zero hi
  have hmem : ∀ k : ℕ, (g ^ k) c ∈ (minpoly K c).rootSet (HE.Cl K) := by
    intro k
    rw [Polynomial.mem_rootSet]
    refine ⟨h0, ?_⟩
    rw [Polynomial.aeval_algEquiv, AlgHom.comp_apply, minpoly.aeval, map_zero]
  obtain ⟨a, b, hab, he⟩ := (Polynomial.rootSet_finite (minpoly K c) (HE.Cl K)).exists_lt_map_eq_of_forall_mem
    (f := fun k : ℕ => (g ^ k) c) hmem
  refine ⟨b - a, Nat.sub_pos_of_lt hab, ?_⟩
  apply (g ^ a).injective
  rw [← AlgEquiv.mul_apply, ← pow_add, Nat.add_sub_cancel' hab.le, he]

theorem degreeOnePlace_fin {p : ℕ} {u : ValuationSubring (HE.Cl K)} {g : HE.GK K} (hF : HE.Fr p g u 1)
    (x : ClosureResidueField u) : ∃ m : ℕ, 1 ≤ m ∧ x ^ (p ^ m) = x := by
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective x
  obtain ⟨n, hn, he⟩ := degreeOnePlace_per g a.1
  have hk : (g ^ n) a.1 ∈ u := by rw [he]; exact a.2
  have h := degreeOnePlace_pow hF n a.1 a.2 hk
  refine ⟨n, hn, ?_⟩
  rw [← h]
  congr 1
  exact Subtype.ext he

theorem degreeOnePlace_inj (u : ValuationSubring (HE.Cl K)) : Function.Injective (abar u (GenusZeroFrobeniusCriterion.a3 K)) := by
  have e0 : (⟨0, u.zero_mem⟩ : u) = 0 := rfl
  have e1 : (⟨1, u.one_mem⟩ : u) = 1 := rfl
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [abar, redPt, GenusZeroFrobeniusCriterion.a3, e0, e1]

theorem degreeOnePlace_norm : PtNorm (GenusZeroFrobeniusCriterion.a3 K) := by
  refine ⟨fun i j h => ?_, fun i => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all [GenusZeroFrobeniusCriterion.a3]
  · fin_cases i <;> simp [GenusZeroFrobeniusCriterion.a3]
end

theorem good_of_degree_one_frobenius : GoodOfDegreeOneFrobenius := by
  intro K _ _ l p hl hp u g hu hF hl0
  have hc : CharP (ClosureResidueField u) p := degreeOnePlace_char hp hF
  have hpl : p ≠ l := by
    rintro rfl
    exact hl0 (CharP.cast_eq_zero _ _)
  exact ⟨hpl, ⟨hu, hp, hpl, hc, degreeOnePlace_fin hF, degreeOnePlace_inj u⟩, degreeOnePlace_norm⟩

end G
end PadicSections
