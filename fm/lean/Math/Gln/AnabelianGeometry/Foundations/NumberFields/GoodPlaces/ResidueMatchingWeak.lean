import Mathlib
import Gln.AnabelianGeometry.Foundations.NumberFields.GoodPlaces.ResidueMatchingWeakStatement

noncomputable section

namespace PadicSections
namespace G

open GenusZeroSpecialisation HR Polynomial

namespace ResidueValuationLemmas

variable {L : Type} [Field L]

theorem resEq (B : ValuationSubring L) (x y : L) (hx : x ∈ B) (hy : y ∈ B)
    (h : B.valuation (x - y) < 1) :
    IsLocalRing.residue B ⟨x, hx⟩ = IsLocalRing.residue B ⟨y, hy⟩ := by
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  exact h

theorem mulLt (B : ValuationSubring L) {a x : L} (ha : a ∈ B) (hx : B.valuation x < 1) :
    B.valuation (a * x) < 1 := by
  rw [map_mul]
  refine lt_of_le_of_lt ?_ hx
  exact mul_le_of_le_one_left' ((B.valuation_le_one_iff a).2 ha)

theorem unitInt (B : ValuationSubring L) (p : ℕ) (hp : p.Prime) (hpB : B.valuation (p : L) < 1)
    (n : ℤ) (hn : ¬ (p : ℤ) ∣ n) : (n : L)⁻¹ ∈ B := by
  by_contra hni
  have hnv : B.valuation (n : L) < 1 := by
    rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or]
    exact Or.inr hni
  obtain ⟨a, b, hab⟩ :=
    (Irreducible.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp).irreducible).mpr hn
  have h1 := congrArg (Int.cast : ℤ → L) hab
  push_cast at h1
  have h2 : B.valuation ((a : L) * (p : L) + (b : L) * (n : L)) < 1 :=
    Valuation.map_add_lt _ (mulLt B (intCast_mem B a) hpB) (mulLt B (intCast_mem B b) hnv)
  rw [h1, map_one] at h2
  exact lt_irrefl _ h2

end ResidueValuationLemmas

theorem existsPlaceResiduesFixedOn_of (hS : SchurMonicRootModPrime) (hR : IntegralPrimitiveElement) (hA : ResidueFieldAlgebraicOverPrime) : ExistsPlaceResiduesFixedOn := by
  intro l K _ _ T U hU
  classical
  obtain ⟨θ, hθ, hrep⟩ := hR K
  choose g D hD hgD using hrep
  let Z : Finset K := T ∪ U ∪ U.image (fun c => c⁻¹)
  let M : ℕ := max l 1 * ∏ c ∈ Z, (D c).natAbs
  have hM : M ≠ 0 := by
    refine Nat.mul_ne_zero (by omega) ?_
    rw [Finset.prod_ne_zero_iff]
    intro c _
    exact Int.natAbs_ne_zero.mpr (hD c)
  obtain ⟨p, m, hp, hpM, hpf⟩ :=
    hS (minpoly ℤ θ) (minpoly.monic hθ) (minpoly.natDegree_pos hθ) M hM
  have hpl : p ≠ l := by
    rintro rfl
    apply hpM
    exact Dvd.dvd.mul_right (by simp [max_eq_left hp.one_lt.le]) _
  have hpD : ∀ c ∈ Z, ¬ (p : ℤ) ∣ D c := by
    intro c hc h
    apply hpM
    exact Dvd.dvd.mul_left (dvd_trans (Int.natCast_dvd.mp h) (Finset.dvd_prod_of_mem (fun c => (D c).natAbs) hc)) _
  let A : Subring (HE.Cl K) := (Polynomial.aeval (R := ℤ) (algebraMap K (HE.Cl K) θ)).toRingHom.range
  have memA : ∀ q : ℤ[X], Polynomial.aeval (algebraMap K (HE.Cl K) θ) q ∈ A := fun q => ⟨q, rfl⟩
  let a1 : A := ⟨(p : HE.Cl K), natCast_mem A p⟩
  let a2 : A := ⟨algebraMap K (HE.Cl K) θ - (m : HE.Cl K), by
    have := memA (X - C m)
    rwa [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, eq_intCast] at this⟩
  let I : Ideal A := Ideal.span {a1, a2}
  have hI : I ≠ ⊤ := by
    intro htop
    have h1 : (1 : A) ∈ I := htop ▸ Submodule.mem_top
    obtain ⟨x, y, hxy⟩ := Ideal.mem_span_pair.mp h1
    obtain ⟨qx, hqx⟩ := x.2
    obtain ⟨qy, hqy⟩ := y.2
    have hx : Polynomial.aeval (algebraMap K (HE.Cl K) θ) qx = (x : HE.Cl K) := hqx
    have hy : Polynomial.aeval (algebraMap K (HE.Cl K) θ) qy = (y : HE.Cl K) := hqy
    have hval : (x : HE.Cl K) * (p : HE.Cl K) + (y : HE.Cl K) * (algebraMap K (HE.Cl K) θ - (m : HE.Cl K)) = 1 := by
      simpa [a1, a2] using congrArg Subtype.val hxy
    have key : Polynomial.aeval θ (qx * C (p : ℤ) + qy * (X - C m) - 1) = 0 := by
      apply (algebraMap K (HE.Cl K)).injective
      rw [map_zero, ← Polynomial.aeval_algebraMap_apply]
      simp only [map_sub, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, map_one, hx, hy]
      simp only [eq_intCast, Int.cast_natCast]
      linear_combination hval
    obtain ⟨r, hr⟩ := minpoly.isIntegrallyClosed_dvd hθ key
    have he := congrArg (Polynomial.eval m) hr
    simp only [eval_sub, eval_add, eval_mul, eval_C, eval_X, eval_one, sub_self, mul_zero,
      add_zero] at he
    have h3 : (p : ℤ) ∣ (minpoly ℤ θ).eval m * r.eval m := Dvd.dvd.mul_right hpf _
    rw [← he] at h3
    have h4 : (p : ℤ) ∣ qx.eval m * p := Dvd.intro_left _ rfl
    have h5 : (p : ℤ) ∣ 1 := by
      have := Int.dvd_sub h4 h3
      simpa using this
    have h6 : p ∣ 1 := by exact_mod_cast h5
    exact hp.ne_one (Nat.dvd_one.mp h6)
  obtain ⟨B, hAB, hIB⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  have hpB : B.valuation (p : HE.Cl K) < 1 :=
    (ValuationSubring.mem_nonunits_iff B).mp (hIB ⟨a1, Ideal.subset_span (by simp), rfl⟩)
  have hθB : B.valuation (algebraMap K (HE.Cl K) θ - (m : HE.Cl K)) < 1 :=
    (ValuationSubring.mem_nonunits_iff B).mp (hIB ⟨a2, Ideal.subset_span (by simp), rfl⟩)
  have inB : ∀ q : ℤ[X], Polynomial.aeval (algebraMap K (HE.Cl K) θ) q ∈ B := fun q => hAB (memA q)
  have resB : ∀ q : ℤ[X], B.valuation (Polynomial.aeval (algebraMap K (HE.Cl K) θ) q -
      ((q.eval m : ℤ) : HE.Cl K)) < 1 := by
    intro q
    obtain ⟨r, hr⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (a := m) (p := q)
    have e : Polynomial.aeval (algebraMap K (HE.Cl K) θ) q - ((q.eval m : ℤ) : HE.Cl K) =
        (algebraMap K (HE.Cl K) θ - (m : HE.Cl K)) * Polynomial.aeval (algebraMap K (HE.Cl K) θ) r := by
      have := congrArg (Polynomial.aeval (algebraMap K (HE.Cl K) θ)) hr
      simpa using this
    rw [e, mul_comm]
    exact ResidueValuationLemmas.mulLt B (inB r) hθB
  have repL : ∀ c, algebraMap K (HE.Cl K) c * ((D c : ℤ) : HE.Cl K) =
      Polynomial.aeval (algebraMap K (HE.Cl K) θ) (g c) := by
    intro c
    have := congrArg (algebraMap K (HE.Cl K)) (hgD c)
    rw [map_mul, map_intCast, ← Polynomial.aeval_algebraMap_apply] at this
    exact this
  have invD : ∀ c ∈ Z, ((D c : ℤ) : HE.Cl K)⁻¹ ∈ B := fun c hc =>
    ResidueValuationLemmas.unitInt B p hp hpB _ (hpD c hc)
  have DL0 : ∀ c, ((D c : ℤ) : HE.Cl K) ≠ 0 := by
    intro c; exact_mod_cast hD c
  have inZ : ∀ c ∈ Z, algebraMap K (HE.Cl K) c ∈ B := by
    intro c hc
    have e : algebraMap K (HE.Cl K) c = Polynomial.aeval (algebraMap K (HE.Cl K) θ) (g c) *
        ((D c : ℤ) : HE.Cl K)⁻¹ := by
      rw [← repL c, mul_inv_cancel_right₀ (DL0 c)]
    rw [e]
    exact mul_mem (inB _) (invD c hc)
  have hne : B ≠ ⊤ := by
    intro htop
    have hin : (p : HE.Cl K)⁻¹ ∈ B := by rw [htop]; trivial
    have h0 : (p : HE.Cl K) ≠ 0 := by exact_mod_cast hp.ne_zero
    rcases (ValuationSubring.mem_nonunits_iff_or B).mp ((ValuationSubring.mem_nonunits_iff B).mpr hpB) with h | h
    · exact h0 h
    · exact h hin
  have hch : CharP (ClosureResidueField B) p := by
    refine (CharP.charP_iff_prime_eq_zero hp).2 ?_
    rw [← map_natCast (IsLocalRing.residue B), IsLocalRing.residue_eq_zero_iff,
      ValuationSubring.valuation_lt_one_iff]
    exact_mod_cast hpB
  refine ⟨p, B, hne, hp, hpl, hch, hA K p B hne hp hch, ?_, ?_, ?_⟩
  · intro c hc
    exact inZ c (by simp [Z, hc])
  · intro c hc
    refine ⟨inZ c (by simp [Z, hc]), ?_⟩
    rw [← map_inv₀]
    exact inZ _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hc))
  · intro c hc h σ
    have hcZ : c ∈ Z := by simp [Z, hc]
    have hDB : ((D c : ℤ) : HE.Cl K) ∈ B := intCast_mem B _
    have e0 : res B _ h * res B _ hDB = res B _ (inB (g c)) := by
      simp only [res]
      rw [← map_mul]
      congr 1
      exact Subtype.ext (repL c)
    have hD' : res B _ hDB = ((D c : ℤ) : ClosureResidueField B) := by
      simp only [res]
      rw [← map_intCast (IsLocalRing.residue B)]
      congr 1
    have hg' : res B _ (inB (g c)) = (((g c).eval m : ℤ) : ClosureResidueField B) := by
      simp only [res]
      rw [ResidueValuationLemmas.resEq B _ _ (inB (g c)) (intCast_mem B _) (resB (g c)),
        ← map_intCast (IsLocalRing.residue B)]
      congr 1
    have e1 : res B _ h * ((D c : ℤ) : ClosureResidueField B) = (((g c).eval m : ℤ) : ClosureResidueField B) := by
      rw [← hD', ← hg', e0]
    have hD0 : ((D c : ℤ) : ClosureResidueField B) ≠ 0 := by
      intro h0
      rw [← hD', res, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff] at h0
      have h7 := ResidueValuationLemmas.mulLt B (invD c hcZ) h0
      rw [inv_mul_cancel₀ (DL0 c), map_one] at h7
      exact lt_irrefl _ h7
    have e2 := congrArg σ e1
    rw [map_mul, map_intCast, map_intCast] at e2
    exact mul_right_cancel₀ hD0 (e2.trans e1.symm)

end G
end PadicSections
