import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.Defs03
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldDegree.FrobeniusExtension
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.PlacesAbove

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open HE Polynomial

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]

theorem pow_pow_mul_eq_self_of_monoid {R : Type} [Monoid R] {x : R} {m : ℕ} (h : x ^ p ^ m = x) (k : ℕ) :
    x ^ p ^ (m * k) = x := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h]

theorem constants_constantExtField (X : Cv K) {a₀ a : ℕ} (ha : 1 ≤ a) (hd : a₀ ∣ a)
    (h0 : ∀ c ∈ HE.kSet (K := K) p, c ∈ X.F ↔ c ^ p ^ a₀ = c) :
    ∀ c ∈ HE.kSet (K := K) p, c ∈ (constantExtCurve p X a).F ↔ c ^ p ^ a = c := by
  intro c hc
  refine ⟨fun hcF => ?_, fun h => Subfield.subset_closure (Or.inr h)⟩
  obtain ⟨n, hn, hcn⟩ := hc
  obtain ⟨k, rfl⟩ := hd
  have hN : 1 ≤ n * (a₀ * k) := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  obtain ⟨g, hgF, hg⟩ := frobeniusPowerLifts_holds p K X.F (n * (a₀ * k)) (a₀ * k) hN (fun c' hc' h' => by
    have := (h0 c' ⟨_, hN, h'⟩).1 hc'
    exact pow_pow_mul_eq_self_of_monoid p this k)
  rw [IntermediateField.mem_fixingSubgroup_iff] at hgF
  have hle : SubfieldWithFiniteConstants p (X.F : Set (HE.Cl K)) (a₀ * k) ≤
      RingHom.eqLocusField (g : HE.Cl K →+* HE.Cl K) (RingHom.id _) := by
    refine Subfield.closure_le.2 ?_
    rintro y (hy | hy)
    · exact hgF y hy
    · have hy' : y ^ p ^ (n * (a₀ * k)) = y := by
        rw [Nat.mul_comm]; exact pow_pow_mul_eq_self_of_monoid p hy n
      change g y = y
      rw [hg y hy']; exact hy
  have e1 : g c = c := hle (show c ∈ SubfieldWithFiniteConstants p (X.F : Set (HE.Cl K)) (a₀ * k) from hcF)
  rw [← hg c (pow_pow_mul_eq_self_of_monoid p hcn _)]; exact e1


theorem finiteDimensional_constantExtField (X : Cv K) (a : ℕ) (hX : FiniteDimensional K X.F) (ha : 1 ≤ a) :
    FiniteDimensional K (constantExtField p X.F a) := by
  classical
  haveI : CharP (HE.Cl K) p := charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p
  have hq : 1 < p ^ a := Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt
  have hne : (Polynomial.X ^ (p ^ a) - Polynomial.X : Polynomial (HE.Cl K)) ≠ 0 :=
    FiniteField.X_pow_card_sub_X_ne_zero _ hq
  set T : Set (HE.Cl K) := {c | c ^ p ^ a = c} with hTd
  have hT : T.Finite := ((Polynomial.X ^ (p ^ a) - Polynomial.X : Polynomial (HE.Cl K)).roots.toFinset.finite_toSet).subset (by
    intro c hc
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
    exact sub_eq_zero.2 hc)
  haveI : Finite T := hT.to_subtype
  haveI : FiniteDimensional K (IntermediateField.adjoin K T) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have hle : constantExtField p X.F a ≤ X.F ⊔ IntermediateField.adjoin K T := by
    intro x hx
    have : SubfieldWithFiniteConstants p (X.F : Set (HE.Cl K)) a ≤ (X.F ⊔ IntermediateField.adjoin K T).toSubfield := by
      refine Subfield.closure_le.2 ?_
      rintro y (hy | hy)
      · exact (le_sup_left : X.F ≤ _) hy
      · exact (le_sup_right : IntermediateField.adjoin K T ≤ _) (IntermediateField.subset_adjoin K T hy)
    exact this hx
  exact FiniteDimensional.of_injective (IntermediateField.inclusion hle).toLinearMap
    (IntermediateField.inclusion hle).injective

theorem constantExtCurve_excluded_finite (X : Cv K) (a : ℕ) [FiniteDimensional K (constantExtField p X.F a)] (hS : X.S.Finite) :
    (constantExtCurve p X a).S.Finite := by
  refine (hS.biUnion fun v _ => ValuationExtensionAbove.finite_valuationSubrings_above (constantExtField p X.F a) (v.comap (algebraMap K X.F))).subset ?_
  intro W hW
  refine Set.mem_biUnion (x := W.comap (IntermediateField.inclusion (constantExtField_le p X.F a)).toRingHom) hW ?_
  show W.comap (algebraMap K (constantExtField p X.F a)) = _
  ext x
  exact Iff.rfl

theorem three_le_encard_cusps_constantExtCurve (X : Cv K) (a : ℕ) (h3 : (3 : ℕ∞) ≤ {v | v ∈ X.S ∧ v ≠ ⊤}.encard) :
    (3 : ℕ∞) ≤ {v | v ∈ (constantExtCurve p X a).S ∧ v ≠ ⊤}.encard := by
  let f := fun W : ValuationSubring (constantExtField p X.F a) =>
    W.comap (IntermediateField.inclusion (constantExtField_le p X.F a)).toRingHom
  have hsub : {v | v ∈ X.S ∧ v ≠ ⊤} ⊆ f '' {v | v ∈ (constantExtCurve p X a).S ∧ v ≠ ⊤} := by
    rintro v ⟨hv, hvt⟩
    obtain ⟨W, hW⟩ := ValuationExtensionAbove.exists_valuationSubring_comap_eq₁₄ (IntermediateField.inclusion (constantExtField_le p X.F a)).toRingHom v
    refine ⟨W, ⟨?_, ?_⟩, hW⟩
    · show f W ∈ X.S
      rw [show f W = v from hW]; exact hv
    · rintro rfl
      apply hvt
      rw [← hW]
      ext x
      exact ⟨fun _ => ValuationSubring.mem_top _, fun _ => ValuationSubring.mem_top _⟩
  exact h3.trans ((Set.encard_le_encard hsub).trans (Set.encard_image_le _ _))

end AffineCurveCorrespondences
end G
end PadicSections
