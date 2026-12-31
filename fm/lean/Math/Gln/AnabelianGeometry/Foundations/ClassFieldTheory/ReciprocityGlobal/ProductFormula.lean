import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityGlobal.PlacesAbove
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityGlobal.PermutationProduct
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityGlobal.Reduction
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityGlobal.Units
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.Reciprocity.FinitePlacesAbove
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityTame.RadicandOrderDivisibility

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open HE

theorem kummerFrobenius_perm {p : ℕ} (hp : p.Prime) {ka K : Type} [Field ka] [Finite ka] [CharP ka p]
    [Field K] [Algebra ka K] (hK : B.IsFunField ka K) (M : Finset (B.HPlace ka K))
    (et : GK K →* (Cl K)ˣ)
    (hin : ∀ w : ValuationSubring (Cl K), w ≠ ⊤ → (∀ x ∈ M, below w ≠ x.1) → ∀ i, InertAt i w → et i = 1)
    {n : ℕ} (hn : 0 < n) (hpn : ¬ p ∣ n) (y : Cl K)
    (hyg : ∀ g ∈ GeometricGroupOfSubfield (constantExtensionSubfield p K), g y = (et g : Cl K) * y)
    (ph : GK K) (hph : ∀ c ∈ kSet (K := K) p, ph c = c ^ Nat.card ka)
    (hh : constantExtensionSubfield p K) (hh0 : hh ≠ 0) (hyh : y ^ n = (hh : Cl K))
    {H U : (letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K); B.HDiv (ClosureConstantField (K := K) p) (constantExtensionSubfield p K))}
    (hH : letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K); B.IsDivOf (ClosureConstantField (K := K) p) (constantExtensionSubfield p K) hh H)
    (hrel : letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K)
      (n : ℤ) • U + (Nat.card ka : ℤ) • H = B.HDiv.push (constantExtAut ph) H)
    (x : B.HPlace ka K) (hxM : x ∉ M)
    (T : Finset (letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K); B.HPlace (ClosureConstantField (K := K) p) (constantExtensionSubfield p K)))
    (hT : ∀ P, P ∈ T ↔ constantExtensionPlaceOver x P.1) (a : K)
    (c : (letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K); B.HPlace (ClosureConstantField (K := K) p) (constantExtensionSubfield p K)) → ClosureConstantField (K := K) p)
    (hcT : ∀ P ∈ T, (letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K);
      PadicSections.V.IsValueAtPlace P (⟨algebraMap K (Cl K) a, constantExtensionSubfield_K a⟩ : constantExtensionSubfield p K) (c P)) ∧ c P ≠ 0) :
    ∏ P ∈ T, c P ^ U P = 1 := by
  letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K)
  obtain ⟨-, hF⟩ := isFunField_constantExtension₂ (ka := ka) hp hK
  set φ := constantExtAut (p := p) ph with hφ
  have hOI : ∀ Q, constantExtensionPlaceOver x (B.HPlace.push φ Q).1 ↔ constantExtensionPlaceOver x Q.1 := fun Q =>
    constantExtensionPlaceOver_galois_iff ph x Q
  have hπT : ∀ P ∈ T, B.HPlace.push φ P ∈ T := fun P hP => (hT _).2 ((hOI P).2 ((hT P).1 hP))
  have hπiT : ∀ P ∈ T, B.HPlace.push φ.inv P ∈ T := fun P hP => by
    refine (hT _).2 ((hOI _).1 ?_)
    rw [B.HPlace.push_inv]; exact (hT P).1 hP
  have hdvd : ∀ Q, constantExtensionPlaceOver x Q.1 → (n : ℤ) ∣ H Q := fun Q hQ => by
    obtain ⟨t, ht⟩ := PadicSections.Y.exists_isUnif_of_isFunField₆ hF Q
    exact dvd_order_radicand hp hK M et hin hn hpn y hyg hh hh0 hyh x hxM Q hQ ht (H Q) (hH Q t ht)
  refine prod_zpow_eq_one_of_perm_pow T (B.HPlace.push φ) (B.HPlace.push φ.inv) hπT hπiT
    (fun P _ => B.HPlace.push_inv φ P) (fun P _ => B.HPlace.inv_push φ P) (Nat.card ka) c
    (fun P hP => (hcT P hP).2) (fun P hP => ?_) U (fun P => H P / n) (fun P hP => ?_)
  · have hv := constantExtAutDivisor_val ph a P (c P) (hcT P hP).1
    have e1 := place_value_unique₅ _ (hcT _ (hπT P hP)).1 hv
    rw [e1]
    apply Subtype.ext
    rw [SubmonoidClass.coe_pow]
    exact constantExtAutDivisor_frob hp ph hph _ (c P).2
  · have e := congrArg (fun D => D P) hrel
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at e
    have e2 := B.HDiv.push_apply φ H (B.HPlace.push φ.inv P)
    rw [B.HPlace.push_inv] at e2
    rw [e2] at e
    exact eq_ediv_sub_mul_ediv_of_mul_add_mul_eq (by exact_mod_cast hn.ne') e (hdvd P ((hT P).1 hP))
      (hdvd _ ((hT _).1 (hπiT P hP)))

theorem frobeniusQuotientDivisorValueOne_holds : FrobeniusQuotientDivisorValueOne := by
  intro p hp ka K _ _ _ _ _ hK M et hin n hn hpn het ph hph y hy hyn hyg u hu a D ha hD haM hyD
  letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K)
  intro U hU
  obtain ⟨hAC, hF⟩ := isFunField_constantExtension₂ (ka := ka) hp hK
  haveI := hAC
  let hh : constantExtensionSubfield p K := ⟨y ^ n, hyn⟩
  have hh0 : hh ≠ 0 := fun h0 => pow_ne_zero n hy (congrArg Subtype.val h0)
  obtain ⟨H, hH⟩ := PadicSections.K.exists_isDivOf_of_ne_zero₃ hF hh0
  have hrel := divisor_relation_of_frobenius_quotient hp hK ph y u hh hu rfl hU hH
  have hbx : ∀ P : B.HPlace (ClosureConstantField (K := K) p) (constantExtensionSubfield p K), ∃ x : B.HPlace ka K, constantExtensionPlaceOver x P.1 :=
    fun P => constantExtDivisor_over (ka := ka) P
  let bx := fun P => (hbx P).choose
  have hbxs : ∀ P, constantExtensionPlaceOver (bx P) P.1 := fun P => (hbx P).choose_spec
  have huniq : ∀ {x x' : B.HPlace ka K} {P : B.HPlace (ClosureConstantField (K := K) p) (constantExtensionSubfield p K)},
      constantExtensionPlaceOver x P.1 → constantExtensionPlaceOver x' P.1 → x = x' :=
    fun h h' => Subtype.ext (by ext b; exact (h b).symm.trans (h' b))
  let A : constantExtensionSubfield p K := ⟨algebraMap K (Cl K) a, constantExtensionSubfield_K a⟩
  let c' : B.HPlace (ClosureConstantField (K := K) p) (constantExtensionSubfield p K) → ClosureConstantField (K := K) p := fun P =>
    if hc : ∃ c, PadicSections.V.IsValueAtPlace P A c ∧ c ≠ 0 then hc.choose else 1
  have hc' : ∀ P, (∃ c, PadicSections.V.IsValueAtPlace P A c ∧ c ≠ 0) →
      PadicSections.V.IsValueAtPlace P A (c' P) ∧ c' P ≠ 0 := by
    intro P hc
    simp only [c', dif_pos hc]
    exact hc.choose_spec
  have hxa : ∀ x : B.HPlace ka K, x ∉ D.support → x.1.valuation a = 1 := by
    intro x hx
    obtain ⟨t, ht⟩ := PadicSections.Y.exists_isUnif_of_isFunField₆ hK x
    rw [hD x t ht, Finsupp.notMem_support_iff.1 hx, zpow_zero]
  have hPa : ∀ P, bx P ∉ D.support → PadicSections.V.IsValueAtPlace P A (c' P) ∧ c' P ≠ 0 := fun P hP =>
    hc' P (exists_value_ne_zero_of_valuation_eq_one hF P (valuation_constantExtension_eq_one_of_placeOver (hbxs P) (hxa _ hP)))
  have hsD : ∀ P ∈ U.support, bx P ∉ D.support := by
    intro P hPU hx
    apply Finsupp.mem_support_iff.1 hPU
    apply divisor_apply_eq_zero_of_valuation_eq_one₃ hF hU
    exact frobeniusQuotientIsUnit_holds p hp ka K hK ph hph y hy u hu (bx P)
      (fun w hw hwx => hyD w hw ⟨bx P, hx, hwx⟩) P (hbxs P)
  refine ⟨c', fun P hP => hPa P (hsD P hP), ?_⟩
  have hFO := fun x => constantExtensionPlacesOverFinite_holds p hp ka K hK x
  let Tf := fun x => (hFO x).choose
  have hTf : ∀ x P, P ∈ Tf x ↔ constantExtensionPlaceOver x P.1 := fun x => (hFO x).choose_spec
  have hsub : U.support ⊆ (U.support.image bx).biUnion Tf := by
    intro P hP
    exact Finset.mem_biUnion.2 ⟨bx P, Finset.mem_image_of_mem _ hP, (hTf _ P).2 (hbxs P)⟩
  have hpw : ((U.support.image bx : Finset (B.HPlace ka K)) : Set (B.HPlace ka K)).PairwiseDisjoint Tf := by
    intro x _ x' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro P h1 h2
    exact hne (huniq ((hTf x P).1 h1) ((hTf x' P).1 h2))
  show (1 : ClosureConstantField (K := K) p) = U.prod fun P m => c' P ^ m
  rw [Finsupp.prod, Finset.prod_subset hsub
    (fun P _ hP => by rw [Finsupp.notMem_support_iff.1 hP, zpow_zero]), Finset.prod_biUnion hpw]
  symm
  apply Finset.prod_eq_one
  intro x hxX
  obtain ⟨P0, hP0, rfl⟩ := Finset.mem_image.1 hxX
  have hxD := hsD P0 hP0
  have hcT : ∀ P ∈ Tf (bx P0), PadicSections.V.IsValueAtPlace P A (c' P) ∧ c' P ≠ 0 := fun P hP => by
    have := huniq ((hTf (bx P0) P).1 hP) (hbxs P)
    exact hPa P (by rw [← this]; exact hxD)
  by_cases hxM : bx P0 ∈ M
  · apply Finset.prod_eq_one
    intro P hP
    have h1 := placesAbove_reciprocity_one_aux P ((hTf (bx P0) P).1 hP) (haM (bx P0) hxM)
    have h2 := place_value_unique₅ P (hcT P hP).1 h1
    rw [h2, one_zpow]
  · exact kummerFrobenius_perm hp hK M et hin hn hpn y hyg ph hph hh hh0 rfl hH hrel (bx P0) hxM
      (Tf (bx P0)) (hTf (bx P0)) a c' hcT

end FunctionFieldLFunctionRoots
end G
end PadicSections
