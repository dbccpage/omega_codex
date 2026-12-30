import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.FundamentalIdentity.Statement
import Gln.AnabelianGeometry.Foundations.Valuations.FundamentalIdentity.SinglePole
import Gln.AnabelianGeometry.Foundations.Valuations.FundamentalIdentity.DivisorPullback
import Gln.AnabelianGeometry.Foundations.Curves.FunctionDegree.PoleDivisorDegree
import Gln.AnabelianGeometry.Foundations.Curves.KummerHurwitz.DivisorDegree
import Gln.AnabelianGeometry.Foundations.Curves.ReductionLifting.UnramifiedTransitive
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.GaussRing.FiniteExtensionFunctionField

noncomputable section

namespace PadicSections
namespace G
namespace FundamentalIdentityDegree

open B V PlaceRestriction₂ RamificationValuationTransfer PlacesOverAndOff

theorem deg_sum {k F : Type} [Field k] [Field F] [Algebra k F] (hdeg : ∀ V : HPlace k F, V.deg = 1)
    (S : Finset (HPlace k F)) (c : HPlace k F → ℤ) :
    HDiv.deg (∑ W ∈ S, Finsupp.single W (c W)) = ∑ W ∈ S, c W := by
  unfold HDiv.deg
  rw [← Finsupp.sum_finsetSum_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  refine Finset.sum_congr rfl fun W _ => ?_
  rw [Finsupp.sum_single_index (zero_mul _), hdeg W, Nat.cast_one, mul_one]

end FundamentalIdentityDegree

open B V PlaceRestriction₂ RamificationValuationTransfer PlacesOverAndOff

theorem fundamentalIdentityRamification_holds : FundamentalIdentityRamification := by
  intro k F E _ _ _ _ _ _ _ _ hF hfin hsep
  classical
  have := hfin
  have hE : IsFunField k E := PadicSections.V.isFunField_of_finiteDimensional₇ hF
  refine ⟨hE, fun P => ?_⟩
  obtain ⟨⟨gF, hgF⟩, hunifF, -, -, -, hdegF, -⟩ := PadicSections.V.CBaseT_base k F hF
  obtain ⟨⟨gE, hgE⟩, hunifE, hdivE, -, -, hdegE, -⟩ := PadicSections.V.CBaseT_base k E hE
  obtain ⟨u, D, m, hu0, hD, hm, hDP, hoff⟩ := FundamentalIdentityPole.pole k F hF P
  have huE : algebraMap F E u ≠ 0 := (map_ne_zero _).2 hu0
  obtain ⟨DE, hDE⟩ := hdivE _ huE
  have hram : ∀ W : HPlace k E, PlaceLiesOver₅ W P → ∃ e : ℕ, 0 < e ∧ LiesOverWithRamificationIndex W P e :=
    fun W h => ram hunifF hunifE hdivE W P h
  let e : HPlace k E → ℕ := fun W => if h : PlaceLiesOver₅ W P then (hram W h).choose else 0
  have he : ∀ W (h : PlaceLiesOver₅ W P), 0 < e W ∧ LiesOverWithRamificationIndex W P (e W) := by
    intro W h; simp only [e, dif_pos h]; exact (hram W h).choose_spec
  have hval : ∀ W (h : PlaceLiesOver₅ W P), DE W = -((m * e W : ℕ) : ℤ) := fun W h =>
    over_P hunifF hunifE hD hDP hDE W (e W) (he W h).2
  let S : Finset (HPlace k E) := DE.support.filter (fun W => PlaceLiesOver₅ W P)
  have hS : ∀ W, W ∈ S ↔ PlaceLiesOver₅ W P := by
    intro W
    simp only [S, Finset.mem_filter]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    rw [Finsupp.mem_support_iff, hval W h]
    have := Nat.mul_pos hm (he W h).1
    omega
  refine ⟨S, e, hS, fun W hW => he W ((hS W).1 hW), ?_⟩
  have hpE : UltralimitFunctionField.poleDiv DE = ∑ W ∈ S, Finsupp.single W (((m * e W : ℕ) : ℤ)) := by
    ext W
    simp only [UltralimitFunctionField.poleDiv, Finsupp.mapRange_apply, Finsupp.finsetSum_apply, Finsupp.single_apply]
    rw [Finset.sum_ite_eq']
    by_cases h : PlaceLiesOver₅ W P
    · rw [if_pos ((hS W).2 h), hval W h]; omega
    · rw [if_neg (fun h' => h ((hS W).1 h'))]
      have := off_P hunifF hunifE hD hoff hDE W h
      omega
  have hpF : UltralimitFunctionField.poleDiv D = Finsupp.single P (m : ℤ) := by
    ext V
    simp only [UltralimitFunctionField.poleDiv, Finsupp.mapRange_apply, Finsupp.single_apply]
    by_cases h : P = V
    · subst h; rw [if_pos rfl, hDP]; omega
    · rw [if_neg h]; have := hoff V (Ne.symm h); omega
  have hdF : HDiv.deg (Finsupp.single P (m : ℤ)) = m := by
    have := FundamentalIdentityDegree.deg_sum hdegF {P} (fun _ => (m : ℤ))
    simpa using this
  have hdE : HDiv.deg (∑ W ∈ S, Finsupp.single W (((m * e W : ℕ) : ℤ))) =
      ((m * ∑ W ∈ S, e W : ℕ) : ℤ) := by
    rw [FundamentalIdentityDegree.deg_sum hdegE, Finset.mul_sum]; push_cast; rfl
  obtain ⟨W0, hW0⟩ := exists_place_comap_eq₅ (K := k) (F' := E) P
  have hpos : 1 ≤ m * ∑ W ∈ S, e W := by
    have h0 : PlaceLiesOver₅ W0 P := hW0
    have h1 : e W0 ≤ ∑ W ∈ S, e W :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) ((hS W0).2 h0)
    have := Nat.mul_le_mul_left m h1
    have := Nat.mul_pos hm (he W0 h0).1
    omega
  have h1 := UltralimitFunctionField.fdeg_eq_deg_poleDivisor k F (gF : ℤ) inferInstance hF hgF u (Finsupp.single P (m : ℤ)) hu0
    ⟨D, hD, hpF.symm⟩ (by rw [hdF]; exact_mod_cast hm)
  have h2 := UltralimitFunctionField.fdeg_eq_deg_poleDivisor k E (gE : ℤ) inferInstance hE hgE (algebraMap F E u) _ huE
    ⟨DE, hDE, hpE.symm⟩ (by rw [hdE]; exact_mod_cast hpos)
  have h3 := functionDegree_algebraMap_eq_finrank_mul (k := k) (F := F) (E := E) u
  unfold FunctionFieldElementDegree at h3
  rw [hdF] at h1
  rw [hdE] at h2
  have h1' : Module.finrank (IntermediateField.adjoin k ({u} : Set F)) F = m := by exact_mod_cast h1
  have h2' : Module.finrank (IntermediateField.adjoin k ({algebraMap F E u} : Set E)) E =
      m * ∑ W ∈ S, e W := by exact_mod_cast h2
  rw [h1', h2', mul_comm (Module.finrank F E)] at h3
  exact Nat.eq_of_mul_eq_mul_left hm h3

end G
end PadicSections
