import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedArtinSchreier.AbstractData
import Gln.AnabelianGeometry.Foundations.LFunctions.UnitRootZeta.Main
import Gln.AnabelianGeometry.Foundations.LFunctions.PermutationZeta.DeterminantFormula
import Gln.AnabelianGeometry.Foundations.LFunctions.OrbitEulerProducts.FrobeniusPermutation
import Gln.AnabelianGeometry.Foundations.Families.CurveModels.ResidueValues
import Gln.AnabelianGeometry.Foundations.Curves.Curves.ReductionOfPlaces.CommonPoleBound

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open PadicSections.B

theorem place_push_eq_fixed_iff {k N : Type} [Field k] [Field N] [Algebra k N] (s : ConstantPreservingAut₃ k N) (x0 : HPlace k N)
    (hx0 : HPlace.push s x0 = x0) (P : HPlace k N) : HPlace.push s P = x0 ↔ P = x0 := by
  constructor
  · intro h
    have h1 := HPlace.inv_push s P
    have h2 := HPlace.inv_push s x0
    rw [h] at h1; rw [hx0] at h2
    rw [← h1, h2]
  · intro h; rw [h, hx0]

theorem zeta_off_place_eq_prod_stableRank {p : ℕ} {k N : Type} [Field k] [Field N] [Algebra k N] {g d : ℕ} {s : ConstantPreservingAut₃ k N}
    {P : Polynomial ℤ} {x0 : HPlace k N} (hD : FrobeniusDataWithDegreeOnePlace p k N g d s P x0)
    (T : DualCohomologyQuotient k ({x0} : Set (HPlace k N)) (placeMultipleDivisor x0 1) →+ DualCohomologyQuotient k ({x0} : Set (HPlace k N)) (placeMultipleDivisor x0 1))
    (hT : IsFrobeniusPowerOperator {x0} (placeMultipleDivisor x0 1) p 1 T) :
    ∃ α : Multiset kˣ, Multiset.card α = stableRank k T ∧
      HR.weightedOrbitZeta (placeFrobeniusPerm s) (fun P => if P = x0 then (0 : k) else 1) =
        (α.map fun a => (1 - PowerSeries.C (a : k) * PowerSeries.X : PowerSeries k)).prod := by
  obtain ⟨hp, hk, hch, -, hF, -, hd, hσ, -, -, -, hW, hx0, hdeg1⟩ := hD
  have hpush := place_push_eq_fixed_iff s x0 hx0
  have hS01 : ∀ V, (placeMultipleDivisor x0 1 : HDiv k N) V = 0 ∨ (placeMultipleDivisor x0 1 : HDiv k N) V = 1 := fun V => by
    unfold placeMultipleDivisor; rw [Finsupp.single_apply]; split_ifs <;> simp
  have hSs : ∀ V, (placeMultipleDivisor x0 1 : HDiv k N) (HPlace.push s V) = (placeMultipleDivisor x0 1 : HDiv k N) V := fun V => by
    unfold placeMultipleDivisor; rw [Finsupp.single_apply, Finsupp.single_apply]
    by_cases h : V = x0
    · subst h; simp [hx0]
    · rw [if_neg (fun e => h ((hpush V).1 e.symm)), if_neg (fun e => h e.symm)]
  have hdeg : 0 < (placeMultipleDivisor x0 1 : HDiv k N).deg := by
    unfold placeMultipleDivisor HDiv.deg; rw [Finsupp.sum_single_index (by simp), hdeg1]; norm_num
  have hH : (1 : N) ∈ LSp (((p ^ 1 - 1 : ℕ) : ℤ) • (placeMultipleDivisor x0 1 : HDiv k N) - placeMultipleDivisor x0 1) := by
    apply PadicSections.K.RPlaceX_one_mem
    intro W
    unfold placeMultipleDivisor
    simp only [Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply, Finsupp.single_apply,
      smul_eq_mul]
    have h2 : (2 : ℤ) ≤ ((p ^ 1 - 1 : ℕ) : ℤ) + 1 := by
      have := hp.two_le; rw [pow_one]; omega
    split_ifs <;> omega
  have hσ' : ∀ c : k, s.σ (algebraMap k N c) = algebraMap k N (c ^ (p ^ (1 * d))) := by
    rw [one_mul]; exact hσ
  have hfix : ∀ r : ℕ, 1 ≤ r → {P : HPlace k N | (HPlace.push s)^[r] P = P}.Finite :=
    fun r hr => (hW r hr).1
  have hT' : IsFrobeniusPowerOperator {x0} (placeMultipleDivisor x0 1) (p ^ 1) 1 T := by rw [pow_one]; exact hT
  obtain ⟨⟨α, hcard, -, hz⟩, -⟩ := zetaProductOverUnits_holds k N p 1 d hp hch le_rfl hd hF s hσ' hfix {x0}
    (Set.finite_singleton x0) (Set.singleton_nonempty x0)
    (fun P => by simp only [Set.mem_singleton_iff]; exact hpush P)
    (placeMultipleDivisor x0 1) (placeMultipleDivisor x0 1) hS01 (by unfold placeMultipleDivisor; simp) (fun V h => h) hSs hSs hdeg 1 hH (map_one _)
    T _ hT' rfl
  refine ⟨α, hcard, ?_⟩
  have h1 := hz 1 s le_rfl (pow_one _)
  rw [one_pow] at h1
  simp only [pow_one] at h1
  rw [zetaEqWeightZeta_holds k N hF s (placeFrobeniusPerm s) (fun _ => rfl) (placeMultipleDivisor x0 1) 1] at h1
  have hw : (fun P => if (placeMultipleDivisor x0 1 : HDiv k N) P = 0 then grdVal P (1 : N) else 0) =
      (fun P => if P = x0 then (0 : k) else 1) := by
    funext P
    by_cases h : P = x0
    · subst h; simp [placeMultipleDivisor]
    · have hS : (placeMultipleDivisor x0 1 : HDiv k N) P = 0 := by
        unfold placeMultipleDivisor; rw [Finsupp.single_apply, if_neg (Ne.symm h)]
      rw [if_pos hS, if_neg h]
      exact HR.valuationSubringRestrict_grdVal P (a := 1) (by simp)
  rw [hw] at h1
  rw [h1]

end FunctionFieldLFunctionRoots
end G
end PadicSections
