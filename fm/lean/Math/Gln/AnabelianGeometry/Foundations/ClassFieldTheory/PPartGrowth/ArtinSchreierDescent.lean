import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.PPartGrowth.PlaceOverSubfield
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.LargeConstantExtension.FiniteLevels
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.Reciprocity.FinitePlacesAbove
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.PPartDescent.FrobeniusPowerStatement

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open Polynomial

theorem cFGDesc_holds : UnramifiedClassesDescend := by
  intro p hp ka K _ _ _ _ _ hK V hVf hVu
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have : CharP (HE.Cl K) p := charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p
  letI := SubfieldInclusionAlgebra (constantExtensionSubfield_k p K)
  have hm : ∀ z : HE.Cl K, z ∈ constantExtensionSubfield p K → ∃ m : ℕ, 0 < m ∧ ∀ f : ℕ, 0 < f → m ∣ f →
      ∀ K1 : IntermediateField K (HE.Cl K), IsConstantExtensionOfDegree ka K1 f → z ∈ K1 := by
    intro z hz
    have hz' : z ∈ ConstantFieldCompositum₃ ka K := by
      rw [← IntermediateField.mem_toSubfield, constantExtensionPlacesOverFinite_L (ka := ka) (K := K) hp]; exact hz
    exact exists_forall_mem_constantExtension_of_dvd p hp ka K z hz'
  choose! m hm0 hmK using hm
  let bad : HE.Cl K → Set (B.HPlace ka K) := fun y =>
    ⋃ i : Fin ((minpoly K y).natDegree + 1), {v | (minpoly K y).coeff i ∉ v.1}
  have hbad : ∀ y, (bad y).Finite := fun y => Set.finite_iUnion (fun _ => finite_places_not_mem₄ hK _)
  have hbad' : ∀ y (v : B.HPlace ka K), v ∉ bad y → ∀ n, (minpoly K y).coeff n ∈ v.1 := by
    intro y v hv n
    by_cases hn : n ≤ (minpoly K y).natDegree
    · by_contra h
      exact hv (Set.mem_iUnion.mpr ⟨⟨n, Nat.lt_succ_of_le hn⟩, h⟩)
    · rw [coeff_eq_zero_of_natDegree_lt (not_le.mp hn)]; exact v.1.zero_mem
  choose T hTm using fun v : B.HPlace ka K => constantExtensionPlacesOverFinite_holds p hp ka K hK v
  have hw : ∀ (a : constantExtensionSubfield p K) (P : B.HPlace (ClosureConstantField (K := K) p) (constantExtensionSubfield p K)),
      ∃ b : constantExtensionSubfield p K, a ∈ V → a - (b ^ p - b) ∈ P.1 := by
    intro a P
    by_cases ha : a ∈ V
    · obtain ⟨b, hb⟩ := hVu a ha P
      exact ⟨b, fun _ => hb⟩
    · exact ⟨0, fun h => absurd h ha⟩
  choose bb hbb using hw
  set Zs : Set (HE.Cl K) := (fun a : constantExtensionSubfield p K => (a : HE.Cl K)) '' (V : Set (constantExtensionSubfield p K)) ∪
    ⋃ a ∈ (V : Set (constantExtensionSubfield p K)), ⋃ v ∈ bad (a : HE.Cl K),
      (fun P => ((bb a P : constantExtensionSubfield p K) : HE.Cl K)) '' (T v : Set _) with hZs
  have hZf : Zs.Finite := (hVf.image _).union
    (hVf.biUnion fun a _ => (hbad _).biUnion fun v _ => (T v).finite_toSet.image _)
  have hZN : ∀ z ∈ Zs, z ∈ constantExtensionSubfield p K := by
    rintro z (⟨a, -, rfl⟩ | hz)
    · exact a.2
    · simp only [Set.mem_iUnion, Set.mem_image] at hz
      obtain ⟨a, -, v, -, P, -, rfl⟩ := hz
      exact (bb a P).2
  refine ⟨∏ z ∈ hZf.toFinset, m z,
    Finset.prod_pos fun z hz => hm0 z (hZN z (hZf.mem_toFinset.1 hz)), ?_⟩
  intro f hf K1 hCE hfd hKN
  have hin : ∀ z ∈ Zs, z ∈ K1 := fun z hz => hmK z (hZN z hz) f hCE.1
    ((Finset.dvd_prod_of_mem m (hZf.mem_toFinset.2 hz)).trans hf) K1 hCE
  intro a ha
  have haZ : (a : HE.Cl K) ∈ Zs := Or.inl ⟨a, ha, rfl⟩
  refine ⟨hin _ haZ, ?_⟩
  intro ka1 _ _ _ _ hK1 x
  set a1 : K1 := ⟨(a : HE.Cl K), hin _ haZ⟩ with ha1
  by_cases hax : a1 ∈ x.1
  · exact ⟨0, by simpa [zero_pow hp.ne_zero] using hax⟩
  let v : B.HPlace ka K := ⟨x.1.comap (algebraMap K K1), fun c => algebraMap_finiteField_mem_valuationSubring₃ hp _ c,
    comap_algebraMap_ne_top_of_finiteDimensional K1 x.1 x.2.2⟩
  have hvbad : v ∈ bad (a : HE.Cl K) := by
    by_contra hvn
    apply hax
    refine NonInertialElement.mem_of_minpoly (K := K) x.1 a1 (fun n => ?_)
    rw [IntermediateField.minpoly_eq a1]
    exact hbad' _ v hvn n
  obtain ⟨P, hP⟩ := exists_place_constantExtension_over_subfield hp K1 hKN x.1 x.2.2
  have hPover : constantExtensionPlaceOver v P.1 := fun b => by
    have h := hP (algebraMap K K1 b)
    exact h.symm
  have hPT : P ∈ T v := (hTm v P).2 hPover
  have hbZ : ((bb a P : constantExtensionSubfield p K) : HE.Cl K) ∈ Zs := by
    refine Or.inr ?_
    simp only [Set.mem_iUnion, Set.mem_image]
    exact ⟨a, ha, v, hvbad, P, hPT, rfl⟩
  refine ⟨⟨_, hin _ hbZ⟩, ?_⟩
  rw [hP]
  have h := hbb a P ha
  convert h using 1
  skip

end FunctionFieldLFunctionRoots
end G
end PadicSections
