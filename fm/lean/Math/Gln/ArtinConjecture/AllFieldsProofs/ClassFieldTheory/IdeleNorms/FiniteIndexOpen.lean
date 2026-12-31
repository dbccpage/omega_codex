import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.IdeleNorms.FiniteIndexOpenStatement
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Topology.Algebra.OpenSubgroup

set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology

namespace ArtinAllFieldsLemmas.FiniteIndexSubgroupOpen

lemma pow_image_mem_nhds {F : Type} [NontriviallyNormedField F] [CompleteSpace F] {n : ℕ}
    (hn : (n : F) ≠ 0) {s : Set F} (hs : s ∈ 𝓝 (1 : F)) : (fun x : F => x ^ n) '' s ∈ 𝓝 (1 : F) := by
  have h1 : HasStrictDerivAt (fun x : F => x ^ n) ((n : F) * (1 : F) ^ (n - 1)) 1 := hasStrictDerivAt_pow n 1
  have h2 := h1.map_nhds_eq (by simpa using hn)
  simp only [one_pow] at h2
  rw [← h2]
  exact image_mem_map hs

lemma isOpen_of_index {F : Type} [NontriviallyNormedField F] [CompleteSpace F] [CharZero F]
    (H : Subgroup Fˣ) [H.FiniteIndex] : IsOpen (H : Set Fˣ) := by
  have hn : (H.index : F) ≠ 0 := Nat.cast_ne_zero.2 Subgroup.FiniteIndex.index_ne_zero
  refine H.isOpen_of_mem_nhds (g := 1) ?_
  have h := pow_image_mem_nhds hn (eventually_ne_nhds (one_ne_zero : (1 : F) ≠ 0))
  have h' : Units.val ⁻¹' ((fun x : F => x ^ H.index) '' {x : F | x ≠ 0}) ∈ 𝓝 (1 : Fˣ) :=
    Units.continuous_val.continuousAt (by simpa using h)
  refine Filter.mem_of_superset h' ?_
  rintro u ⟨x, hx, hxu⟩
  have : u = Units.mk0 x hx ^ H.index := by ext; simpa using hxu.symm
  rw [this]
  exact H.pow_index_mem _

end ArtinAllFieldsLemmas.FiniteIndexSubgroupOpen

namespace ArtinAllFieldsProofs.Z.B

theorem headFinIndexOpen_holds : ArtinAllFieldsProofs.Z.B.HeadFinIndexOpen := by
  unfold ArtinAllFieldsProofs.Z.B.HeadFinIndexOpen
  intro K _ _ w H hH
  let _ : NontriviallyNormedField (w.adicCompletion K) := Valued.toNontriviallyNormedField _ _
  have : CharZero (w.adicCompletion K) :=
    charZero_of_injective_algebraMap (algebraMap K (w.adicCompletion K)).injective
  exact ArtinAllFieldsLemmas.FiniteIndexSubgroupOpen.isOpen_of_index H

end ArtinAllFieldsProofs.Z.B
