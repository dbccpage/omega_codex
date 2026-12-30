import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldDegree.SubgroupStatement
import Gln.AnabelianGeometry.Foundations.FieldTheory.FiniteConstants.Main
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldDegree.ProfiniteFrobenius

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem exists_finset_subfield_closure_ge {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]
    (hT : (⊤ : IntermediateField ka K).FG) (M : IntermediateField K (HE.Cl K))
    [FiniteDimensional K M] :
    ∃ s : Finset (HE.Cl K), ∀ x ∈ M, x ∈ Subfield.closure (s : Set (HE.Cl K)) := by
  classical
  obtain ⟨t, ht⟩ := hT
  haveI := Fintype.ofFinite ka
  let b := Module.finBasis K M
  let s : Finset (HE.Cl K) :=
    (Finset.univ.image fun a : ka => algebraMap K (HE.Cl K) (algebraMap ka K a)) ∪
      t.image (algebraMap K (HE.Cl K)) ∪ Finset.univ.image (fun i => (b i : HE.Cl K))
  have hK : ∀ k : K, algebraMap K (HE.Cl K) k ∈ Subfield.closure (s : Set (HE.Cl K)) := by
    intro k
    have hk : k ∈ IntermediateField.adjoin ka (t : Set K) := by rw [ht]; trivial
    induction hk using IntermediateField.adjoin_induction with
    | mem x hx => exact Subfield.subset_closure (by simp only [s, Finset.coe_union, Finset.coe_image]; exact Or.inl (Or.inr ⟨x, hx, rfl⟩))
    | algebraMap x => exact Subfield.subset_closure (by simp [s])
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | inv x _ hx => rw [map_inv₀]; exact inv_mem hx
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  refine ⟨s, fun x hx => ?_⟩
  have hsum := b.sum_repr ⟨x, hx⟩
  have hx' : x = ∑ i, algebraMap K (HE.Cl K) (b.repr ⟨x, hx⟩ i) * (b i : HE.Cl K) := by
    have h2 := congrArg (fun y : M => (y : HE.Cl K)) hsum
    simp only [IntermediateField.coe_sum, Algebra.smul_def] at h2
    exact h2.symm
  rw [hx']
  exact sum_mem fun i _ => mul_mem (hK _) (Subfield.subset_closure (by simp [s]))

theorem constantsAreFrobeniusRoots_holds : ConstantsAreFrobeniusRoots := by
  intro p _ ka K _ _ _ _ _ hFF M hM
  classical
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  haveI : CharP (HE.Cl K) p :=
    charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p
  obtain ⟨s, hs⟩ := exists_finset_subfield_closure_ge hFF.1 M
  have hfin := ConjugationAuxiliaryProofs.algebraicConstantsFinite_holds p (HE.Cl K) s
  let S : Subfield (HE.Cl K) := M.toSubfield ⊓ ProfiniteFrobeniusOnConstants.kF p
  have hmemS : ∀ x : HE.Cl K, x ∈ S ↔ x ∈ M ∧ x ∈ HE.kSet (K := K) p := fun x => Iff.rfl
  have hSfin : (S : Set (HE.Cl K)).Finite :=
    hfin.subset fun x hx => ⟨hs x ((hmemS x).mp hx).1, ((hmemS x).mp hx).2⟩
  haveI : Finite S := hSfin.to_subtype
  letI : Fintype S := Fintype.ofFinite S
  obtain ⟨n, hp, hcard⟩ := FiniteField.card S p
  have hpow : ∀ y : S, (y : HE.Cl K) ^ (p ^ (n : ℕ)) = y := by
    intro y
    have h := FiniteField.pow_card y
    rw [hcard] at h
    exact congrArg Subtype.val h
  refine ⟨n, n.pos, fun c => ⟨fun hc => hpow ⟨c, (hmemS c).mpr hc⟩, fun hc => ?_⟩⟩
  let P : (HE.Cl K)[X] := X ^ (p ^ (n : ℕ)) - X
  have hP0 : P ≠ 0 := FiniteField.X_pow_card_pow_sub_X_ne_zero (HE.Cl K) n.ne_zero hp.one_lt
  let R := P.roots.toFinset
  let T : Finset (HE.Cl K) := Finset.univ.map (Function.Embedding.subtype (· ∈ S))
  have hroot : ∀ x : HE.Cl K, x ^ (p ^ (n : ℕ)) = x → x ∈ R := by
    intro x hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0]
    simp [P, hx]
  have hTR : T ⊆ R := by
    intro x hx
    obtain ⟨y, -, rfl⟩ := Finset.mem_map.mp hx
    exact hroot _ (hpow y)
  have hcardT : T.card = p ^ (n : ℕ) := by
    rw [Finset.card_map, Finset.card_univ, hcard]
  have hRle : R.card ≤ p ^ (n : ℕ) := by
    refine (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans ?_)
    rw [FiniteField.X_pow_card_pow_sub_X_natDegree_eq (HE.Cl K) n.ne_zero hp.one_lt]
  have hTeq : T = R := Finset.eq_of_subset_of_card_le hTR (by omega)
  have hcR := hroot c hc
  rw [← hTeq] at hcR
  obtain ⟨y, -, rfl⟩ := Finset.mem_map.mp hcR
  exact (hmemS _).mp y.2

end G
end PadicSections

end
