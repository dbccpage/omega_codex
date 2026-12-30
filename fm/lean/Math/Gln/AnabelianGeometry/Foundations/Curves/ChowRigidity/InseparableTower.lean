import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ChowRigidity.Descent
import Gln.AnabelianGeometry.Foundations.Assembly.ThetaFunctions.Jacobian

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem adjoin_finset_mono {S T : Finset Ω} (h : S ⊆ T) :
    IntermediateField.adjoin K (S : Set Ω) ≤ IntermediateField.adjoin K (T : Set Ω) :=
  IntermediateField.adjoin.mono _ _ _ (Finset.coe_subset.2 h)

theorem coe_union_subset_intermediateField {L : IntermediateField K Ω} {S T : Finset Ω} (hS : (S : Set Ω) ⊆ L)
    (hT : (T : Set Ω) ⊆ L) : ((S ∪ T : Finset Ω) : Set Ω) ⊆ L := by
  rw [Finset.coe_union]; exact Set.union_subset hS hT

theorem exists_finset_mem_FL_adjoin (C : Cv K Ω) (L : IntermediateField K Ω) {f : C.F} (hf : f ∈ C.FunctionSubfieldOver L) :
    ∃ S : Finset Ω, (S : Set Ω) ⊆ L ∧ f ∈ C.FunctionSubfieldOver (IntermediateField.adjoin K (S : Set Ω)) := by
  unfold Cv.FunctionSubfieldOver at hf
  induction hf using Subfield.closure_induction with
  | mem x hx =>
    rcases hx with hx | ⟨a, ha, rfl⟩
    · exact ⟨∅, by simp, Subfield.subset_closure (Or.inl hx)⟩
    · refine ⟨{a}, by simpa using ha, Subfield.subset_closure (Or.inr ⟨a, ?_, rfl⟩)⟩
      exact IntermediateField.subset_adjoin K _ (by simp)
  | one => exact ⟨∅, by simp, one_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨S, hS, hxS⟩ := hx
    obtain ⟨T, hT, hyT⟩ := hy
    exact ⟨S ∪ T, coe_union_subset_intermediateField hS hT,
      add_mem (FL_mono₂ C (adjoin_finset_mono Finset.subset_union_left) hxS)
        (FL_mono₂ C (adjoin_finset_mono Finset.subset_union_right) hyT)⟩
  | neg x _ hx =>
    obtain ⟨S, hS, hxS⟩ := hx
    exact ⟨S, hS, neg_mem hxS⟩
  | inv x _ hx =>
    obtain ⟨S, hS, hxS⟩ := hx
    exact ⟨S, hS, inv_mem hxS⟩
  | mul x y _ _ hx hy =>
    obtain ⟨S, hS, hxS⟩ := hx
    obtain ⟨T, hT, hyT⟩ := hy
    exact ⟨S ∪ T, coe_union_subset_intermediateField hS hT,
      mul_mem (FL_mono₂ C (adjoin_finset_mono Finset.subset_union_left) hxS)
        (FL_mono₂ C (adjoin_finset_mono Finset.subset_union_right) hyT)⟩

theorem ptF_fin (C : Cv K Ω) (L : IntermediateField K Ω) (P : C.CurvePlace₂) {a : Ω}
    (ha : a ∈ C.ptF L P) :
    ∃ S : Finset Ω, (S : Set Ω) ⊆ L ∧ a ∈ C.ptF (IntermediateField.adjoin K (S : Set Ω)) P := by
  unfold Cv.ptF at ha
  induction ha using IntermediateField.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨f, hf, hfP, rfl⟩
    · refine ⟨{x}, by simpa using hx, IntermediateField.subset_adjoin K _ (Or.inl ?_)⟩
      exact IntermediateField.subset_adjoin K _ (by simp)
    · obtain ⟨S, hS, hfS⟩ := exists_finset_mem_FL_adjoin C L hf
      exact ⟨S, hS, IntermediateField.subset_adjoin K _ (Or.inr ⟨f, hfS, hfP, rfl⟩)⟩
  | algebraMap x => exact ⟨∅, by simp, IntermediateField.algebraMap_mem _ x⟩
  | add x y _ _ hx hy =>
    obtain ⟨S, hS, hxS⟩ := hx
    obtain ⟨T, hT, hyT⟩ := hy
    exact ⟨S ∪ T, coe_union_subset_intermediateField hS hT,
      add_mem (ptF_mono C P (adjoin_finset_mono Finset.subset_union_left) hxS)
        (ptF_mono C P (adjoin_finset_mono Finset.subset_union_right) hyT)⟩
  | inv x _ hx =>
    obtain ⟨S, hS, hxS⟩ := hx
    exact ⟨S, hS, inv_mem hxS⟩
  | mul x y _ _ hx hy =>
    obtain ⟨S, hS, hxS⟩ := hx
    obtain ⟨T, hT, hyT⟩ := hy
    exact ⟨S ∪ T, coe_union_subset_intermediateField hS hT,
      mul_mem (ptF_mono C P (adjoin_finset_mono Finset.subset_union_left) hxS)
        (ptF_mono C P (adjoin_finset_mono Finset.subset_union_right) hyT)⟩

end

theorem exists_pow_mem_bot_of_isSepClosed {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (hK : IsSepClosed K) {a : Ω} (ha : a ∈ k0 K k Ω) :
    ∃ e : ℕ, a ^ p ^ e ∈ (⊥ : IntermediateField K Ω) := by
  haveI : CharP K p := hU.1
  haveI : ExpChar K p := ExpChar.prime hp
  haveI : Algebra.IsAlgebraic K k := hU.2.1.isAlgebraic
  obtain ⟨c, rfl⟩ := (AlgHom.mem_fieldRange).1 ha
  obtain ⟨e, r, hr⟩ := IsPurelyInseparable.pow_mem K p c
  refine ⟨e, ?_⟩
  rw [← map_pow, ← hr]
  show (IsScalarTower.toAlgHom K k Ω) (algebraMap K k r) ∈ (⊥ : IntermediateField K Ω)
  rw [AlgHom.commutes]
  exact IntermediateField.algebraMap_mem _ r

theorem classOverInseparableTower_holds : ClassOverInseparableTower := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ C' hC' Δ' P hP hK X hGX hred
  obtain ⟨G, hG1, -, hG3⟩ := JacobianConstruction.ra p K k Ω hp hU C hC (C'.ptF (k0 K k Ω) P)
  have hfl : C.fl X ≤ C'.ptF (k0 K k Ω) P :=
    ((hG3 X hGX.2).1).2 ⟨0, zero_mem _, by rw [add_zero]; exact (hG1 X).2 hGX.1⟩
  obtain ⟨t, ht⟩ := (JacobianConstruction.j5 p K k Ω hp hU C hC ⊥ X X hGX.2 hGX.2).1
  have hfin : ∀ b ∈ t, ∃ S : Finset Ω, (S : Set Ω) ⊆ k0 K k Ω ∧
      b ∈ C'.ptF (IntermediateField.adjoin K (S : Set Ω)) P := by
    intro b hb
    refine ptF_fin C' (k0 K k Ω) P (hfl ?_)
    rw [← ht]; exact IntermediateField.subset_adjoin K _ hb
  choose! Sf hSf using hfin
  refine ⟨t.biUnion Sf, fun a ha => ?_, ?_⟩
  · obtain ⟨b, hb, hab⟩ := Finset.mem_biUnion.1 ha
    have hak : a ∈ k0 K k Ω := (hSf b hb).1 hab
    exact ⟨hak, exists_pow_mem_bot_of_isSepClosed hp hU hK hak⟩
  · rw [← ht]
    refine IntermediateField.adjoin_le_iff.2 fun b hb => ?_
    refine ptF_mono C' P (adjoin_finset_mono ?_) (hSf b hb).2
    exact Finset.subset_biUnion_of_mem Sf hb

end PadicSections.G.Mv
