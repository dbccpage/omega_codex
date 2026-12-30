import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GenericTuples.FiniteTranscendence
import Gln.AnabelianGeometry.Foundations.Curves.GenericValues.Main
import Gln.AnabelianGeometry.Foundations.Curves.PlaceSpecialization.Extension
import Gln.AnabelianGeometry.Foundations.Curves.RationalModel.Main
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.Main04

noncomputable section

open Classical

namespace PadicSections.G.GenericPointInfiniteOrbit

open PadicSections.B PadicSections.G.ThetaVarieties

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem functionFieldOver_mono (C : Cv K Ω) {L₁ L₂ : IntermediateField K Ω} (h : L₁ ≤ L₂) : C.FunctionSubfieldOver L₁ ≤ C.FunctionSubfieldOver L₂ :=
  Subfield.closure_mono (Set.union_subset_union_right _ (Set.image_mono h))

theorem le_pointField₆ (C : Cv K Ω) (L : IntermediateField K Ω) (V : C.CurvePlace₂) : L ≤ C.ptF L V :=
  fun _ hx => IntermediateField.subset_adjoin K _ (Or.inl hx)

theorem isGenericPoint_of_le {p : ℕ} {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
    (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel) {L₁ L₂ : IntermediateField K Ω}
    (h : L₁ ≤ L₂) (V : C.CurvePlace₂) (hV : C.IsGenericPointOver L₂ V) : C.IsGenericPointOver L₁ V := by
  have h2 := (((genericValuesStatement_holds p K k Ω hp hU C hC L₂).2 V).1).1 hV
  exact (((genericValuesStatement_holds p K k Ω hp hU C hC L₁).2 V).1).2 fun f hf => h2 f (functionFieldOver_mono C h hf)

theorem not_isGenericPoint_of_finite_orbit {p : ℕ} {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
    (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel) (L : IntermediateField K Ω)
    (hk0 : k0 K k Ω ≤ L) (hL : Algebra.trdeg K L < Cardinal.aleph0) (Q : C.CurvePlace₂)
    (hfin : {V : C.CurvePlace₂ | ∃ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ L, σ c = c) ∧ C.gp σ Q = V}.Finite) :
    ¬ C.IsGenericPointOver L Q := by
  intro hQ
  have hex : ∀ L₁ : {L₁ : IntermediateField K Ω // Algebra.trdeg K L₁ < Cardinal.aleph0},
      ∃ V : C.CurvePlace₂, C.IsGenericPointOver L₁.1 V := fun L₁ => (genericValuesStatement_holds p K k Ω hp hU C hC L₁.1).1 L₁.2
  choose Qf hQf using hex
  let step : {L₁ : IntermediateField K Ω // Algebra.trdeg K L₁ < Cardinal.aleph0} →
      {L₁ : IntermediateField K Ω // Algebra.trdeg K L₁ < Cardinal.aleph0} := fun L₁ =>
    ⟨C.ptF L₁.1 (Qf L₁), trdeg_pointField_lt_aleph0 gn_holds₃ genericValuesStatement_holds hp hU C hC L₁.1 L₁.2 (Qf L₁)⟩
  let sq : ℕ → {L₁ : IntermediateField K Ω // Algebra.trdeg K L₁ < Cardinal.aleph0} :=
    fun n => step^[n] ⟨L, hL⟩
  have hsucc : ∀ n, sq (n + 1) = step (sq n) := fun n => Function.iterate_succ_apply' step n _
  have hmono : Monotone (fun n => (sq n).1) := monotone_nat_of_le_succ fun n => by
    show (sq n).1 ≤ (sq (n + 1)).1
    rw [hsucc n]; exact le_pointField₆ C _ _
  have h0 : (sq 0).1 = L := rfl
  have hgen : ∀ n, C.IsGenericPointOver L (Qf (sq n)) := fun n =>
    isGenericPoint_of_le hp hU C hC (h0 ▸ hmono (Nat.zero_le n)) _ (hQf (sq n))
  have hmem : ∀ n, Qf (sq n) ∈ {V : C.CurvePlace₂ | ∃ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ L, σ c = c) ∧ C.gp σ Q = V} := by
    intro n
    have hmap : L.map (AlgEquiv.refl : Ω ≃ₐ[K] Ω).toAlgHom = L := by
      ext x; simp [IntermediateField.mem_map]
    obtain ⟨σ, hσ, hσQ⟩ := (placeDivisorEleventhStatement_of jR_holds p K k Ω hp hU C hC L Q hk0 hQ).2 AlgEquiv.refl
      (Qf (sq n)) hL (by rw [hmap]; exact hgen n)
    exact ⟨σ, fun c hc => by rw [hσ c hc]; rfl, hσQ⟩
  have hne : ∀ m n, m < n → Qf (sq m) ≠ Qf (sq n) := by
    intro m n hmn heq
    set V := Qf (sq m) with hVdef
    have hle : C.ptF (sq m).1 V ≤ (sq n).1 := by
      have := hmono (Nat.succ_le_of_lt hmn)
      simp only [hsucc m] at this
      exact this
    have hG : C.IsGenericPointOver (C.ptF (sq m).1 V) V := isGenericPoint_of_le hp hU C hC hle V (heq ▸ hQf (sq n))
    obtain ⟨t, ht0, htV, htn⟩ := exists_regular_nonconstant_mem_baseFunctionField gn_holds₃ hp hU C hC V
    have htL : t ∈ C.FunctionSubfieldOver (C.ptF (sq m).1 V) := Subfield.subset_closure (Or.inl ht0)
    have htm : t ∈ C.FunctionSubfieldOver (sq m).1 := Subfield.subset_closure (Or.inl ht0)
    have htr := ((((genericValuesStatement_holds p K k Ω hp hU C hC (C.ptF (sq m).1 V)).2 V).2.2.2 t htL htV htn).1).1 hG
    have hin : C.vl V t ∈ C.ptF (sq m).1 V :=
      IntermediateField.subset_adjoin K _ (Or.inr ⟨t, htm, htV, rfl⟩)
    exact htr (isAlgebraic_algebraMap (⟨C.vl V t, hin⟩ : C.ptF (sq m).1 V))
  have hinj : Function.Injective (fun n => Qf (sq n)) := by
    intro m n h
    by_contra hmn
    rcases lt_or_gt_of_ne hmn with h1 | h1
    · exact hne m n h1 h
    · exact hne n m h1 h.symm
  exact (Set.infinite_of_injective_forall_mem hinj hmem) hfin

end PadicSections.G.GenericPointInfiniteOrbit
