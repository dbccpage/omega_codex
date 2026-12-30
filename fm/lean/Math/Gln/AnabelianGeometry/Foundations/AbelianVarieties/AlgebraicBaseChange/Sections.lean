import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.AlgebraicBaseChange.Automorphisms

noncomputable section

open Classical

namespace PadicSections.G.BaseChangeSections₂

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.BaseChangeConstants

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem um_self_of_um {p : ℕ} (hU : IsUniversalDomain p K k Ω) : IsUniversalDomain p k k Ω := by
  obtain ⟨h1, h2, h3, h4⟩ := hU
  have hc : CharP k p := charP_of_injective_algebraMap (algebraMap K k).injective p
  have : Algebra.IsAlgebraic K k := h2.isAlgebraic
  have : IsAlgClosed k := h2.isAlgClosed
  refine ⟨hc, ⟨inferInstance, inferInstance⟩, h3, ?_⟩
  exact h4

theorem trdeg_restrictScalars_of_isAlgebraic (hA : Algebra.IsAlgebraic K k) (L : IntermediateField k Ω) :
    Algebra.trdeg K (L.restrictScalars K) = Algebra.trdeg k L := by
  have e := trdeg_add_eq K k (A := L)
  rw [trdeg_eq_zero, zero_add] at e
  exact e.symm

theorem cl_iff {p : ℕ} (hU : IsUniversalDomain p K k Ω) (L : IntermediateField k Ω) : IsAlgClosedFiniteTrdeg L ↔ IsAlgClosedFiniteTrdeg (L.restrictScalars K) := by
  unfold IsAlgClosedFiniteTrdeg
  rw [trdeg_restrictScalars_of_isAlgebraic hU.2.1.isAlgebraic L]
  exact Iff.rfl

theorem adj_adj (L : IntermediateField k Ω) (S : Set Ω) :
    IntermediateField.adjoin L (IntermediateField.adjoin k S : Set Ω) = IntermediateField.adjoin L S := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    have : IntermediateField.adjoin k S ≤ (IntermediateField.adjoin L S).restrictScalars k := by
      rw [IntermediateField.adjoin_le_iff]; intro y hy; exact IntermediateField.subset_adjoin L S hy
    exact fun x hx => this hx
  · exact IntermediateField.adjoin.mono _ _ _ (IntermediateField.subset_adjoin k S)

theorem gen_iff (T : ThetaVarietyData K Ω) (h : ℕ) (L : IntermediateField k Ω) (X : T.M) :
    (ThetaDataBaseChange.thetaDataAlgebraicBaseChange k T).Gen h L X ↔ T.Gen h (L.restrictScalars K) X := by
  unfold ThetaVarietyData.Gen
  show Algebra.trdeg L (IntermediateField.adjoin L (IntermediateField.adjoin k (T.fl X : Set Ω) : Set Ω)) = h ↔ _
  rw [adj_adj]
  exact Iff.rfl

theorem restrictScalars_sup_adjoin (L : IntermediateField k Ω) (S : IntermediateField K Ω) :
    (L ⊔ IntermediateField.adjoin k (S : Set Ω)).restrictScalars K = L.restrictScalars K ⊔ S := by
  apply le_antisymm
  · have hk : k0 K k Ω ≤ L.restrictScalars K ⊔ S := le_trans (base_field_le_restrictScalars L) le_sup_left
    have : L ⊔ IntermediateField.adjoin k (S : Set Ω) ≤ ofK (L.restrictScalars K ⊔ S) hk := by
      refine sup_le (fun x hx => ?_) ?_
      · exact (le_sup_left : L.restrictScalars K ≤ _) hx
      · rw [IntermediateField.adjoin_le_iff]
        intro x hx; exact (le_sup_right : S ≤ L.restrictScalars K ⊔ S) hx
    exact fun x hx => this hx
  · refine sup_le (fun x hx => ?_) (fun x hx => ?_)
    · exact (le_sup_left : L ≤ L ⊔ IntermediateField.adjoin k (S : Set Ω)) hx
    · exact (le_sup_right : IntermediateField.adjoin k (S : Set Ω) ≤ L ⊔ _)
        (IntermediateField.subset_adjoin k _ hx)

theorem mem_sup_iff (L : IntermediateField k Ω) (S : IntermediateField K Ω) (x : Ω) :
    x ∈ L ⊔ IntermediateField.adjoin k (S : Set Ω) ↔ x ∈ L.restrictScalars K ⊔ S := by
  rw [← restrictScalars_sup_adjoin]; exact Iff.rfl

theorem regular_algebraicBaseChange_iff_restrictScalars (T : ThetaVarietyData K Ω) (L : IntermediateField k Ω) (d g : T.M → Ω) :
    (ThetaDataBaseChange.thetaDataAlgebraicBaseChange k T).IsRationalPeriodicFunction L d g ↔ T.IsRationalPeriodicFunction (L.restrictScalars K) d g := by
  unfold ThetaVarietyData.IsRationalPeriodicFunction
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun X hX => ?_, fun s X hs hd => h2 s X hs hd⟩
    obtain ⟨a, b, c⟩ := h1 X hX
    refine ⟨(mem_sup_iff L (T.fl X) _).1 a, b, fun σ hσ => ?_⟩
    have h0 : ∀ c ∈ k0 K k Ω, σ c = c := fun c hc => hσ c (base_field_le_restrictScalars L hc)
    have := c (lft σ h0) (fun c hc => hσ c hc)
    rw [baseChange_smul_eq_restrictScalarsAutHom_smul, restrictScalarsAutHom_lift] at this
    exact this
  · rintro ⟨h1, h2⟩
    refine ⟨fun X hX => ?_, fun s X hs hd => h2 s X hs hd⟩
    obtain ⟨a, b, c⟩ := h1 X hX
    refine ⟨(mem_sup_iff L (T.fl X) _).2 a, b, fun σ hσ => ?_⟩
    exact c (restrictScalarsAutHom K k Ω σ) (fun c hc => hσ c hc)

theorem sec_eq (T : ThetaVarietyData K Ω) (L : IntermediateField k Ω) (n : ℕ) (A : T.M) :
    (ThetaDataBaseChange.thetaDataAlgebraicBaseChange k T).Sec L n A = T.Sec (L.restrictScalars K) n A := by
  ext f
  simp only [ThetaVarietyData.Sec, Set.mem_ofPred_eq]
  refine forall_congr' fun B => ?_
  have e1 : (∀ i, (ThetaDataBaseChange.thetaDataAlgebraicBaseChange k T).IsFixedOverSubfield L (B i)) ↔ ∀ i, T.IsFixedOverSubfield (L.restrictScalars K) (B i) :=
    forall_congr' fun i => fixed_algebraicBaseChange_iff T L (B i)
  rw [e1]
  exact Iff.rfl.trans (by
    refine imp_congr_right fun _ => imp_congr_right fun _ => ?_
    exact regular_algebraicBaseChange_iff_restrictScalars T L _ _)

end PadicSections.G.BaseChangeSections₂
