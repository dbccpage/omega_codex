import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GaloisEntriesFiniteExtension
open PadicHodge

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem entriesFin' (𝒦 : PadicCoeffField p) [FiniteDimensional ℚ_[p] 𝒦] (V : LRep p n)
    (hcont : Continuous (fun s : 𝒦.fixingSubgroup => (V s : Matrix (Fin n) (Fin n) (Qp p))))
    (hmul : ∀ a ∈ 𝒦.fixingSubgroup, ∀ b ∈ 𝒦.fixingSubgroup, V (a * b) = V a * V b) :
    ∃ E₀ : PadicCoeffField p, FiniteDimensional ℚ_[p] E₀ ∧
      ∀ g ∈ 𝒦.fixingSubgroup, ∀ i j, (V g : Matrix (Fin n) (Fin n) (Qp p)) i j ∈ E₀ := by
  have hR : IsRepL 𝒦.fixingSubgroup V :=
    ⟨𝒦.fixingSubgroup_isOpen, hmul, continuousOn_iff_continuous_domRestrict.2 hcont⟩
  obtain ⟨X, hX⟩ := (trans p).lat n _ V hR
  obtain ⟨E, ρ', -, hE, e2⟩ := (trans p).fld n _ _ ⟨hR.1, fun a ha b hb => by
    simp [hR.2.1 a ha b hb, mul_assoc], (continuousOn_const.mul hR.2.2).mul continuousOn_const⟩ hX ⊥
    inferInstance
  set F : PadicCoeffField p := IntermediateField.adjoin ℚ_[p]
    (Set.range (fun ij : Fin n × Fin n => (X : Matrix (Fin n) (Fin n) (Qp p)) ij.1 ij.2) ∪
      Set.range (fun ij : Fin n × Fin n => ((X⁻¹ : GL (Fin n) (Qp p)) : Matrix (Fin n) (Fin n) (Qp p)) ij.1 ij.2))
    with hFdef
  have : FiniteDimensional ℚ_[p] F := IntermediateField.finiteDimensional_adjoin fun x _ =>
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ_[p]) x).isIntegral
  refine ⟨E ⊔ F, inferInstance, fun g hg i j => ?_⟩
  have hXF : ∀ a b, (X : Matrix (Fin n) (Fin n) (Qp p)) a b ∈ E ⊔ F := fun a b =>
    le_sup_right (a := E) (IntermediateField.subset_adjoin ℚ_[p] _ (Or.inl ⟨(a, b), rfl⟩))
  have hXiF : ∀ a b, ((X⁻¹ : GL (Fin n) (Qp p)) : Matrix (Fin n) (Fin n) (Qp p)) a b ∈ E ⊔ F := fun a b =>
    le_sup_right (a := E) (IntermediateField.subset_adjoin ℚ_[p] _ (Or.inr ⟨(a, b), rfl⟩))
  have hρE : ∀ a b, (toL ρ' g : Matrix (Fin n) (Fin n) (Qp p)) a b ∈ E ⊔ F := fun a b =>
    le_sup_left (a := E) (show (((ρ' g).val a b : OE E) : Qp p) ∈ E from ((ρ' g).val a b).2.1)
  have key : V g = X⁻¹ * toL ρ' g * X := by rw [e2 g hg]; group
  rw [key]
  simp only [Units.val_mul, Matrix.mul_apply]
  exact sum_mem fun l _ => mul_mem (sum_mem fun k _ => mul_mem (hXiF _ _) (hρE _ _)) (hXF _ _)

end ArtinAllFieldsProofs.GaloisEntriesFiniteExtension
