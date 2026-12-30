import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineGroupQuotient.EmbeddingsElementwise

namespace AbsoluteGrothendieck.LocalLinesDensityOne.LineGroupQuotient
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.LocalLinesDensityOne
open scoped IntermediateField
noncomputable section
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {pr : E →* AbsGaloisGroup₂ k} {ι : Kb k →+* Qb p} {N : Subgroup E} {KK : Type} [Field KK]
  [Algebra (Qb p) KK] {ac : Gam pr p ι →* RingAut KK} {t : KK} {m : ℕ} {x : Fin (m + 3) → E}
  {y : Fin (m + 2) → ℚ_[p]}

theorem exists_embedding_eq_action_on_finset (hT : IsGaloisFieldOverLine pr x p ι N ac t y) {R : Type} [Field R] (j φ : KK →+* R)
    (hφ : ∀ z ∈ (Qb p)⟮t⟯, φ z = j z) (S : Finset KK) :
    ∃ g : Gam pr p ι, (g : E × padicAbsGaloisGroup p).2 = 1 ∧ ∀ z ∈ S, φ z = j (ac g z) := by
  classical
  set F := (Qb p)⟮t⟯ with hF
  have : CharZero KK := charZero_of_injective_algebraMap (algebraMap (Qb p) KK).injective
  set L := IntermediateField.adjoin F (S : Set KK) with hL
  have : FiniteDimensional F L :=
    IntermediateField.finiteDimensional_adjoin fun z _ ↦ (hT.alg z).isIntegral
  obtain ⟨α, hα⟩ := Field.exists_primitive_element F L
  obtain ⟨g, hg, hgα⟩ := exists_embedding_apply_eq_action hT j φ hφ (α : KK)
  refine ⟨g, hg, fun z hz ↦ ?_⟩
  let ψ : KK →+* R := j.comp (ac g).toRingHom
  let Q : Subfield KK := RingHom.eqLocusField φ ψ
  have hFQ : ∀ f : F, (f : KK) ∈ Q := fun f ↦ by
    show φ f = j (ac g f)
    rw [action_fixes_adjoin_of_snd_eq_one hT hg f.2, hφ _ f.2]
  let Q' : IntermediateField F L := (Q.comap (L.val : L →+* KK)).toIntermediateField fun f ↦ hFQ f
  have hαQ : α ∈ Q' := hgα
  have htop : (⊤ : IntermediateField F L) ≤ Q' := by
    rw [← hα]; exact IntermediateField.adjoin_simple_le_iff.2 hαQ
  have hzL : z ∈ L := IntermediateField.subset_adjoin F _ hz
  have h2 : (⟨z, hzL⟩ : L) ∈ Q' := htop IntermediateField.mem_top
  exact h2

end
end AbsoluteGrothendieck.LocalLinesDensityOne.LineGroupQuotient
