import Gln.AnabelianGeometry.ProPReciprocityLaw.Motives.Steps
import Gln.AnabelianGeometry.ProPReciprocityLaw.Motives.SubvarietiesGalois

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Motives
open Filter Family IntermediateField Subvarieties

variable {p : ℕ} [Fact p.Prime]

open Cardinal in
theorem Subvarieties.exists_ringEquiv_eqOn (j : PadicAlgCl p →+* ℂ) (K : Subring (PadicAlgCl p))
    (hK : Countable K) : ∃ κ : PadicAlgCl p ≃+* ℂ, ∀ x ∈ K, κ x = j x := by
  have card : Cardinal.mk (PadicAlgCl p) = 𝔠 :=
    le_antisymm ((mk_le_of_injective j.injective).trans_eq mk_complex)
      ((continuum_le_cardinal_of_nontriviallyNormedField ℚ_[p]).trans
        (mk_le_of_injective (algebraMap ℚ_[p] (PadicAlgCl p)).injective))
  obtain ⟨κ⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero (K := PadicAlgCl p) (L := ℂ)
    (card ▸ aleph0_lt_continuum) (Cardinal.eq.1 (card.trans mk_complex.symm))
  obtain ⟨σ, hσ⟩ := Forms.Prym.Embeddings.exists_conj (κ.toRingHom.comp K.subtype) (j.comp K.subtype)
    (κ.injective.comp K.subtype_injective) (j.injective.comp K.subtype_injective)
  exact ⟨κ.trans σ, fun x hx => hσ ⟨x, hx⟩⟩

theorem IsDefinedOver.isTateMatrix_of_eqOn {S : Set ℂ} {g : ℕ}
    {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} (hS : IsDefinedOver S Ω) (hΩ : IsPeriodMatrix Ω) {σ σ' : ℂ ≃+* ℂ}
    {γ : Matrix (Fin (g + g)) (Fin (g + g)) ℤ_[p]} (hγ : IsTateMatrix σ Ω Ω' γ)
    (h : ∀ x, IsAlgebraic (adjoin ℚ S) x → σ' x = σ x) : IsTateMatrix σ' Ω Ω' γ := fun a m m' hm => by
  obtain ⟨c, hc⟩ := hγ a m m' hm
  obtain ⟨d, hd⟩ := exists_comp_eq_smul σ' σ fun β β' =>
    h _ (hS.isAlgebraic_torsionPoint (p := p) hΩ a m β β')
  exact ⟨d * c, by rw [hd, hc, mul_smul]⟩

theorem changeOfEmbedding : ChangeOfEmbedding p := by
  intro j S V _ _ R hS
  have := countable_adjoin hS.countable
  have : Module.IsTorsionFree (adjoin ℚ S) (PadicAlgCl p) := DivisionSemiring.to_moduleIsTorsionFree
  obtain ⟨κ, hκ⟩ : ∃ κ : PadicAlgCl p ≃+* ℂ, ∀ x, IsAlgebraic (adjoin ℚ S) x → κ x = j x :=
    exists_ringEquiv_eqOn j (Subalgebra.algebraicClosure (adjoin ℚ S) _).toSubring
      (Algebraic.countable (adjoin ℚ S) (PadicAlgCl p))
  have image : κ.toRingHom '' S = j '' S := Set.image_congr fun x hx =>
    hκ x (isAlgebraic_algebraMap (⟨x, subset_adjoin ℚ S hx⟩ : adjoin ℚ S))
  refine ⟨κ, fun A => ⟨⟨⟨A.g, A.Ω, A.isPeriodMatrix, image ▸ A.isDefinedOver, A.φ, A.isHom, A.eigenvalue,
    A.incl, A.injective, A.mem_range, ?_⟩, A.irreducible⟩, id⟩⟩
  filter_upwards [A.equivariant, hS.eventually_all.2 fun c _ => eventually_apply_eq c]
    with σ hσ fix σ' hσ'
  obtain ⟨γ, hγ, hR⟩ := hσ (κ.symm.trans (σ.trans κ)) (by simp)
  refine ⟨γ, A.isDefinedOver.isTateMatrix_of_eqOn A.isPeriodMatrix hγ
    (κ.surjective.forall.2 fun x hx => ?_), hR⟩
  replace hx := (isAlgebraic_image_iff κ.toRingHom).1 hx
  have hσx := (isAlgebraic_image_iff σ.toRingHom).2 hx
  rw [Set.EqOn.image_eq_self (f := σ.toRingHom) fix] at hσx
  simpa [← hκ x hx, ← hκ (σ x) hσx] using hσ' x

end MainClauses.AnabelianReciprocity.ProP.Motives
