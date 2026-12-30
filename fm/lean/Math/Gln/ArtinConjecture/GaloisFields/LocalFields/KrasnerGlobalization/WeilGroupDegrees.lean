import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.Globalization
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InducedTrace.Main
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Polynomial
open scoped IntermediateField
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArtinGaloisProofs.KrasnerLocalFields
open LocalCorrespondence LocalCorrespondence.LF

theorem hom_eq_of_gen {K E L : Type*} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L]
    (φ₁ φ₂ : E →ₐ[K] L) (a : E) (ha : K⟮a⟯ = ⊤) (h : φ₁ a = φ₂ a) : φ₁ = φ₂ := by
  have e : φ₁.comp (K⟮a⟯).val = φ₂.comp (K⟮a⟯).val :=
    IntermediateField.adjoin_algHom_ext _ fun b hb => by
      obtain rfl : b = a := hb
      exact h
  ext z
  have hz : z ∈ K⟮a⟯ := ha ▸ IntermediateField.mem_top
  exact DFunLike.congr_fun e ⟨z, hz⟩

theorem fix_adjoin {K L : Type*} [Field K] [Field L] [Algebra K L] (g : L ≃ₐ[K] L) (a : L) (h : g a = a)
    {z : L} (hz : z ∈ K⟮a⟯) : g z = z := by
  have e : (AlgEquiv.toAlgHom g).comp (K⟮a⟯).val = (K⟮a⟯).val :=
    IntermediateField.adjoin_algHom_ext _ fun b hb => by
      obtain rfl : b = a := hb
      exact h
  exact DFunLike.congr_fun e ⟨z, hz⟩

section
variable {x y : LF}

theorem im_iff_fix (e : Ext x y) (w : x.W) :
    (∃ g', e.Im g' w) ↔ ∀ a : y.K, w.1.1 (e.b.symm (algebraMap y.K y.Kb a)) = e.b.symm (algebraMap y.K y.Kb a) := by
  constructor
  · rintro ⟨g', hg⟩ a
    apply e.b.injective
    rw [hg, RingEquiv.apply_symm_apply]
    exact g'.1.1.commutes a
  · intro h
    obtain ⟨M⟩ := LocalCorrespondence.Fin0.modelNonempty_holds x
    obtain ⟨M', hle, hi⟩ := ArtinGaloisProofs.InducedTraceFormula.exists_up M e
    refine (ArtinGaloisProofs.InducedTraceFormula.im_iff e M M' hle hi w).2 (ArtinGaloisProofs.InducedTraceFormula.W_of_fix e M M' hle hi w fun a => ?_)
    rw [h a, RingEquiv.apply_symm_apply]

theorem im_ex (e : Ext x y) : ∃ f : ℕ, y.q = x.q ^ f ∧ ∀ w' : y.W, ∃ w : x.W, e.Im w' w ∧ deg w = f * deg w' := by
  obtain ⟨M⟩ := LocalCorrespondence.Fin0.modelNonempty_holds x
  obtain ⟨M', hle, hi⟩ := ArtinGaloisProofs.InducedTraceFormula.exists_up M e
  have H := (ArtinGaloisProofs.InducedTraceFormula.weil_group_fixer_holds x y e M M' hle hi).2.2.2
  obtain ⟨f, -, h1, h2, -⟩ := (WeilDeligneTheory.weil.sub M.pt M'.pt hle).2
  refine ⟨f, by rw [← M'.q, ← M.q, h1], fun w' => ?_⟩
  have hm : (M'.θ w' : CharactersWithLocalConditions.G) ∈ M.pt.W := ((WeilDeligneTheory.weil.sub _ _ hle).1.le (M'.θ w').2).1
  refine ⟨M.θ.symm ⟨_, hm⟩, (H _ _).2 (by simp), ?_⟩
  rw [← M.deg, ← M'.deg, MulEquiv.apply_symm_apply]
  exact h2 _ (M'.θ w').2

end
end ArtinGaloisProofs.KrasnerLocalFields
