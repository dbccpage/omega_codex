import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.AutomorphismExtension.FunctionField
import Gln.AnabelianGeometry.Foundations.FieldTheory.AutomorphismExtension.Embeddings

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

theorem exists_twisted_aut_compositum {k L A F AA : Type} [Field k] [Field L] [Algebra k L] [Field A]
    [Algebra L A] [Algebra k A] [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F]
    [Field AA] [Algebra F AA] (hIo : TowerEmbeddingExists) (l : ℕ) (hB : IsBaseChangeFunctionField k L A F)
    (hAA : IsAlgClosed AA) (halg : Algebra.IsAlgebraic F AA) (hl : l.Prime) (hlk : (l : k) ≠ 0)
    (S : Set (HPlace k L)) (hS : S.Finite)
    (io : twT k L A l S →+* twT A F AA l (ConstantAndGenericPlaces k L A F S))
    (hio : ∀ a : L, io (algebraMap L _ a) = algebraMap F _ (algebraMap L F a))
    (σF : F ≃+* F) (σL : L ≃+* L)
    (hσF : ∀ a : L, σF (algebraMap L F a) = algebraMap L F (σL a))
    (h : twT k L A l S ≃+* twT k L A l S)
    (hh : ∀ a : L, h (algebraMap L _ a) = algebraMap L _ (σL a)) :
    ∃ τ : AA ≃+* AA, (∀ f : F, τ (algebraMap F AA f) = algebraMap F AA (σF f)) ∧
      ∀ y : twT k L A l S, τ ((io y : twT A F AA l (ConstantAndGenericPlaces k L A F S)) : AA) =
        ((io (h y) : twT A F AA l (ConstantAndGenericPlaces k L A F S)) : AA) := by
  let iT : twT k L A l S →+* AA := (algebraMap (twT A F AA l (ConstantAndGenericPlaces k L A F S)) AA).comp io
  have hiT : ∀ y, iT y = ((io y : twT A F AA l (ConstantAndGenericPlaces k L A F S)) : AA) := fun y => rfl
  have hc : ∀ c : L, algebraMap F AA (algebraMap L F c) = iT (algebraMap L (twT k L A l S) c) := by
    intro c; rw [hiT, hio]; rfl
  have hdisj := linearIndependent_towerEmbedding hIo l hB hAA halg hl hlk S hS io hio
  have hd : ∀ (n : ℕ) (b : Fin n → twT k L A l S), LinearIndependent L b →
      ∀ x : Fin n → F, ∑ j, algebraMap F AA (x j) * iT (b j) = 0 → ∀ j, x j = 0 := by
    intro n b hb x hx
    refine Fintype.linearIndependent_iff.mp (hdisj (Fin n) b hb) x ?_
    apply Subtype.ext
    simpa [Algebra.smul_def, hiT] using hx
  have hσFs : ∀ a : L, σF.symm (algebraMap L F a) = algebraMap L F (σL.symm a) := by
    intro a
    apply σF.injective
    rw [RingEquiv.apply_symm_apply, hσF, RingEquiv.apply_symm_apply]
  have hhs : ∀ a : L, h.symm (algebraMap L (twT k L A l S) a) = algebraMap L (twT k L A l S) (σL.symm a) := by
    intro a
    apply h.injective
    rw [RingEquiv.apply_symm_apply, hh, RingEquiv.apply_symm_apply]
  have hK := pairListValue_twist_eq_zero (algebraMap F AA) iT hc hd σF.toRingHom h.toRingHom σL.toRingHom
    hσF hh
  have hK' := pairListValue_twist_eq_zero (algebraMap F AA) iT hc hd σF.symm.toRingHom h.symm.toRingHom
    σL.symm.toRingHom hσFs hhs
  obtain ⟨Φ, hΦA, hΦT⟩ := exists_pairListQuotientField_twist (algebraMap F AA) iT σF h hK hK'
  let : Algebra F (PairListQuotientField (algebraMap F AA) iT) := RingHom.toAlgebra
    { toFun := fun f => ⟨algebraMap F AA f, pairListQuotientField_A _ _ f⟩
      map_one' := by ext; simp
      map_mul' := fun x y => by ext; simp
      map_zero' := by ext; simp
      map_add' := fun x y => by ext; simp }
  have : IsScalarTower F (PairListQuotientField (algebraMap F AA) iT) AA := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.IsAlgebraic (PairListQuotientField (algebraMap F AA) iT) AA :=
    Algebra.IsAlgebraic.tower_top (K := F) (PairListQuotientField (algebraMap F AA) iT)
  have : IsAlgClosure (PairListQuotientField (algebraMap F AA) iT) AA := ⟨hAA, inferInstance⟩
  refine ⟨IsAlgClosure.equivOfEquiv AA AA Φ, fun f => ?_, fun y => ?_⟩
  · have := IsAlgClosure.equivOfEquiv_algebraMap AA AA Φ ⟨algebraMap F AA f, pairListQuotientField_A _ _ f⟩
    exact this.trans (hΦA _ f rfl)
  · have := IsAlgClosure.equivOfEquiv_algebraMap AA AA Φ ⟨iT y, pairListQuotientField_T _ _ y⟩
    exact this.trans (hΦT _ y rfl)

end G
end PadicSections
