import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.RootCharacterSum.Defs

noncomputable section

namespace PadicSections
namespace G

theorem isOpen_setOf_apply_eq_apply {p : ℕ} [Fact p.Prime] (y : HE.RatFuncZModGaloisGroup p) (s : HE.RatFuncZModClosure p) :
    IsOpen {g : HE.RatFuncZModGaloisGroup p | g s = y s} := by
  have h := stabilizer_isOpen_of_isIntegral (K := RatFunc (ZMod p)) (L := HE.RatFuncZModClosure p) s
  have hc : Continuous (fun g : HE.RatFuncZModGaloisGroup p => y⁻¹ * g) := continuous_const.mul continuous_id
  convert h.preimage hc using 1
  ext g
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe, MulAction.mem_stabilizer_iff,
    AlgEquiv.smul_def, AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq]

theorem rc2Loc_holds : PadicSections.G.Rc2Loc := by
  intro p _ K _ l D b e1 P₀ Bp om e _hm hsep x
  classical
  set R := {α : HE.RatFuncZModClosure p | (bivariateTransport e1 P₀).eval α = 0} with hRdef
  have hne : bivariateTransport e1 P₀ ≠ 0 := fun h => by
    rw [h] at hsep; exact Polynomial.not_separable_zero hsep
  have hR : R.Finite := Polynomial.finite_setOfPred_isRoot hne
  set W := (fun α => chosenRootOfOrderPred (HE.Qb l D b) ((bivariateTransport e1 Bp).eval α)) '' R with hWdef
  have hS : (R ∪ W).Finite := hR.union (hR.image _)
  set V := ⋂ s ∈ R ∪ W, {g : HE.RatFuncZModGaloisGroup p | g s = (x ^ e) s} with hVdef
  have hV : IsOpen V := hS.isOpen_biInter (fun s _ => isOpen_setOf_apply_eq_apply _ s)
  refine ⟨(fun g => g ^ e) ⁻¹' V, hV.preimage (continuous_pow e), ?_, ?_⟩
  · simp only [Set.mem_preimage, hVdef, Set.mem_iInter₂, Set.mem_ofPred_eq]
    intro _ _; trivial
  · intro x' hx'
    have hx'' : ∀ s ∈ R ∪ W, (x' ^ e) s = (x ^ e) s := by
      simp only [Set.mem_preimage, hVdef, Set.mem_iInter₂, Set.mem_ofPred_eq] at hx'
      exact hx'
    unfold rootCharacterSum
    apply finsum_mem_congr
    · ext α
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, by rw [← hx'' α (Or.inl h1)]; exact h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, by rw [hx'' α (Or.inl h1)]; exact h2⟩
    · rintro α ⟨h1, _⟩
      rw [hx'' _ (Or.inr ⟨α, h1, rfl⟩)]

end G
end PadicSections

end
