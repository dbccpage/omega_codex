import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.GaloisActionLemmas.Part18

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
open Polynomial

theorem secondGaloisActionLemma_holds : lL2 := by
  classical
  intro _ hV2 hV3 hV4 hG2 hG3 hG4 hL1 τ
  obtain ⟨-, hTwM, hex⟩ := hV4 τ
  choose t ht using hex
  have cj : ∀ (I : Type) [Finite I], ConjugateVarietyPair τ (t I) (ModuliFunctionAlgebra I) (ModuliFunctionAlgebra I) := fun I _ =>
    ⟨(hV2 I).1, (hV2 I).1, hTwM I (t I) (ht I)⟩
  let E : Fam := fun I => if h : Finite I then
    Classical.choose (hG2 (M I) (M I) τ (t I) (ModuliFunctionAlgebra I) (ModuliFunctionAlgebra I) (@cj I h))
    else ContinuousMonoidHom.id _
  have hE : ∀ (I : Type) [Finite I], IsGaloisTransport τ (t I) (ModuliFunctionAlgebra I) (ModuliFunctionAlgebra I) (E I) := by
    intro I hI
    have he : E I = Classical.choose (hG2 (M I) (M I) τ (t I) (ModuliFunctionAlgebra I) (ModuliFunctionAlgebra I) (@cj I hI)) :=
      dif_pos hI
    rw [he]
    exact Classical.choose_spec (hG2 (M I) (M I) τ (t I) (ModuliFunctionAlgebra I) (ModuliFunctionAlgebra I) (@cj I hI))
  have htm : ∀ (I : Type) (a : PlaneConfiguration I), t I (mk a) = mk (ConfConjugate τ a) :=
    fun I a => ht I a _ (fun _ => rfl)
  have hfg : ∀ (I J : Type) (j : J ↪ I) x, fg j (t I x) = t J (fg j x) := by
    intro I J j x
    induction x using Quotient.inductionOn with
    | h a =>
      change fg j (t I (mk a)) = t J (fg j (mk a))
      rw [htm, fg_mk, fg_mk, htm]
      rfl
  refine ⟨t, E, fun I _ => ⟨fun a a' h => ht I a a' h, hE I⟩,
    fun I _ x y => hG4 (M I) (M I) τ (t I) (ModuliFunctionAlgebra I) (ModuliFunctionAlgebra I) (E I) (cj I) (hE I) x y,
    fun I J _ j => ⟨hfg I J j, ?_⟩, ?_⟩
  · have : Finite J := Finite.of_injective j j.injective
    exact hG3 (M I) (M J) (M I) (M J) τ (t I) (t J) (ModuliFunctionAlgebra I) (ModuliFunctionAlgebra I) (ModuliFunctionAlgebra J) (ModuliFunctionAlgebra J) (E I) (E J)
      (fg j) (fg j) (cj I) (cj J) (hE I) (hE J) (mor_moduliFunctionAlgebra_forget j) (hfg I J j)
  · intro J _ S S' u F h l l' hF hl hl' g
    have cjS := ((hL1 τ).2.1 S S' u F hF).1
    have hmor : Mor (LineFunctionAlgebra S) (ModuliFunctionAlgebra J) l := by
      refine hV3 (Lf S) (LineFunctionAlgebra S) J l (fun j => Polynomial.aeval (R := ℂ) (PuncturedLineCoordinate S) (h j)) cjS.l
        (fun j => confConj_pol S (h j)) ?_
      intro x
      obtain ⟨a, ha, hx⟩ := hl x
      refine ⟨a, ?_, hx⟩
      rw [ha]
      funext j
      exact (aeval_line_coord_apply S (h j) x).symm
    have hcomm : ∀ z, l' (u z) = t J (l z) := by
      intro z
      obtain ⟨a, ha, hz⟩ := hl z
      obtain ⟨a', ha', hz'⟩ := hl' (u z)
      rw [hz, hz', htm]
      congr 1
      apply Subtype.ext
      funext j
      have e1 := congrFun ha' j
      have e2 := congrFun ha j
      simp only at e1 e2
      change a'.1 j = τ (a.1 j)
      rw [e1, e2, hF.2.1 z, eval_map]
      exact eval₂_at_apply (τ : ℂ →+* ℂ) z.1
    exact hG3 (Lf S) (M J) (Lf S') (M J) τ u (t J) (LineFunctionAlgebra S) (LineFunctionAlgebra S') (ModuliFunctionAlgebra J) (ModuliFunctionAlgebra J) F (E J) l l'
      cjS (cj J) hF.2.2 (hE J) hmor hcomm g

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
