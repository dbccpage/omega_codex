import Mathlib
import Gln.AnabelianGeometry.Foundations.Lattices.WordOperators.LatticeEndomorphismFamilies
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.WordOperators.RepeatedWords

noncomputable section

namespace PadicSections
namespace G
namespace WordRepresentedFamily

open TruncatedWittModel KummerReductionSourceData WordOperatorAppend

section Gen

variable {W : Type} [CommRing W] {p : W} {Sg : Type}

def Rep (M : Model W p Sg) (κ : ℕ) (B : M.L κ →ₗ[PowerQuotientRing W p κ] M.L κ) (u : List Sg) : Prop :=
  ∀ x : M.L κ, (B x : M.A κ) = M.ModelWordOperator κ u x

theorem rep_mul (M : Model W p Sg) (κ : ℕ) {B B' : M.L κ →ₗ[PowerQuotientRing W p κ] M.L κ} {u u' : List Sg}
    (h : Rep M κ B u) (h' : Rep M κ B' u') : Rep M κ (B * B') (u' ++ u) := by
  intro x
  rw [Module.End.mul_apply, h, h', tw_append, Module.End.mul_apply]

theorem rep_ext (M : Model W p Sg) (κ : ℕ) {B B' : M.L κ →ₗ[PowerQuotientRing W p κ] M.L κ} {u : List Sg}
    (h : Rep M κ B u) (h' : Rep M κ B' u) : B = B' :=
  LinearMap.ext fun x => Subtype.ext (by rw [h x, h' x])

theorem rep_restrict (M : Model W p Sg) (hA : M.IsNonemptyWordModel) (κ : ℕ) (u : List Sg) :
    Rep M κ ((M.ModelWordOperator κ u).restrict (tw_mem M hA κ u)) u := fun _ => rfl

end Gen

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {X : Src K} {om : TeichmullerMapData X.k p}
  {W0 : Subring (PadicAlgCl p)}

theorem family_mul₂ (Md : Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X)) (Mv : Model W0 (p : W0) (SiV X))
    (Sl : Set (LetterTuple X)) (B B' : WordOperatorStatements.SourceLatticeEndFamily Md) (Bv Bv' : WordOperatorStatements.TargetLatticeEndFamily X Mv)
    (h : FFm Md Mv Sl B Bv) (h' : FFm Md Mv Sl B' Bv') :
    FFm Md Mv Sl (fun κ => B κ * B' κ) (fun j κ => Bv j κ * Bv' j κ) := by
  intro κ₀
  obtain ⟨u, hu, huS, hr⟩ := h κ₀
  obtain ⟨u', hu', huS', hr'⟩ := h' κ₀
  refine ⟨u' ++ u, by simp [hu], fun d hd => ?_, fun κ hκ => ⟨?_, fun j => ?_⟩⟩
  · rcases List.mem_append.1 hd with h | h
    · exact huS' d h
    · exact huS d h
  · exact rep_mul Md κ (hr κ hκ).1 (hr' κ hκ).1
  · have := rep_mul Mv κ ((hr κ hκ).2 j) ((hr' κ hκ).2 j)
    intro x
    rw [List.map_append]
    exact this x

theorem FFm_restrict_word (Md : Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X)) (Mv : Model W0 (p : W0) (SiV X))
    (hA : Md.IsNonemptyWordModel) (hAv : Mv.IsNonemptyWordModel) (Sl : Set (LetterTuple X)) (u : List (LetterTuple X)) (hu : u ≠ [])
    (huS : ∀ d ∈ u, d ∈ Sl) :
    FFm Md Mv Sl (fun κ => (Md.ModelWordOperator κ u).restrict (tw_mem Md hA κ u))
      (fun j κ => (Mv.ModelWordOperator κ (u.map (prj X j))).restrict (tw_mem Mv hAv κ _)) :=
  fun _ => ⟨u, hu, huS, fun _ _ => ⟨fun _ => rfl, fun _ _ => rfl⟩⟩

def letterWithStream (j : Fin X.J) (d0 : LetterTuple X) (a : SiV X) : LetterTuple X :=
  fun idx => Sum.elim (fun jw : Fin X.J × Fin 3 => if jw.1 = j then a jw.2 else d0 (Sum.inl jw))
    (fun s => d0 (Sum.inr s)) idx

theorem proj_letterWithStream_self (j : Fin X.J) (d0 : LetterTuple X) (a : SiV X) : prj X j (letterWithStream j d0 a) = a := by
  funext w; simp [prj, letterWithStream]

theorem proj_letterWithStream_of_ne (j j' : Fin X.J) (h : j' ≠ j) (d0 : LetterTuple X) (a : SiV X) :
    prj X j' (letterWithStream j d0 a) = prj X j' d0 := by
  funext w; simp [prj, letterWithStream, h]

theorem letterWithStream_mem (j : Fin X.J) (d0 : LetterTuple X) (hd0 : d0 ∈ Slj X j) (a : SiV X) (ha : a ∈ GapLetters X) :
    letterWithStream j d0 a ∈ Slj X j := by
  refine ⟨by rw [proj_letterWithStream_self]; exact ha, fun j' hj' => ?_⟩
  rw [proj_letterWithStream_of_ne j j' hj']
  exact hd0.2 j' hj'

end WordRepresentedFamily
end G
end PadicSections
