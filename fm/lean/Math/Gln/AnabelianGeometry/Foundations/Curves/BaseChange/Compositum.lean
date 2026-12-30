import Gln.AnabelianGeometry.Foundations.Curves.BaseChange.Defs

noncomputable section
open scoped Classical
open IntermediateField Polynomial

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂
namespace Compositum₂

variable (k κ : Type) [Field k] [Field κ] [Algebra k κ]

abbrev RatFuncAlgClosure₂ := AlgebraicClosure (RatFunc κ)

def VariableInAlgClosure : RatFuncAlgClosure₂ κ := algebraMap (RatFunc κ) (RatFuncAlgClosure₂ κ) RatFunc.X

theorem transcendental_Xo : Transcendental κ (VariableInAlgClosure κ) := by
  unfold VariableInAlgClosure
  rw [transcendental_algebraMap_iff (algebraMap (RatFunc κ) (RatFuncAlgClosure₂ κ)).injective]
  exact RatFunc.transcendental_X

theorem transcendental_Xo_base : Transcendental k (VariableInAlgClosure κ) := by
  intro h
  exact transcendental_Xo κ (h.tower_top κ)

theorem tower : IsScalarTower k κ (RatFuncAlgClosure₂ κ) := inferInstance


section main
variable {k L κ : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [Field κ] [IsAlgClosed κ] [Algebra k κ]

def ratFuncToAlgClosure : RatFunc k →ₐ[k] RatFuncAlgClosure₂ κ :=
  RatFunc.liftAlgHom (Polynomial.aeval (VariableInAlgClosure κ)) (by
    intro p hp
    simp only [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero] at hp ⊢
    intro h0
    exact transcendental_Xo_base k κ ⟨p, hp, h0⟩)

theorem ratFuncToAlgClosure_X : ratFuncToAlgClosure (k := k) (κ := κ) RatFunc.X = VariableInAlgClosure κ := by
  rw [← RatFunc.algebraMap_X, ← div_one (algebraMap k[X] (RatFunc k) X), ← map_one (algebraMap k[X] (RatFunc k)),
    ratFuncToAlgClosure, RatFunc.liftAlgHom_apply_div]
  simp

end main

section sig
variable {k L κ : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [Field κ] [IsAlgClosed κ] [Algebra k κ]
variable (κ) in
def adjoinTranscendentalToAlgClosure (x : L) (hx : Transcendental k x) : k⟮x⟯ →ₐ[k] RatFuncAlgClosure₂ κ :=
  (ratFuncToAlgClosure (k := k) (κ := κ)).comp (RatFunc.algEquivOfTranscendental x hx).symm.toAlgHom

variable (κ) in
def sig (x : L) (hx : Transcendental k x) (halg : Algebra.IsAlgebraic k⟮x⟯ L) : L →+* RatFuncAlgClosure₂ κ :=
  letI : Algebra k⟮x⟯ (RatFuncAlgClosure₂ κ) := (adjoinTranscendentalToAlgClosure κ x hx).toRingHom.toAlgebra
  (IsAlgClosed.lift (M := RatFuncAlgClosure₂ κ) (R := k⟮x⟯) (S := L)).toRingHom

theorem sig_sub (x : L) (hx : Transcendental k x) (halg : Algebra.IsAlgebraic k⟮x⟯ L) (m : k⟮x⟯) :
    sig κ x hx halg (algebraMap k⟮x⟯ L m) = adjoinTranscendentalToAlgClosure κ x hx m := by
  letI : Algebra k⟮x⟯ (RatFuncAlgClosure₂ κ) := (adjoinTranscendentalToAlgClosure κ x hx).toRingHom.toAlgebra
  exact (IsAlgClosed.lift (M := RatFuncAlgClosure₂ κ) (R := k⟮x⟯) (S := L)).commutes m

theorem sig_k (x : L) (hx : Transcendental k x) (halg : Algebra.IsAlgebraic k⟮x⟯ L) (a : k) :
    sig κ x hx halg (algebraMap k L a) = algebraMap κ (RatFuncAlgClosure₂ κ) (algebraMap k κ a) := by
  have h := sig_sub (κ := κ) x hx halg (algebraMap k k⟮x⟯ a)
  rw [← IsScalarTower.algebraMap_apply] at h
  rw [h, adjoinTranscendentalToAlgClosure, AlgHom.comp_apply, AlgHom.commutes, AlgHom.commutes, ← IsScalarTower.algebraMap_apply]

theorem sig_x (x : L) (hx : Transcendental k x) (halg : Algebra.IsAlgebraic k⟮x⟯ L) :
    sig κ x hx halg x = VariableInAlgClosure κ := by
  have h := sig_sub (κ := κ) x hx halg (AdjoinSimple.gen k x)
  rw [AdjoinSimple.algebraMap_gen] at h
  rw [h, adjoinTranscendentalToAlgClosure, AlgHom.comp_apply]
  simp [ratFuncToAlgClosure_X]

end sig

section fld
variable {k L κ : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [Field κ] [IsAlgClosed κ] [Algebra k κ]

variable (κ) in
def Fld (x : L) (hx : Transcendental k x) (halg : Algebra.IsAlgebraic k⟮x⟯ L) (S : Finset L) :
    IntermediateField κ (RatFuncAlgClosure₂ κ) :=
  IntermediateField.adjoin κ (sig κ x hx halg '' (S : Set L))

theorem sig_mem (x : L) (hx : Transcendental k x) (halg : Algebra.IsAlgebraic k⟮x⟯ L) (S : Finset L)
    (hS : IntermediateField.adjoin k (S : Set L) = ⊤) (l : L) : sig κ x hx halg l ∈ Fld κ x hx halg S := by
  let K' : IntermediateField k L :=
    { (Fld κ x hx halg S).toSubfield.comap (sig κ x hx halg) with
      algebraMap_mem' := fun a => by
        show sig κ x hx halg (algebraMap k L a) ∈ Fld κ x hx halg S
        rw [sig_k]
        exact IntermediateField.algebraMap_mem _ _ }
  have hle : IntermediateField.adjoin k (S : Set L) ≤ K' :=
    IntermediateField.adjoin_le_iff.2 (fun s hs => IntermediateField.subset_adjoin _ _ ⟨s, hs, rfl⟩)
  have hl : l ∈ IntermediateField.adjoin k (S : Set L) := by rw [hS]; trivial
  exact hle hl

variable (κ) in
def embeddingToCompositum₃ (x : L) (hx : Transcendental k x) (halg : Algebra.IsAlgebraic k⟮x⟯ L) (S : Finset L)
    (hS : IntermediateField.adjoin k (S : Set L) = ⊤) : L →+* Fld κ x hx halg S :=
  (sig κ x hx halg).codRestrict (Fld κ x hx halg S) (sig_mem x hx halg S hS)

end fld

section top
variable {κ : Type} [Field κ]

theorem adj_pre_top {Ω : Type} [Field Ω] [Algebra κ Ω] (T : Set Ω) :
    Subfield.closure (Set.range (algebraMap κ (IntermediateField.adjoin κ T)) ∪
      (((↑) : IntermediateField.adjoin κ T → Ω) ⁻¹' T)) = ⊤ := by
  set E := IntermediateField.adjoin κ T
  rw [eq_top_iff]
  intro z _
  have hsub : Subfield.closure (Set.range (algebraMap κ Ω) ∪ T) ≤
      (Subfield.closure (Set.range (algebraMap κ E) ∪ (((↑) : E → Ω) ⁻¹' T))).map E.toSubfield.subtype := by
    rw [RingHom.map_field_closure]
    apply Subfield.closure_mono
    rintro w (⟨c, rfl⟩ | hw)
    · exact ⟨algebraMap κ E c, Or.inl ⟨c, rfl⟩, rfl⟩
    · exact ⟨⟨w, IntermediateField.subset_adjoin _ _ hw⟩, Or.inr hw, rfl⟩
  obtain ⟨w, hw, hwz⟩ := hsub z.2
  have : w = z := Subtype.ext hwz
  rw [← this]; exact hw

end top

end Compositum₂
end FunctionFieldLFunctionRoots₂
end G
end PadicSections
