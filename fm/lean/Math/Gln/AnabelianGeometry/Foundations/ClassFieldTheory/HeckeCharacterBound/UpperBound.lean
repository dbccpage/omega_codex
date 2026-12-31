import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.HeckeCharacterBound.RestrictionToUnits
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.KummerSelmerCount.Defs

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots
namespace HeckeUpperBound

open LocalConstantIdele

theorem bound (l : ℕ) [Fact l.Prime] {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]
    (hB : FunctionFieldBasicProperties ka K) (hF : DivisorPlaceFiniteness ka K) (M : Finset (B.HPlace ka K)) (n : ℕ) (hn : 0 < n)
    (hdeg : ∀ P ∈ M, P.deg = 1) :
    (HeckeCharacterSet l M n).Finite ∧
      Nat.card (HeckeCharacterSet l M n) ≤ n * Nat.card (PicZeroModN ka K n) * n ^ (M.card - 1) := by
  obtain ⟨h0f, h0c⟩ := UnramifiedHeckeCount.count0 hB hF l n hn
  rcases M.eq_empty_or_nonempty with rfl | ⟨v0, hv0⟩
  · exact ⟨h0f, by simpa using h0c⟩
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨γ, hγ⟩ := IsCyclic.exists_generator (α := kaˣ)
  set S := HeckeCharacterSet l M n with hSdef
  set S0 := HeckeCharacterSet l (∅ : Finset (B.HPlace ka K)) n with hyp276
  set M' := M.erase v0 with hM'
  let f : S → (M' → rootsOfUnity n (PadicAlgCl l)) := fun χ w =>
    ⟨χ.1 (localConstantIdele₂ w.1 γ), (mem_rootsOfUnity n _).2 (χ.2.2 _)⟩
  let rep : (M' → rootsOfUnity n (PadicAlgCl l)) → (Ide ka K →* (PadicAlgCl l)ˣ) := fun a =>
    if h : ∃ χ : S, f χ = a then h.choose.1 else 1
  have hrep : ∀ χ : S, rep (f χ) ∈ S ∧
      ∀ w ∈ M', rep (f χ) (localConstantIdele₂ w γ) = χ.1 (localConstantIdele₂ w γ) := by
    intro χ
    have h : ∃ χ' : S, f χ' = f χ := ⟨χ, rfl⟩
    simp only [rep, dif_pos h]
    refine ⟨h.choose.2, fun w hw => ?_⟩
    have := congrArg (fun a : M' → rootsOfUnity n (PadicAlgCl l) =>
      ((a ⟨w, hw⟩ : rootsOfUnity n (PadicAlgCl l)) : (PadicAlgCl l)ˣ)) h.choose_spec
    exact this
  let F : S → (M' → rootsOfUnity n (PadicAlgCl l)) × S0 := fun χ =>
    (f χ, ⟨χ.1 * (rep (f χ))⁻¹, HeckeUnitRestrictionBound.quot_mem l M n hn v0 hv0 hdeg γ hγ χ.1 _ χ.2
      (hrep χ).1 (fun w hw => ((hrep χ).2 w hw).symm)⟩)
  have hFi : Function.Injective F := by
    rintro a b h
    simp only [F, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have h3 := congrArg Subtype.val h2
    simp only at h3
    rw [h1] at h3
    exact Subtype.ext (mul_right_cancel h3)
  have : Finite S0 := h0f.to_subtype
  have hSf : Finite S := Finite.of_injective F hFi
  refine ⟨Set.toFinite S, ?_⟩
  have hM'c : M'.card = M.card - 1 := Finset.card_erase_of_mem hv0
  calc Nat.card S ≤ Nat.card ((M' → rootsOfUnity n (PadicAlgCl l)) × S0) :=
        Nat.card_le_card_of_injective F hFi
    _ = Nat.card (rootsOfUnity n (PadicAlgCl l)) ^ M'.card * Nat.card S0 := by
        rw [Nat.card_prod, Nat.card_fun]; simp
    _ ≤ n ^ M'.card * (n * Nat.card (PicZeroModN ka K n)) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (card_rootsOfUnity _ n) _) h0c
    _ = n * Nat.card (PicZeroModN ka K n) * n ^ (M.card - 1) := by rw [hM'c]; ring

end HeckeUpperBound

theorem heckeCharacterCountUpperBound_of (hB : Base) (hF : FunctionFieldDivisorFiniteness) : HeckeCharacterCountUpperBound := by
  intro l p _ hp hlp ka K _ _ _ _ _ hKf M n norms_le_uniformBound
  exact HeckeUpperBound.bound l (hB ka K hKf) (hF ka K hKf) M n norms_le_uniformBound.1 norms_le_uniformBound.2.2.2.1
end FunctionFieldLFunctionRoots
end G
end PadicSections
