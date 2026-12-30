import Mathlib.FieldTheory.Galois.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
set_option autoImplicit false
open IntermediateField
noncomputable section
namespace ArtinGaloisProofs.chainAb

variable {Ω : Type} [Field Ω] [Algebra ℚ Ω]

def IsPrimeDegreeGaloisStep₅ (A B : IntermediateField ℚ Ω) : Prop := ∃ (h : A ≤ B), FiniteDimensional ℚ B ∧
  (letI := (IntermediateField.inclusion h).toRingHom.toAlgebra; IsGalois A B ∧ (Module.finrank A B).Prime)

theorem fd_of_le {M B : IntermediateField ℚ Ω} (h : M ≤ B) [FiniteDimensional ℚ B] :
    FiniteDimensional ℚ M :=
  FiniteDimensional.of_injective (IntermediateField.inclusion h).toLinearMap
    (IntermediateField.inclusion h).injective

set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem ab_refine : ∀ (d : ℕ) (A B : IntermediateField ℚ Ω) (h : A ≤ B),
    letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
    FiniteDimensional A B → FiniteDimensional ℚ B → IsGalois A B → (∀ a b : B ≃ₐ[A] B, a * b = b * a) →
      Module.finrank A B = d → Relation.ReflTransGen IsPrimeDegreeGaloisStep₅ A B := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro A B h
    let _ : Algebra A B := (IntermediateField.inclusion h).toRingHom.toAlgebra
    intro hf hfQ hg hc hd
    by_cases h1 : d = 1
    · subst h1
      have hs := (finrank_eq_one_iff_of_nonzero' (1 : B) one_ne_zero).1 hd
      have hBA : B ≤ A := by
        intro x hx
        obtain ⟨a, ha⟩ := hs ⟨x, hx⟩
        rw [Algebra.smul_def, mul_one] at ha
        have := congrArg Subtype.val ha
        change (a : Ω) = x at this
        exact this ▸ a.2
      exact le_antisymm h hBA ▸ Relation.ReflTransGen.refl
    · obtain ⟨l, hl, c, hcd⟩ := Nat.exists_prime_and_dvd h1
      have _ : Fact l.Prime := ⟨hl⟩
      have hcard : Nat.card (B ≃ₐ[A] B) = d := by
        rw [← hd]; exact IsGalois.card_aut_eq_finrank A B
      obtain ⟨g, hgo⟩ := exists_prime_orderOf_dvd_card' (G := B ≃ₐ[A] B) l (by rw [hcard, hcd]; exact dvd_mul_right l c)
      let H : Subgroup (B ≃ₐ[A] B) := Subgroup.zpowers g
      have hH : Nat.card H = l := by rw [Nat.card_zpowers, hgo]
      have hn : H.Normal := ⟨fun n hn k => by rw [hc k n, mul_inv_cancel_right]; exact hn⟩
      let M : IntermediateField A B := IntermediateField.fixedField H
      have hMB : Module.finrank M B = l := by
        rw [IntermediateField.finrank_fixedField_eq_card, hH]
      have gAM : IsGalois A M := inferInstance
      obtain ⟨Mf, hMf⟩ : ∃ Mf : IntermediateField ℚ Ω, Mf = IntermediateField.lift (M.restrictScalars ℚ) := ⟨_, rfl⟩
      have memMf : ∀ x : B, (x : Ω) ∈ Mf ↔ x ∈ M := fun x => by
        subst hMf; exact IntermediateField.mem_lift x
      have hMfB : Mf ≤ B := hMf ▸ IntermediateField.lift_le _
      have hAMf : A ≤ Mf := fun x hx => (memMf ⟨x, h hx⟩).2 (M.algebraMap_mem ⟨x, hx⟩)
      let _ : Algebra A Mf := (IntermediateField.inclusion hAMf).toRingHom.toAlgebra
      let _ : Algebra Mf B := (IntermediateField.inclusion hMfB).toRingHom.toAlgebra
      have : IsScalarTower A Mf B := IsScalarTower.of_algebraMap_eq fun x => Subtype.ext (by rfl)
      let e : M ≃ₐ[A] Mf := AlgEquiv.ofBijective
        ({ toFun := fun x => ⟨((x : B) : Ω), (memMf x.1).2 x.2⟩
           map_one' := by rfl
           map_mul' := fun _ _ => by rfl
           map_zero' := by rfl
           map_add' := fun _ _ => by rfl
           commutes' := fun _ => by rfl } : M →ₐ[A] Mf)
        ⟨fun x y hxy => Subtype.ext (Subtype.ext (congrArg (fun z : Mf => (z : Ω)) hxy)),
         fun y => ⟨⟨⟨y.1, hMfB y.2⟩, (memMf ⟨y.1, hMfB y.2⟩).1 y.2⟩, Subtype.ext rfl⟩⟩
      have gM : IsGalois A Mf := IsGalois.of_algEquiv e
      have fM : Module.finrank A Mf = Module.finrank A M := e.toLinearEquiv.finrank_eq.symm
      have gB : IsGalois Mf B := IsGalois.tower_top_of_isGalois A Mf B
      have dMf : FiniteDimensional ℚ Mf := fd_of_le hMfB
      have dM : FiniteDimensional A Mf := e.toLinearEquiv.finiteDimensional
      have e1 : Module.finrank A Mf * Module.finrank Mf B = d :=
        hd ▸ Module.finrank_mul_finrank A Mf B
      have e2 : Module.finrank A M * Module.finrank M B = d :=
        hd ▸ Module.finrank_mul_finrank A M B
      have hl0 : 0 < l := hl.pos
      have hAMpos : 0 < Module.finrank A M := Module.finrank_pos
      have hfB : Module.finrank Mf B = l := by
        rw [fM, hMB] at *
        exact Nat.eq_of_mul_eq_mul_left hAMpos (e1.trans e2.symm)
      have lt1 : Module.finrank A Mf < d := by
        rw [← e1, hfB]; exact lt_mul_of_one_lt_right (fM ▸ hAMpos) hl.one_lt
      have cM : ∀ a b : Mf ≃ₐ[A] Mf, a * b = b * a := by
        intro a b
        obtain ⟨a', rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := A) (K₁ := Mf) (E := B) a
        obtain ⟨b', rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := A) (K₁ := Mf) (E := B) b
        rw [← map_mul, ← map_mul, hc]
      exact Relation.ReflTransGen.tail (ih _ lt1 A Mf hAMf dM dMf gM cM rfl) ⟨hMfB, hfQ, gB, hfB ▸ hl⟩

end ArtinGaloisProofs.chainAb
