import Mathlib
import Gln.AnabelianGeometry.Foundations.FrobeniusConjugacy

namespace PadicSections.G

open Polynomial

private theorem finEmbPow_range_le {E F : Type} [Field E] [Field F] [Fintype F]
    (φ ψ : F →+* E) : ψ.range ≤ φ.range := by
  classical
  rintro _ ⟨c, rfl⟩
  by_contra hc
  set q := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card
  set P : E[X] := X ^ q - X
  have hP : P ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero E hq
  have hroot : ∀ x : F, φ x ∈ P.roots ∧ ψ x ∈ P.roots := by
    intro x
    have hx : x ^ q = x := FiniteField.pow_card x
    refine ⟨?_, ?_⟩ <;> rw [mem_roots hP] <;> simp [P, ← map_pow, hx]
  have hnot : ψ c ∉ Finset.univ.image φ := by
    intro h
    obtain ⟨d, -, hd⟩ := Finset.mem_image.mp h
    exact hc ⟨d, hd⟩
  have hsub : insert (ψ c) (Finset.univ.image φ) ⊆ P.roots.toFinset := by
    intro y hy
    rw [Finset.mem_insert] at hy
    rw [Multiset.mem_toFinset]
    rcases hy with rfl | hy
    · exact (hroot c).2
    · obtain ⟨d, -, rfl⟩ := Finset.mem_image.mp hy
      exact (hroot d).1
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ φ.injective,
    Finset.card_univ] at h1
  have h2 := (Multiset.toFinset_card_le P.roots).trans (card_roots' P)
  rw [FiniteField.X_pow_card_sub_X_natDegree_eq E hq] at h2
  omega

theorem ConjugationAuxiliaryProofs.finiteFieldEmbeddingsFrobenius_holds : PadicSections.G.LevelZeroConjugationFacts.FiniteFieldEmbeddingsFrobenius := by
  intro p _ A E _ _ _ _ F _ φ ψ
  classical
  let : Fintype F := Fintype.ofFinite F
  let : Algebra (ZMod p) F := ZMod.algebra F p
  have hle := finEmbPow_range_le φ ψ
  let eφ : F ≃+* φ.range :=
    RingEquiv.ofBijective φ.rangeRestrict ⟨fun a b h => φ.injective (congrArg Subtype.val h),
      RingHom.rangeRestrict_surjective φ⟩
  let σ : F →+* F := (eφ.symm : φ.range →+* F).comp ((Subring.inclusion hle).comp ψ.rangeRestrict)
  have hσ : ∀ c, φ (σ c) = ψ c := by
    intro c
    have : eφ (σ c) = Subring.inclusion hle (ψ.rangeRestrict c) := by
      simp [σ]
    exact congrArg Subtype.val this
  have hcomm : ∀ r : ZMod p, σ (algebraMap (ZMod p) F r) = algebraMap (ZMod p) F r := by
    intro r
    have : σ.comp (algebraMap (ZMod p) F) = algebraMap (ZMod p) F := Subsingleton.elim _ _
    exact congrArg (fun f : ZMod p →+* F => f r) this
  let σA : F →ₐ[ZMod p] F := { σ with commutes' := hcomm }
  obtain ⟨n, hn⟩ := (FiniteField.bijective_frobeniusAlgHom_pow (ZMod p) F).2 σA
  refine ⟨n.1, fun c => ?_⟩
  have h3 : σ c = c ^ (p ^ n.1) := by
    have := congrArg (fun f : F →ₐ[ZMod p] F => f c) hn
    simp only [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate, ZMod.card] at this
    exact this.symm
  rw [← hσ, h3, map_pow]

end PadicSections.G
