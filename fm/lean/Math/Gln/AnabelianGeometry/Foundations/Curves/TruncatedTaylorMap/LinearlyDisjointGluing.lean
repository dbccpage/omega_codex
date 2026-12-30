import Mathlib

noncomputable section

open Classical TensorProduct

namespace PadicSections.G

theorem exists_algHom_iSup_extending {L0 Ω S : Type} [Field L0] [Field Ω] [Algebra L0 Ω] [CommRing S]
    [Algebra L0 S] {ι : Type} (B : ι → Subalgebra L0 Ω) (φ : ∀ i, B i →ₐ[L0] S)
    (hLD : ∀ (s : Finset ι) (j : ι), j ∉ s → (⨆ i ∈ s, B i).LinearDisjoint (B j)) :
    ∀ s : Finset ι, ∃ ψ : (⨆ i ∈ s, B i : Subalgebra L0 Ω) →ₐ[L0] S,
      ∀ i (b : B i) (h : (b : Ω) ∈ ⨆ i ∈ s, B i), i ∈ s → ψ ⟨b, h⟩ = φ i b := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have hbot : (⨆ i ∈ (∅ : Finset ι), B i) = ⊥ := by simp
    refine ⟨(Algebra.ofId L0 S).comp (((Algebra.botEquivOfInjective (algebraMap L0 Ω).injective).toAlgHom).comp
      (Subalgebra.equivOfEq _ _ hbot).toAlgHom), ?_⟩
    intro i b h hi; exact absurd hi (Finset.notMem_empty i)
  | insert j s hj ih =>
    obtain ⟨ψA, hψA⟩ := ih
    have H := hLD s j hj
    let e := H.mulMap
    have heq : (⨆ i ∈ insert j s, B i) ≤ (⨆ i ∈ s, B i) ⊔ B j := by rw [Finset.iSup_insert, sup_comm]
    let ψ' : ((⨆ i ∈ s, B i) ⊔ B j : Subalgebra L0 Ω) →ₐ[L0] S :=
      (Algebra.TensorProduct.lift ψA (φ j) (fun _ _ => Commute.all _ _)).comp e.symm.toAlgHom
    have claimJ : ∀ (b : B j) (h : (b : Ω) ∈ (⨆ i ∈ s, B i) ⊔ B j), ψ' ⟨b, h⟩ = φ j b := by
      intro b h
      have hb : (⟨b, h⟩ : ((⨆ i ∈ s, B i) ⊔ B j : Subalgebra L0 Ω)) = e (1 ⊗ₜ b) := by
        apply Subtype.ext; simp [e]
      rw [hb]
      simp [ψ']
    have claimA : ∀ (a : (⨆ i ∈ s, B i : Subalgebra L0 Ω)) (h : (a : Ω) ∈ (⨆ i ∈ s, B i) ⊔ B j),
        ψ' ⟨a, h⟩ = ψA a := by
      intro a h
      have hb : (⟨a, h⟩ : ((⨆ i ∈ s, B i) ⊔ B j : Subalgebra L0 Ω)) = e (a ⊗ₜ 1) := by
        apply Subtype.ext; simp [e]
      rw [hb]
      simp [ψ']
    refine ⟨ψ'.comp (Subalgebra.inclusion heq), ?_⟩
    intro i b h hi
    show ψ' ⟨b, heq h⟩ = φ i b
    by_cases hij : i = j
    · subst hij; exact claimJ b _
    · have his : i ∈ s := (Finset.mem_insert.mp hi).resolve_left hij
      have hbA : (b : Ω) ∈ ⨆ i ∈ s, B i := (le_iSup₂ (f := fun i (_ : i ∈ s) => B i) i his) b.2
      rw [claimA ⟨b, hbA⟩ (heq h)]
      exact hψA i b hbA his

end PadicSections.G
