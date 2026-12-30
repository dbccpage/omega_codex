import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LogarithmicDifferentialPTorsion.LinearFunctionalForm
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LogarithmicDifferentialPTorsion.LinearExtension

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def LinearDisjointWitness : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic →
  ∀ T : ThetaVarietyData K Ω, C.IsJacobianOf (k0 K k Ω) T → T.IsThetaVariety p k C.g → ∀ a : T.M, T.Gen C.g (k0 K k Ω) a →
  ∀ (l : Ω →ₗ[↥(k0 K k Ω ⊔ T.fl (p • a))] ↥(k0 K k Ω ⊔ T.fl (p • a))) (N : ℕ) (B : Fin N → Fin p → T.M) (X₀ : T.M) (r : Fin N → Ω),
    T8d T p (k0 K k Ω) a B X₀ r → (∀ i, l (r i) = 0) →
    ∃ (M₀ L : Subfield Ω) (υ : Ω) (S : Set Ω),
      (∀ x ∈ (k0 K k Ω ⊔ T.fl (p • a)), x ∈ M₀ ∧ x ∈ L) ∧
      (∀ c ∈ (k0 K k Ω ⊔ IntermediateField.adjoin K {x : Ω | ∃ c ∈ T.fl a, x = c ^ p}), c ∈ L) ∧
      (∀ (ι : Type) (v : ι → Ω), (∀ i, v i ∈ L) →
        LinearIndependent (k0 K k Ω ⊔ T.fl (p • a)).toSubfield v → LinearIndependent M₀ v) ∧
      υ ≠ 0 ∧
      (∀ s ∈ S, ∃ (n : ℕ) (μ c : Fin n → Ω), (∀ j, μ j ∈ M₀ ∧ c j ∈ L) ∧
          s * υ = ∑ j, μ j * c j ∧ ∑ j, μ j * (l (c j) : Ω) = 0) ∧
      ∀ c ∈ (k0 K k Ω ⊔ IntermediateField.adjoin K {x : Ω | ∃ c ∈ T.fl a, x = c ^ p}),
        c / υ ∈ Submodule.span M₀ S

theorem W_of_W2 (hW2 : LinearDisjointWitness) : LinearExtensionWitness := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC T hJ hOK a hG l N B X₀ r hd hl
  obtain ⟨M₀, L, υ, S, hF, hL1, hLD, hυ, hvan, hspan⟩ :=
    hW2 p K k Ω hp hU C hC T hJ hOK a hG l N B X₀ r hd hl
  let F := (k0 K k Ω ⊔ T.fl (p • a))
  let F' : Subfield Ω := F.toSubfield
  have hFM : F' ≤ M₀ := fun x hx => (hF x hx).1
  let V : Submodule F' Ω :=
    { carrier := (L : Set Ω)
      add_mem' := fun hx hy => L.add_mem hx hy
      zero_mem' := L.zero_mem
      smul_mem' := fun f x hx => by
        rw [Subfield.smul_def]; exact L.mul_mem (hF f f.2).2 hx }
  let lV : V →ₗ[F'] Ω :=
    { toFun := fun x => ((l (x : Ω) : F) : Ω)
      map_add' := fun x y => by simp
      map_smul' := fun f x => by
        let f' : F := ⟨f, f.2⟩
        have e : ((f • x : V) : Ω) = f' • (x : Ω) := by
          simp [Subfield.smul_def, f', IntermediateField.smul_def]
        simp only [e, map_smul, RingHom.id_apply]
        simp [f', Subfield.smul_def] }
  obtain ⟨A, Λ, hext⟩ := exists_linear_extension_of_linearIndependent F' M₀ hFM V lV (fun ι v hv hi => hLD ι v hv hi)
  refine ⟨M₀, A, Λ, υ, S, ?_, hυ, ?_, hspan⟩
  · intro c hc
    obtain ⟨h, e⟩ := hext ⟨c, hL1 c hc⟩
    exact ⟨h, by simpa [lV] using e⟩
  · intro s hs
    obtain ⟨n, μ, c, hμc, hsum, hz⟩ := hvan s hs
    have hcA : ∀ j, ∃ h : c j ∈ A, Λ ⟨c j, h⟩ = ((l (c j) : F) : Ω) := fun j =>
      hext ⟨c j, (hμc j).2⟩
    choose hA hΛ using hcA
    let t : A := ∑ j, (⟨μ j, (hμc j).1⟩ : M₀) • (⟨c j, hA j⟩ : A)
    have ht : (t : Ω) = s * υ := by
      rw [hsum]; simp [t, Subfield.smul_def]
    refine ⟨ht ▸ t.2, ?_⟩
    have : (⟨s * υ, ht ▸ t.2⟩ : A) = t := Subtype.ext ht.symm
    rw [this]
    simp only [t, map_sum, map_smul, hΛ]
    simpa [Subfield.smul_def] using hz

theorem t8a_of_W2 (hW2 : LinearDisjointWitness) : T8a := logDifferentialPTorsion_of_linearExtensionWitness (W_of_W2 hW2)

end PadicSections.G.Mv
