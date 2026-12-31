import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.HeisenbergGroup.Main

noncomputable section

namespace PadicSections.G.JointEigenspace₂

open PadicSections.G.ThetaVarieties

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {M : Type} [AddCommGroup M]
  (L : IntermediateField K Ω) {G : Type} [AddCommGroup G]

def EgS (V : Submodule L (M → Ω)) (Φ : G → (M → Ω) →ₗ[L] (M → Ω)) (W : AddSubgroup G)
    (α : G → L) : Submodule L (M → Ω) where
  carrier := {v | v ∈ V ∧ ∀ a ∈ W, Φ a v = α a • v}
  add_mem' := fun {u v} hu hv => ⟨V.add_mem hu.1 hv.1, fun a ha => by
    rw [map_add, hu.2 a ha, hv.2 a ha, smul_add]⟩
  zero_mem' := ⟨V.zero_mem, fun a _ => by rw [map_zero, smul_zero]⟩
  smul_mem' := fun c v hv => ⟨V.smul_mem c hv.1, fun a ha => by
    rw [map_smul, hv.2 a ha, smul_comm]⟩

theorem finrank_EgS_mul_card_eq_finrank [IsAlgClosed L] [Finite G] (V : Submodule L (M → Ω)) [FiniteDimensional L V]
    (Φ : G → (M → Ω) →ₗ[L] (M → Ω)) (hstab : ∀ x, ∀ v ∈ V, Φ x v ∈ V)
    (hinj : ∀ x v, Φ x v = 0 → v = 0)
    (e : G → G → Lˣ) (hcard : (Nat.card G : L) ≠ 0) (hnd : ∀ a, (∀ b, e a b = 1) → a = 0)
    (hcomm : ∀ a b, ∀ v ∈ V, Φ a (Φ b v) = (e a b : L) • Φ b (Φ a v))
    (hadd : ∀ a b, ∃ c : Lˣ, ∀ v ∈ V, Φ (a + b) v = (c : L) • Φ a (Φ b v))
    (hdim : Module.finrank L V ^ 2 = Nat.card G)
    (W : AddSubgroup G) (hiso : ∀ a ∈ W, ∀ b ∈ W, e a b = 1) (α : G → L)
    (hne : EgS L V Φ W α ≠ ⊥) :
    Module.finrank L (EgS L V Φ W α) * Nat.card W = Module.finrank L V ∧
    ∀ U : Submodule L (M → Ω), U ≤ EgS L V Φ W α →
      (∀ b, (∀ a ∈ W, e a b = 1) → ∀ v ∈ U, Φ b v ∈ U) → U = ⊥ ∨ U = EgS L V Φ W α := by
  classical
  have hinj' : ∀ x, Function.Injective ((Φ x).restrict (hstab x)) := by
    intro x
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    apply Subtype.ext
    exact hinj x v (congrArg Subtype.val hv)
  let Tq : G → V ≃ₗ[L] V := fun x => LinearEquiv.ofInjectiveEndo _ (hinj' x)
  have hT : ∀ x (v : V), ((Tq x v : V) : M → Ω) = Φ x v := fun x v => rfl
  have H := heisenbergEigenspaceStatement_holds L G V e Tq hcard hnd
    (fun a b v => Subtype.ext (by rw [SetLike.val_smul, hT, hT, hT, hT]; exact hcomm a b v.1 v.2))
    (fun a b => by
      obtain ⟨c, hc⟩ := hadd a b
      exact ⟨c, fun v => Subtype.ext (by rw [SetLike.val_smul, hT, hT, hT]; exact hc v.1 v.2)⟩)
    hdim W hiso
  have hmem : ∀ v : V, v ∈ JointEigenspace₅ Tq W α ↔ (v : M → Ω) ∈ EgS L V Φ W α := by
    intro v
    constructor
    · intro hv
      refine ⟨v.2, fun a ha => ?_⟩
      have h1 := Module.End.mem_eigenspace_iff.1 ((Submodule.mem_iInf _).1
        ((Submodule.mem_iInf _).1 hv a) ha)
      have h2 := congrArg Subtype.val h1
      rw [SetLike.val_smul] at h2
      exact h2
    · intro hv
      refine (Submodule.mem_iInf _).2 fun a => (Submodule.mem_iInf _).2 fun ha => ?_
      refine Module.End.mem_eigenspace_iff.2 (Subtype.ext ?_)
      rw [SetLike.val_smul]
      exact hv.2 a ha
  have hmap : EgS L V Φ W α = (JointEigenspace₅ Tq W α).map V.subtype := by
    ext v
    constructor
    · intro hv
      exact ⟨⟨v, hv.1⟩, (hmem ⟨v, hv.1⟩).2 hv, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact (hmem w).1 hw
  have hne' : JointEigenspace₅ Tq W α ≠ ⊥ := by
    intro h0
    apply hne
    rw [hmap, h0, Submodule.map_bot]
  obtain ⟨hd, -, -, hirr⟩ := H.2 α hne'
  refine ⟨?_, fun U hU hst => ?_⟩
  · rw [hmap, LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ V.injective_subtype _).symm,
      hd]
  · have hUV : U ≤ V := fun v hv => (hU hv).1
    let U' : Submodule L V := U.comap V.subtype
    have hU' : U' ≤ JointEigenspace₅ Tq W α := fun v hv => (hmem v).2 (hU hv)
    have hUU : U'.map V.subtype = U := by
      ext v
      constructor
      · rintro ⟨w, hw, rfl⟩; exact hw
      · intro hv; exact ⟨⟨v, hUV hv⟩, hv, rfl⟩
    rcases hirr U' hU' (fun b hb => by
      rintro _ ⟨v, hv, rfl⟩
      show ((Tq b v : V) : M → Ω) ∈ U
      rw [hT]
      exact hst b hb v hv) with h0 | h0
    · left
      rw [← hUU, h0, Submodule.map_bot]
    · right
      rw [← hUU, h0, hmap]

end PadicSections.G.JointEigenspace₂

end
