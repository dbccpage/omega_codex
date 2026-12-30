import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.LimitSections.CocycleIdentities

namespace PadicSections
namespace B

section Grp
variable {F : Type} [Group F] {Γ : Type} [Group Γ]

def RebasedAction (α : Γ →* MulAut F) (c₀ : Γ → F) (h₀ : IsCocycle α c₀) : Γ →* MulAut F where
  toFun g := MulAut.conj (c₀ g) * α g
  map_one' := by
    ext f
    simp [cocycle_apply_one α c₀ h₀]
  map_mul' g h := by
    ext f
    show (MulAut.conj (c₀ (g * h)) * α (g * h)) f =
      (MulAut.conj (c₀ g) * α g * (MulAut.conj (c₀ h) * α h)) f
    simp only [MulAut.mul_apply, MulAut.conj_apply, h₀ g h, map_mul, map_inv]

theorem rebasedAction_isConjugatedByCocycle (α : Γ →* MulAut F) (c₀ : Γ → F) (h₀ : IsCocycle α c₀) :
    IsConjugatedByCocycle α (RebasedAction α c₀ h₀) c₀ := fun _ _ => rfl

def CocycleTrivialModSubgroup (α : Γ →* MulAut F) (c : Γ → F) (hc : IsCocycle α c) (V : Subgroup F) :
    Subgroup Γ where
  carrier := {g | c g ∈ V ∧ ∀ f, dev α g f ∈ V}
  one_mem' := by
    refine ⟨by rw [cocycle_apply_one α c hc]; exact V.one_mem, fun f => ?_⟩
    simp [dev]
  mul_mem' := by
    intro a b ha hb
    have st : ∀ y ∈ V, α a y ∈ V := fun y hy => by
      have := V.mul_mem hy (ha.2 y)
      simpa [dev] using this
    refine ⟨?_, fun f => ?_⟩
    · rw [hc]; exact V.mul_mem ha.1 (st _ hb.1)
    · have e : dev α (a * b) f = dev α a f * α a (dev α b f) := by
        simp only [dev, map_mul, MulAut.mul_apply, map_inv]; group
      rw [e]; exact V.mul_mem (ha.2 f) (st _ (hb.2 f))
  inv_mem' := by
    intro a ha
    have hd : ∀ f, dev α a⁻¹ f ∈ V := fun f => by
      have e : dev α a⁻¹ f = (dev α a (α a⁻¹ f))⁻¹ := by
        simp only [dev, mulAut_hom_apply_inv_apply₂, mul_inv_rev, inv_inv]
      rw [e]; exact V.inv_mem (ha.2 _)
    refine ⟨?_, hd⟩
    rw [isCocycle_apply_inv α c hc]
    have := V.mul_mem (V.inv_mem ha.1) (hd (c a)⁻¹)
    simpa [dev] using this

theorem mem_cocycleTrivialModSubgroup (α : Γ →* MulAut F) (c : Γ → F) (hc : IsCocycle α c) (V : Subgroup F) (g : Γ) : g ∈ CocycleTrivialModSubgroup α c hc V ↔ c g ∈ V ∧ ∀ f, dev α g f ∈ V :=
  Iff.rfl

theorem index_le_card_of_separates_cosets {X : Type} [Finite X] (K : Subgroup Γ) (φ : Γ → X)
    (h : ∀ a b, φ a = φ b → a⁻¹ * b ∈ K) : K.index ≤ Nat.card X := by
  have inj : Function.Injective (fun q : Γ ⧸ K => φ q.out) := by
    intro q₁ q₂ hq
    rw [← QuotientGroup.out_eq' q₁, ← QuotientGroup.out_eq' q₂]
    exact QuotientGroup.eq.mpr (h _ _ hq)
  exact Nat.card_le_card_of_injective _ inj

theorem index_cocycleTrivialModSubgroup_le (α : Γ →* MulAut F) (c : Γ → F) (hc : IsCocycle α c) (V : Subgroup F)
    [Finite (F ⧸ V)] (hst : ∀ g, ∀ f ∈ V, α g f ∈ V) :
    (CocycleTrivialModSubgroup α c hc V).index ≤ Nat.card ((F ⧸ V) × (F ⧸ V → F ⧸ V)) := by
  refine index_le_card_of_separates_cosets _ (fun g => ((c g : F ⧸ V), fun q => ((α g q.out : F) : F ⧸ V))) ?_
  intro a b hab
  simp only [Prod.mk.injEq] at hab
  obtain ⟨h1, h2⟩ := hab
  rw [QuotientGroup.eq] at h1
  have h2' : ∀ q : F ⧸ V, (α a q.out)⁻¹ * α b q.out ∈ V := fun q =>
    QuotientGroup.eq.mp (congrFun h2 q)
  have hinv : ∀ y ∈ V, α a⁻¹ y ∈ V := fun y hy => hst _ _ hy
  refine ⟨?_, fun f => ?_⟩
  · rw [hc, isCocycle_apply_inv α c hc, ← map_mul]
    exact hinv _ h1
  · obtain ⟨v, hv, hf⟩ : ∃ v ∈ V, f = (f : F ⧸ V).out * v := by
      refine ⟨((f : F ⧸ V).out)⁻¹ * f, ?_, by group⟩
      exact QuotientGroup.eq.mp (QuotientGroup.out_eq' (f : F ⧸ V))
    set q : F ⧸ V := (f : F ⧸ V)
    have e : dev α (a⁻¹ * b) f =
        α a⁻¹ ((α a v)⁻¹ * ((α a q.out)⁻¹ * α b q.out) * α b v) := by
      rw [hf]
      simp only [dev, map_mul, map_inv, MulAut.mul_apply, MulAut.inv_apply,
        MulEquiv.symm_apply_apply]
      group
    rw [e]
    refine hinv _ (V.mul_mem (V.mul_mem (V.inv_mem (hst _ _ hv)) (h2' q)) (hst _ _ hv))

end Grp
end B
end PadicSections
