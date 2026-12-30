import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.GenericTower.Basic

noncomputable section

namespace PadicSections
namespace G

open B

section Res

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

theorem normal_twT₂ (S : Set (HPlace k L)) : Normal L (twT k L A l S) := by
  unfold twT
  have : ∀ E : {E : IntermediateField L A // FiniteDimensional L E ∧ IsGalois L E ∧
      (∃ a : ℕ, Module.finrank L E = l ^ a) ∧ twUnramOff k L A S E}, Normal L E.1 :=
    fun E => by have := E.2.2.1; infer_instance
  exact IntermediateField.normal_iSup L A _

theorem twUnramOff_mono₂ {S S₁ : Set (HPlace k L)} (h : S ⊆ S₁) {E : IntermediateField L A}
    (hE : twUnramOff k L A S E) : twUnramOff k L A S₁ E := by
  intro W hW hk hno
  refine hE W hW hk ?_
  rintro ⟨V, hV, e⟩
  exact hno ⟨V, h hV, e⟩

theorem twT_mono₄ {S S₁ : Set (HPlace k L)} (h : S ⊆ S₁) :
    twT k L A l S ≤ twT k L A l S₁ := by
  unfold twT
  refine iSup_le fun E => ?_
  let E' : {E : IntermediateField L A // FiniteDimensional L E ∧ IsGalois L E ∧
      (∃ a : ℕ, Module.finrank L E = l ^ a) ∧ twUnramOff k L A S₁ E} :=
    ⟨E.1, E.2.1, E.2.2.1, E.2.2.2.1, twUnramOff_mono₂ h E.2.2.2.2⟩
  exact le_iSup_of_le (f := fun E : {E : IntermediateField L A // FiniteDimensional L E ∧
      IsGalois L E ∧ (∃ a : ℕ, Module.finrank L E = l ^ a) ∧ twUnramOff k L A S₁ E} => E.1)
    E' le_rfl

theorem exists_towerGaloisGroup_restrict {S S₁ : Set (HPlace k L)} (h : S ⊆ S₁) (σ : towerGaloisGroup₂ k L A l S₁) :
    ∃ g : towerGaloisGroup₂ k L A l S, ∀ (y : A) (hp : y ∈ twT k L A l S₁) (hy : y ∈ twT k L A l S),
      ((σ ⟨y, hp⟩ : twT k L A l S₁) : A) = g ⟨y, hy⟩ := by
  have := normal_twT₂ (A := A) (l := l) S
  let f : twT k L A l S →ₐ[L] A :=
    (twT k L A l S₁).val.comp (σ.toAlgHom.comp (IntermediateField.inclusion (twT_mono₄ h)))
  have hr : f.fieldRange = twT k L A l S := AlgHom.fieldRange_of_normal f
  have hmem : ∀ x : twT k L A l S, f x ∈ twT k L A l S := fun x =>
    hr.le (AlgHom.mem_fieldRange.2 ⟨x, rfl⟩)
  let g0 : twT k L A l S →ₐ[L] twT k L A l S := f.codRestrict (twT k L A l S).toSubalgebra hmem
  have hg0 : ∀ x, ((g0 x : twT k L A l S) : A) = f x := fun x => rfl
  have hinj : Function.Injective g0 := g0.toRingHom.injective
  have hsurj : Function.Surjective g0 := by
    intro z
    obtain ⟨x, hx⟩ := AlgHom.mem_fieldRange.1 (hr.ge z.2)
    exact ⟨x, Subtype.ext ((hg0 x).trans hx)⟩
  have hbij : Function.Bijective g0 := ⟨hinj, hsurj⟩
  refine ⟨AlgEquiv.ofBijective g0 hbij, fun y hp hy => ?_⟩
  have e : (AlgEquiv.ofBijective g0 hbij) ⟨y, hy⟩ = g0 ⟨y, hy⟩ := AlgEquiv.ofBijective_apply _ _ _
  rw [e, hg0]
  have e2 : (⟨y, hp⟩ : twT k L A l S₁) = IntermediateField.inclusion (twT_mono₄ h) ⟨y, hy⟩ := Subtype.ext rfl
  rw [e2]
  rfl

end Res

section Symm

variable {k L A k' L' A' : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] {l : ℕ}

theorem towerIsoLiesOver_refl {S : Set (HPlace k L)} {S' : Set (HPlace k' L')}
    (b : towerGaloisGroup₂ k L A l S ≃ₜ* towerGaloisGroup₂ k' L' A' l S') : towerIsoLiesOver b b := by
  intro gp g hg y hp h
  have e : gp = g := AlgEquiv.ext fun z => Subtype.ext (hg z.1 z.2 z.2)
  subst e
  rfl

theorem towerIsoLiesOver_symm {S S₁ : Set (HPlace k L)} {S' S₁' : Set (HPlace k' L')}
    (h : S ⊆ S₁) (h' : S' ⊆ S₁') (a : towerGaloisGroup₂ k L A l S₁ ≃ₜ* towerGaloisGroup₂ k' L' A' l S₁')
    (b : towerGaloisGroup₂ k L A l S ≃ₜ* towerGaloisGroup₂ k' L' A' l S') (hab : towerIsoLiesOver a b) :
    towerIsoLiesOver a.symm b.symm := by
  intro hp hh hag y hy₁ hy
  obtain ⟨g₀, hg₀⟩ := exists_towerGaloisGroup_restrict h (a.symm hp)
  have hb : b g₀ = hh := by
    refine AlgEquiv.ext fun z => Subtype.ext ?_
    have e1 := hab (a.symm hp) g₀ hg₀ z.1 (twT_mono₄ h' z.2) z.2
    rw [ContinuousMulEquiv.apply_symm_apply] at e1
    calc ((b g₀ z : twT k' L' A' l S') : A') = hp ⟨z.1, twT_mono₄ h' z.2⟩ := e1.symm
      _ = hh ⟨z.1, z.2⟩ := hag z.1 _ z.2
  have hb' : b.symm hh = g₀ := by rw [← hb]; exact ContinuousMulEquiv.symm_apply_apply b g₀
  rw [hb']
  exact hg₀ y hy₁ hy

end Symm

end G
end PadicSections

end
