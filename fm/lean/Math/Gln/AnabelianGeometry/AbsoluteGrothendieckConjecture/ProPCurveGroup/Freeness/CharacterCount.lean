import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupPTorsion

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def fr_L (F : Type) [Group F] [TopologicalSpace F] : Submodule (ZMod p) (F → ZMod p) where
  carrier := {f | (∀ a b : F, f (a * b) = f a + f b) ∧ IsLocallyConstant f}
  add_mem' := fun {f g} hf hg => ⟨fun a b => by simp only [Pi.add_apply, hf.1, hg.1]; ring, hf.2.add hg.2⟩
  zero_mem' := ⟨fun a b => by simp, IsLocallyConstant.const 0⟩
  smul_mem' := fun c {f} hf => ⟨fun a b => by simp only [Pi.smul_apply, smul_eq_mul, hf.1]; ring,
    (hf.2.comp (fun z : ZMod p => c • z) : IsLocallyConstant ((fun z : ZMod p => c • z) ∘ f))⟩

theorem fr_L_one {F : Type} [Group F] [TopologicalSpace F] {f : F → ZMod p} (hf : f ∈ fr_L p F) : f 1 = 0 := by
  have h := hf.1 1 1
  rw [mul_one] at h
  linear_combination -h

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : Type} [Field M] [Algebra (RatFunc k) M]
  [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]
  {Ω : Type} [Field Ω] [Algebra M Ω] [IsAlgClosure M Ω]

theorem fr_bound {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] {π : (Ω ≃ₐ[M] Ω) →* F} {S : Finset (Place k M)} (hπ : Grp p S π)
    (hS : S.Nonempty) (T : Finset (F → ZMod p)) (hT : ∀ f ∈ T, f ∈ fr_L p F) :
    ∃ d : ℕ, d + 1 ≤ 2 * gen k M + S.card ∧ T.card ≤ p ^ d := by
  classical
  haveI : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  haveI : IsSepClosure M Ω := IsSepClosure.of_isAlgClosure_of_perfectField M Ω
  haveI : IsGalois M Ω := inferInstance
  let φ : (F → ZMod p) → ((Ω ≃ₐ[M] Ω) →* Multiplicative (ZMod p)) := fun f =>
    if h : f ∈ fr_L p F then
      (MonoidHom.mk' (fun y => Multiplicative.ofAdd (f y)) (fun a b => by rw [h.1, ofAdd_add])).comp π
    else 1
  have hφ : ∀ f ∈ fr_L p F, ∀ γ, φ f γ = Multiplicative.ofAdd (f (π γ)) := fun f hf γ => by
    simp only [φ, dif_pos hf]
    rfl
  have hinj : Set.InjOn φ T := by
    intro f hf g hg hfg
    funext y
    obtain ⟨γ, rfl⟩ := hπ.2.1 y
    have h1 := DFunLike.congr_fun hfg γ
    rw [hφ f (hT f hf), hφ g (hT g hg)] at h1
    exact Multiplicative.ofAdd.injective h1
  obtain ⟨d, hd, hc⟩ := AbsoluteGrothendieck.ClassGroupPTorsion.card_unramified_characters_le_pow (AbsoluteGrothendieck.ClassGroupPTorsion.w79_Kum p k M) S hS (T.image φ) (fun χ hχ => by
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hχ
    have hfL := hT f hf
    refine ⟨?_, fun V hV O hO δ hδ => ?_⟩
    · have h1 : IsLocallyConstant (φ f) := by
        have h2 : IsLocallyConstant (fun γ => Multiplicative.ofAdd (f (π γ))) :=
          (hfL.2.comp Multiplicative.ofAdd).comp_continuous hπ.1
        have h3 : (φ f : (Ω ≃ₐ[M] Ω) → Multiplicative (ZMod p)) = fun γ => Multiplicative.ofAdd (f (π γ)) :=
          funext (hφ f hfL)
        rw [h3]
        exact h2
      exact h1.isOpen_fiber 1
    · have h1 : π δ = 1 := (hπ.2.2 δ).2 fun N _ _ _ hN => hN V O δ hV ⟨hO, hδ⟩
      rw [hφ f hfL, h1, fr_L_one p hfL, ofAdd_zero])
  exact ⟨d, hd, (Finset.card_image_of_injOn hinj).symm ▸ hc⟩

end
end AbsoluteGrothendieck.CurveSurfaceGroup
