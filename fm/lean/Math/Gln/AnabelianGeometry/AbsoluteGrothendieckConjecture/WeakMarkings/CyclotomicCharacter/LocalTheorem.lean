import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CyclotomicCharacter.Descent
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProductReduction.OpenSubgroupRestriction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Main

namespace AbsoluteGrothendieck.WeakMarkings.CyclotomicCharacter₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.WeakMarkings.CrossedProductReduction
open AbsoluteGrothendieck.NodalSurfaceGroup (res Over)
open AbsoluteGrothendieck.NodalSurfaceGroup.CircleWithSection (kerRestrictEquiv)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem isCurve1_of_equiv {G : Subgroup (padicAbsGaloisGroup p)} {A B : Type} [Group A] [TopologicalSpace A] [Group B]
    [TopologicalSpace B] (φ : A ≃* B) (hφ : Continuous φ) {ρ : G →* MulAut A} {ρ' : G →* MulAut B}
    (h : ∀ (σ : G) (v : A), φ (ρ σ v) = ρ' σ (φ v)) {g n : ℕ} {x : Fin n → B}
    (k : AbsoluteGrothendieck.L1.IsCurve1 p ρ (fun c : Fin n => φ.symm (x c)) g) : AbsoluteGrothendieck.L1.IsCurve1 p ρ' x g := by
  obtain ⟨M, i1, i2, i3, i4, i5, b, S, π, a, ε, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10⟩ := k
  refine ⟨M, i1, i2, i3, i4, i5, b, S, φ.toMonoidHom.comp π, a, ε, k1, k2, k3, hφ.comp k4, φ.surjective.comp k5,
    fun γ => φ.map_eq_one_iff.trans (k6 γ), k7, fun σ => ?_, k9, fun c => ?_⟩
  · obtain ⟨m1, m2, T, m3, m4⟩ := k8 σ
    exact ⟨m1, m2, T, m3, fun γ γ' e => (congrArg φ (m4 γ γ' e)).trans (h σ _)⟩
  · obtain ⟨O, γ, m1, m2, m3, m4⟩ := k10 c
    refine ⟨O, γ, m1, m2, ?_, m4⟩
    have m5 := φ.toMonoidHom.map_isConj m3
    rwa [show φ.toMonoidHom (φ.symm (x c)) = x c from φ.apply_symm_apply _] at m5

theorem wt_top (hWk : WeakStatement p) : WeakMarkingLocalTheorem p := by
  intro hp Γ E _ _ _ _ _ _ π g n α β x u hΓ hπ hs hP hM hU hI hW hN
  obtain ⟨U, hUo, hu⟩ := hWk hp Γ E π g n α β x u hΓ hπ hs hP hM hU hI hW hN
  have ho : IsOpen ((Γ ⊓ U : Subgroup (padicAbsGaloisGroup p)) : Set (padicAbsGaloisGroup p)) := hΓ.inter hUo
  have hle : Γ ⊓ U ≤ Γ := inf_le_left
  have := compactSpace_over_of_isOpen hπ ho
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := weak_hypotheses_restrict hπ hs hP hM hW hN ho hle
  have b7 : CrossedProductExtension.IsMarkedExtension p (res π (Γ ⊓ U)) fun c : Fin n => (kerRestrictEquiv π (Γ ⊓ U)).symm (x c) := fun c => by
    obtain ⟨f, f1, f2, f3⟩ := isWeakMarking_restrict hU hle c
    refine ⟨f, f1, f2, fun e => ?_⟩
    have k : u.comp (Subgroup.inclusion hle) (res π (Γ ⊓ U) e) = padicCyclotomicChar (res π (Γ ⊓ U) e : padicAbsGaloisGroup p) :=
      hu _ (res π (Γ ⊓ U) e).2.2
    rw [← k]
    exact f3 e
  obtain ⟨G3, s, ρ3, c1, c2, c3, c4, c5⟩ := CrossedProductExtension.cusp_section_gives_split_hypotheses p hp _ _ (res π (Γ ⊓ U)) g n _ _ _ ho b1 b2 b3 b4 b7 b5 b6
    (CrossedProductExtension.markedExtensionCuspSection_holds p hp _ _ (res π (Γ ⊓ U)) g n _ _ _ ho b1 b2 b3 b4 b7 b5 b6)
  let s' : G3 →* E := (Over π (Γ ⊓ U)).subtype.comp s
  have h1 : ∀ (σ : G3) (v : π.ker), (((MulAut.conjNormal.comp s' : G3 →* MulAut π.ker) σ v : π.ker) : E) =
      s' σ * v * (s' σ)⁻¹ := fun σ v => MulAut.conjNormal_apply _ _
  exact isCurveE_of_isCurve1_descent π hp hπ hs hP hM hU c1 (s := s') (continuous_subtype_val.comp c2) c3 h1
    (isCurve1_of_equiv p (kerRestrictEquiv π (Γ ⊓ U)) (continuous_restrictionKerEquiv π _)
      (fun σ v => Subtype.ext ((congrArg Subtype.val (c4 σ v)).trans (h1 σ (kerRestrictEquiv π (Γ ⊓ U) v)).symm)) c5)

end
end AbsoluteGrothendieck.WeakMarkings.CyclotomicCharacter₂
