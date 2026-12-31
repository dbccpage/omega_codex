import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.SplitExtensions.Twist
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.Malnormality

namespace AbsoluteGrothendieck.CrossedProductTowers.SplitExtensions
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClosedSurfaceGroups.VertexGaloisAction AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem genusZero_twist_normalizes_cusp_of_splits_atEveryPrime (hp : 2 ≤ p) (hS : AbsoluteGrothendieck.CrossedProductTowers.MarkedExtensionSplits₂ p) : AbsoluteGrothendieck.CrossedProductTowers.GenusZeroTwistNormalizesCusp p := by
  intro G1 H0 F _ _ _ _ _ _ ρ1 ρ n α β x hP hM hE c
  obtain ⟨galoisSubgroup_isOpen, hA, -, -, hmk⟩ := hE
  have hG1c : IsClosed (G1 : Set (padicAbsGaloisGroup p)) := Subgroup.isClosed_of_isOpen _ galoisSubgroup_isOpen
  have : CompactSpace G1 := isCompact_iff_compactSpace.1 hG1c.isCompact
  have := isTopologicalGroup_galoisSemidirect ρ1 hA
  have : CompactSpace (galoisSemidirect ρ1) := (semidirectHomeomorph ρ1).symm.compactSpace
  have : T2Space (galoisSemidirect ρ1) := (semidirectHomeomorph ρ1).symm.t2Space
  have : TotallyDisconnectedSpace (galoisSemidirect ρ1) := (semidirectHomeomorph ρ1).symm.totallyDisconnectedSpace
  set J := semidirectKernelEquiv ρ1 with hJdef
  have hJ : Continuous J := continuous_semidirectKernelEquiv ρ1
  have hJs : Continuous J.symm := continuous_semidirectKernelEquiv_symm ρ1
  have hsurj : Function.Surjective (galoisSemidirectRight ρ1) := fun σ => ⟨semidirectMk ρ1 1 σ, rfl⟩
  have hmk' : ∀ c : Fin n, ∃ e : Multiplicative ℤ_[p] →* (galoisSemidirectRight ρ1).ker, Continuous e ∧
      e (Multiplicative.ofAdd 1) = J (x c) ∧ ∀ γ : galoisSemidirect ρ1, ∃ t : (galoisSemidirectRight ρ1).ker, γ * J (x c) * γ⁻¹ =
        ((t * e (Multiplicative.ofAdd ((padicCyclotomicChar ((galoisSemidirectRight ρ1 γ : G1) : padicAbsGaloisGroup p) : ℤ_[p]ˣ) : ℤ_[p])) * t⁻¹ :
          (galoisSemidirectRight ρ1).ker) : galoisSemidirect ρ1) := by
    intro c
    obtain ⟨e, he, he1, het⟩ := hmk c
    refine ⟨J.toMonoidHom.comp e, hJ.comp he, by simp [he1], fun γ => ?_⟩
    obtain ⟨t, ht⟩ := het (galoisSemidirectRight ρ1 γ)
    refine ⟨J (galoisSemidirectLeft ρ1 γ * t), ?_⟩
    rw [hJdef, semidirectKernelEquiv_apply, tw_conj, semidirectAction_apply₃, ht]
    simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply, semidirectKernelEquiv_apply,
      ← map_mul, ← map_inv]
    congr 2
    group
  obtain ⟨s, hsc, hsp, hsn⟩ := hS G1 (galoisSemidirect ρ1) (galoisSemidirectRight ρ1) n (fun i => J (α i)) (fun i => J (β i))
    (fun c => J (x c)) (sr_cont ρ1) hsurj (proP_of_continuous_mulEquiv J hJ hP) (tw_mark J hJ hJs hM) hmk' hG1c c
  obtain ⟨e, he, he1, het⟩ := hmk c
  refine ⟨fun σ => galoisSemidirectLeft ρ1 (s σ), (semidirectAction ρ1).comp s, e, (continuous_galoisSemidirectLeft ρ1).comp hsc, ?_, ?_, he, he1, ?_⟩
  · intro σ τ
    show galoisSemidirectLeft ρ1 (s (σ * τ)) = _
    rw [map_mul, galoisSemidirectLeft_mul, hsp σ]
  · intro σ y
    simp only [MonoidHom.coe_comp, Function.comp_apply, semidirectAction_apply₃, hsp σ]
  · intro σ
    have hw : ((semidirectAction ρ1).comp s) σ (x c) ∈ Cyc (x c) := by
      obtain ⟨z, hz, hz'⟩ := hsn σ
      have h1 : (J (((semidirectAction ρ1).comp s) σ (x c)) : galoisSemidirect ρ1) = (z : galoisSemidirect ρ1) := by
        rw [← hz', hJdef, semidirectKernelEquiv_apply, semidirectKernelEquiv_apply, tw_conj]
        rfl
      have h2 : J (((semidirectAction ρ1).comp s) σ (x c)) = z := Subtype.ext h1
      have h3 := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_map_mem J.symm.toMonoidHom hJs hz
      simp only [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] at h3
      rw [← h2, MulEquiv.symm_apply_apply] at h3
      exact h3
    obtain ⟨t, ht⟩ := het σ
    set z0 := e (Multiplicative.ofAdd ((padicCyclotomicChar (σ : padicAbsGaloisGroup p) : ℤ_[p]ˣ) : ℤ_[p])) with hz0
    have hform : ((semidirectAction ρ1).comp s) σ (x c) = (galoisSemidirectLeft ρ1 (s σ) * t) * z0 * (galoisSemidirectLeft ρ1 (s σ) * t)⁻¹ := by
      simp only [MonoidHom.coe_comp, Function.comp_apply, semidirectAction_apply₃, hsp σ, ht]
      group
    have hz0c : z0 ∈ Cyc (x c) := by
      rw [← he1]; exact AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.padicInt_hom_mem_cyc p e he _
    have hz0n : z0 ≠ 1 := by
      intro h0
      have hx : ((semidirectAction ρ1).comp s) σ (x c) = 1 := by rw [hform, h0]; group
      have hx1 : x c = 1 := by
        have := congrArg (fun y => (((semidirectAction ρ1).comp s) σ)⁻¹ y) hx
        simpa using this
      obtain ⟨c', hc'⟩ : ∃ c' : Fin n, c' ≠ c := by
        by_contra h
        push Not at h
        have h2 := hM.2.1
        have : Fintype.card (Fin n) ≤ 1 := Fintype.card_le_one_iff.2 (fun a b => (h a).trans (h b).symm)
        simp at this; omega
      obtain ⟨T, -, hT⟩ := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_zmod_hom p hM
        (fun j => (if j = c then 1 else 0) - (if j = c' then 1 else 0)) (by simp [Finset.sum_sub_distrib])
      have := hT c
      rw [hx1, map_one] at this
      simp [hc'.symm] at this
      have h := congrArg Multiplicative.toAdd this
      simp only [toAdd_one, toAdd_ofAdd] at h
      exact zero_ne_one h
    rw [hform] at hw
    obtain ⟨-, hm⟩ := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.cusp_malnormal₂_atEveryPrime p (AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SurfaceGroupDouble.dbl_main p) hp hP hM c c _ z0 hz0n hz0c hw
    rw [hform, AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_cyc_comm hm hz0c]
    group

end

end AbsoluteGrothendieck.CrossedProductTowers.SplitExtensions
