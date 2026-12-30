import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.InertiaExtension.EigenfunctionRelations

namespace AbsoluteGrothendieck.ClosedSurfaceGroups.InertiaExtension
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClosedSurfaceGroups
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {G F : Type} [Group G] [TopologicalSpace G] [Group F] [TopologicalSpace F]

theorem polynomialDegreeTwo_comp_hom (q : G →* F) (hq : Continuous q) {f : F → ℂ_[p]} (hf : vanishesOnAugmentationCube p f) :
    vanishesOnAugmentationCube p (fun v => f (q v)) :=
  ⟨hf.1.comp hq, by show f (q 1) = 0; rw [map_one]; exact hf.2.1, fun u v w => by
    simp only [map_mul]; exact hf.2.2 _ _ _⟩

theorem polynomialDegreeTwo_sum_mul {n : ℕ} (d : Fin n → ℂ_[p]) (ψ : Fin n → G → ℂ_[p])
    (h : ∀ i, vanishesOnAugmentationCube p (ψ i)) : vanishesOnAugmentationCube p (fun v => ∑ i, d i * ψ i v) := by
  refine ⟨continuous_finsetSum _ fun i _ => continuous_const.mul (h i).1, ?_, fun u v w => ?_⟩
  · exact Finset.sum_eq_zero fun i _ => by rw [(h i).2.1, mul_zero]
  · simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    have := (h i).2.2 u v w
    linear_combination d i * this

theorem desc_fun [CompactSpace G] [T2Space F] (q : G →* F) (hq : Continuous q)
    (hs : Function.Surjective q) (Ψ : G → ℂ_[p]) (hΨ : vanishesOnAugmentationCube p Ψ)
    (h0 : ∀ v κ, q κ = 1 → Ψ (v * κ) = Ψ v) :
    ∃ ψ' : F → ℂ_[p], vanishesOnAugmentationCube p ψ' ∧ ∀ v, ψ' (q v) = Ψ v := by
  have exists_place_above₆ : ∀ a b, q a = q b → Ψ a = Ψ b := by
    intro a b hab
    have := h0 a (a⁻¹ * b) (by rw [map_mul, map_inv, hab, inv_mul_cancel])
    rw [mul_inv_cancel_left] at this
    exact this.symm
  have hQ : Topology.IsQuotientMap q := hq.isClosedMap.isQuotientMap hq hs
  choose s hsq using hs
  have hval : ∀ v, Ψ (s (q v)) = Ψ v := fun v => exists_place_above₆ _ _ (hsq _)
  refine ⟨fun y => Ψ (s y), ⟨?_, ?_, ?_⟩, hval⟩
  · rw [hQ.continuous_iff]
    have : (fun y => Ψ (s y)) ∘ q = Ψ := funext hval
    rw [this]
    exact hΨ.1
  · have := hval 1
    rw [map_one] at this
    show Ψ (s 1) = 0
    rw [this]
    exact hΨ.2.1
  · intro u v w
    have h := hΨ.2.2 (s u) (s v) (s w)
    have e : ∀ a b, Ψ (s (a * b)) = Ψ (s a * s b) := fun a b =>
      exists_place_above₆ _ _ (by rw [hsq, map_mul, hsq, hsq])
    have e3 : Ψ (s (u * v * w)) = Ψ (s u * s v * s w) :=
      exists_place_above₆ _ _ (by rw [hsq, map_mul, map_mul, hsq, hsq, hsq])
    show Ψ (s (u * v * w)) - Ψ (s (u * v)) - Ψ (s (u * w)) - Ψ (s (v * w)) + Ψ (s u) + Ψ (s v) +
      Ψ (s w) = 0
    rw [e3, e, e, e]
    exact h
end

variable (p) in
theorem descentFromSubgroup_holds₂ : DescentStep₂ p := by
  classical
  rintro H0 G F _ _ _ _ _ _ _ _ _ _ ρG ρ q hq hs he ⟨H, hHo, hHH0, hsp⟩
  refine ⟨H, hHo, hHH0, fun f hf => ?_⟩
  obtain ⟨n, c, ψ, k, hψ, hfψ⟩ := hsp _ (polynomialDegreeTwo_comp_hom q hq hf)
  have hcore := semilinear_eigenfunction_relations_mem_span H (X := G × {κ : G // q κ = 1}) k
    (fun i x => ψ i (x.1 * x.2.1) - ψ i x.1)
    (by
      intro σ hσ x
      refine ⟨(ρG ⟨σ, hHH0 hσ⟩ x.1, ⟨ρG ⟨σ, hHH0 hσ⟩ x.2.1, by rw [he, x.2.2, map_one]⟩),
        fun i => ?_⟩
      show ψ i (ρG ⟨σ, hHH0 hσ⟩ x.1 * ρG ⟨σ, hHH0 hσ⟩ x.2.1) - ψ i (ρG ⟨σ, hHH0 hσ⟩ x.1) = _
      rw [← map_mul, (hψ i).2 ⟨σ, hHH0 hσ⟩ hσ, (hψ i).2 ⟨σ, hHH0 hσ⟩ hσ, padicInertia_smul_sub]
      ring) _ c le_rfl
    (by
      intro x
      have h1 : f (q (x.1 * x.2.1)) = ∑ i, c i * ψ i (x.1 * x.2.1) := congrFun hfψ _
      have h2 : f (q x.1) = ∑ i, c i * ψ i x.1 := congrFun hfψ _
      rw [map_mul, x.2.2, mul_one] at h1
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [← h1, ← h2, sub_self])
  obtain ⟨m, a, gg, hsum⟩ := Submodule.mem_span_set'.1 hcore
  have hdesc := fun j : Fin m => desc_fun q hq hs _
    (polynomialDegreeTwo_sum_mul (gg j).1 ψ (fun i => (hψ i).1))
    (fun v κ hκ => by
      have := (gg j).2.1 (v, ⟨κ, hκ⟩)
      simp only [mul_sub, Finset.sum_sub_distrib] at this
      exact sub_eq_zero.1 this)
  choose ψ' hψ'1 hψ'2 using hdesc
  have hk := fun j : Fin m => (gg j).2.2
  choose k0 hk0 using hk
  refine ⟨m, a, ψ', k0, fun j => ⟨hψ'1 j, ?_⟩, ?_⟩
  · intro σ hσ y
    obtain ⟨v, rfl⟩ := hs y
    rw [← he, hψ'2, hψ'2, padicInertia_smul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [padicInertia_smul_mul, hk0 j (σ : padicInertiaSubgroup p) hσ i, (hψ i).2 σ hσ v]
    have e := chiPow_add (σ : padicInertiaSubgroup p) (k0 j) (k i - k0 j)
    rw [show k0 j + (k i - k0 j) = k i by ring] at e
    rw [← e]
    ring
  · funext y
    obtain ⟨v, rfl⟩ := hs y
    have h1 : f (q v) = ∑ i, c i * ψ i v := congrFun hfψ v
    rw [h1]
    have h3 : ∀ i, c i = ∑ j, a j * (gg j).1 i := by
      intro i
      rw [← hsum, Finset.sum_apply]
      rfl
    simp only [h3, hψ'2, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    ring

end
end AbsoluteGrothendieck.ClosedSurfaceGroups.InertiaExtension
