import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.DeRhamFamilies.FibreDescent
set_option autoImplicit false
open ArtinSoluble.P PadicHodge
namespace ArtinGaloisProofs.TateDualityInput
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem eps_mul (a b : Γ p) : epsL (a * b) = epsL a * epsL b := by
  show Units.map _ (cyclotomicCharacter (Qp p) p (a.toRingEquiv * b.toRingEquiv)) = _
  rw [map_mul, map_mul]; rfl

theorem eps_one : epsL (1 : Γ p) = 1 := by
  show Units.map _ (cyclotomicCharacter (Qp p) p 1) = _
  rw [map_one, map_one]

theorem eps_inv (g : Γ p) : (epsL g : Qp p) * (epsL g⁻¹ : Qp p) = 1 := by
  rw [← Units.val_mul, ← eps_mul, mul_inv_cancel, eps_one, Units.val_one]

theorem cont_e : Continuous fun g : Γ p => ((epsL g : (Qp p)ˣ) : Qp p) := by
  have h1 : Continuous fun g : Γ p => ((cyclotomicCharacter (Qp p) p g.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]) :=
    Units.continuous_val.comp (cyclotomicCharacter.continuous p ℚ_[p] (Qp p))
  have h2 : Continuous (algebraMap ℤ_[p] (Qp p)) := by
    have e : (algebraMap ℤ_[p] (Qp p) : ℤ_[p] → Qp p) = fun x : ℤ_[p] => algebraMap ℚ_[p] (Qp p) (x : ℚ_[p]) := by
      funext x; exact IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Qp p) x
    rw [e]; exact (continuous_algebraMap ℚ_[p] (Qp p)).comp continuous_subtype_val
  exact (h2.comp h1).congr fun g => rfl

section
variable {U : Type} [AddCommGroup U] [Module (Qp p) U]

theorem dualR_apply (ρ : Γ p → Module.End (Qp p) U) (g : Γ p) (ψ : Module.Dual (Qp p) U) (u : U) :
    ArtinGalois.TateSenFontaineInputs.tateDualRep ρ g ψ u = (epsL g : Qp p) * ψ (ρ g⁻¹ u) := rfl

theorem mem_Z1_iff {H : Subgroup (Γ p)} {ρ : Γ p → Module.End (Qp p) U} {c : Γ p → U} :
    c ∈ Z1 H ρ ↔ (∀ a ∈ H, ∀ b ∈ H, c (a * b) = c a + ρ a (c b)) ∧
      ∀ φ : Module.Dual (Qp p) U, ContinuousOn (fun g => φ (c g)) H := Iff.rfl

theorem inv_apply {H : Subgroup (Γ p)} {ρ : Γ p → Module.End (Qp p) U} (hR : IsRep H ρ) {g : Γ p} (hg : g ∈ H)
    (x : U) : ρ g⁻¹ (ρ g x) = x := by
  have e := hR.mul g⁻¹ (inv_mem hg) g hg
  rw [inv_mul_cancel, hR.one] at e
  rw [← Module.End.mul_apply, ← e]; rfl

theorem isRep_dual [FiniteDimensional (Qp p) U] {H : Subgroup (Γ p)} {ρ : Γ p → Module.End (Qp p) U}
    (hR : IsRep H ρ) : IsRep H (ArtinGalois.TateSenFontaineInputs.tateDualRep ρ) where
  one := by
    refine LinearMap.ext fun ψ => LinearMap.ext fun u => ?_
    rw [dualR_apply, inv_one, hR.one, eps_one]; simp
  mul a ha b hb := by
    refine LinearMap.ext fun ψ => LinearMap.ext fun u => ?_
    rw [Module.End.mul_apply, dualR_apply, dualR_apply, dualR_apply, mul_inv_rev,
      hR.mul _ (inv_mem hb) _ (inv_mem ha), eps_mul, Module.End.mul_apply, Units.val_mul]
    ring
  cont φ ψ := by
    obtain ⟨u, rfl⟩ := (Module.evalEquiv (Qp p) U).surjective φ
    show ContinuousOn (fun g => ArtinGalois.TateSenFontaineInputs.tateDualRep ρ g ψ u) H
    simp only [dualR_apply]
    exact cont_e.continuousOn.mul ((hR.cont ψ u).comp continuous_inv.continuousOn fun g hg => inv_mem hg)

theorem ndR [FiniteDimensional (Qp p) U] (hN : @ArtinGalois.IwasawaControlTateDuality.TateDualityNondegenerate p _) (H : Subgroup (Γ p)) (ρ : Γ p → Module.End (Qp p) U)
    (hO : IsOpen (H : Set (Γ p))) (hR : IsRep H ρ) (c' : Γ p → Module.Dual (Qp p) U)
    (hc' : c' ∈ Z1 H (ArtinGalois.TateSenFontaineInputs.tateDualRep ρ)) (cupProductCompat : ∀ c ∈ Z1 H ρ, ArtinGalois.TateSenFontaineInputs.IsContinuousTwoCoboundary₂ H (ArtinGalois.TateSenFontaineInputs.cup ρ c c')) :
    c' ∈ B1 H (ArtinGalois.TateSenFontaineInputs.tateDualRep ρ) := by
  refine hN H (Module.Dual (Qp p) U) (ArtinGalois.TateSenFontaineInputs.tateDualRep ρ) hO (isRep_dual hR) c' hc' ?_
  intro d hd
  let e := Module.evalEquiv (Qp p) U
  have eapp : ∀ (u : U) (ψ : Module.Dual (Qp p) U), e u ψ = ψ u := fun _ _ => rfl
  let c : Γ p → U := fun g => e.symm (d g)
  have hec : ∀ g, e (c g) = d g := fun g => e.apply_symm_apply _
  have hev : ∀ (g : Γ p) (u : U), ArtinGalois.TateSenFontaineInputs.tateDualRep (ArtinGalois.TateSenFontaineInputs.tateDualRep ρ) g (e u) = e (ρ g u) := by
    intro g u
    refine LinearMap.ext fun ψ => ?_
    rw [dualR_apply, eapp, dualR_apply, inv_inv, ← mul_assoc, eps_inv, one_mul, eapp]
  have hc : c ∈ Z1 H ρ := by
    refine ⟨fun a ha b hb => e.injective ?_, fun φ => ?_⟩
    · rw [map_add, hec, hec, (mem_Z1_iff.1 hd).1 a ha b hb, ← hec b, hev]
    · exact ((mem_Z1_iff.1 hd).2 (Module.Dual.eval (Qp p) (Module.Dual (Qp p) U) φ)).congr fun g _ => by
        show φ (c g) = d g φ
        rw [← hec g, eapp]
  obtain ⟨v, hv, hve⟩ := cupProductCompat c hc
  obtain ⟨hc1, hc2⟩ := mem_Z1_iff.1 hc
  obtain ⟨hd1, hd2⟩ := mem_Z1_iff.1 hc'
  have hw : ContinuousOn (fun g => c' g (c g)) H := by
    let b := Module.finBasis (Qp p) U
    have ex : ∀ g, c' g (c g) = ∑ i, b.coord i (c g) * (Module.Dual.eval (Qp p) U (b i)) (c' g) := by
      intro g
      conv_lhs => rw [← b.sum_repr (c g)]
      rw [map_sum]
      simp only [map_smul, smul_eq_mul, Module.Basis.coord_apply, Module.Dual.eval_apply]
    have hs : ContinuousOn (fun g => ∑ i, b.coord i (c g) * (Module.Dual.eval (Qp p) U (b i)) (c' g)) H :=
      continuousOn_finsetSum Finset.univ fun i _ => (hc2 (b.coord i)).mul (hd2 (Module.Dual.eval (Qp p) U (b i)))
    exact hs.congr fun g _ => ex g
  refine ⟨fun g => -v g - c' g (c g), hv.neg.sub hw, fun g hg h hh => ?_⟩
  have e1 : ArtinGalois.TateSenFontaineInputs.cup (ArtinGalois.TateSenFontaineInputs.tateDualRep ρ) c' d g h = c' g (ρ g (c h)) := by
    show ArtinGalois.TateSenFontaineInputs.tateDualRep (ArtinGalois.TateSenFontaineInputs.tateDualRep ρ) g (d h) (c' g) = _
    rw [← hec h, hev, eapp]
  have e2 := hve g hg h hh
  have e2' : ArtinGalois.TateSenFontaineInputs.cup ρ c c' g h = (epsL g : Qp p) * c' h (ρ g⁻¹ (c g)) := dualR_apply _ _ _ _
  have e3 : c' (g * h) (c (g * h)) = c' g (c g) + c' g (ρ g (c h)) + (epsL g : Qp p) * c' h (ρ g⁻¹ (c g)) +
      (epsL g : Qp p) * c' h (c h) := by
    rw [hc1 g hg h hh, hd1 g hg h hh, map_add, LinearMap.add_apply, LinearMap.add_apply, dualR_apply, dualR_apply,
      inv_apply hR hg]
    ring
  rw [e1]
  show c' g (ρ g (c h)) = (epsL g : Qp p) * (-v h - c' h (c h)) - (-v (g * h) - c' (g * h) (c (g * h))) +
    (-v g - c' g (c g))
  rw [e3]
  rw [e2'] at e2
  linear_combination (-1 : Qp p) * e2

end

theorem tateEulerCharacteristicDuality_of (hE : @ArtinGalois.IwasawaControlTateDuality.TateEuler p _) (hN : @ArtinGalois.IwasawaControlTateDuality.TateDualityNondegenerate p _) : @ArtinGalois.TateSenFontaineInputs.TateEulerCharacteristicDuality p _ := by
  intro f H U _ _ _ ρ hX hR
  exact ⟨hE H U ρ hX.1 hR, hN H U ρ hX.1 hR, fun c' hc' cupProductCompat => ndR hN H ρ hX.1 hR c' hc' cupProductCompat⟩

end
end ArtinGaloisProofs.TateDualityInput

theorem ArtinGalois.PadicHodgeTateDualityStatements.tateEulerDualityOfParts_holds : ArtinGalois.PadicHodgeTateDualityStatements.TateEulerDualityOfParts := by
  unfold ArtinGalois.PadicHodgeTateDualityStatements.TateEulerDualityOfParts ArtinGalois.PadicHodgeTateDualityStatements.TateEulerCharacteristicDualityAllPrimes
  intro hE hN q _
  exact ArtinGaloisProofs.TateDualityInput.tateEulerCharacteristicDuality_of (hE q) (hN q)
