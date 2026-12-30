import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.AxisData
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AuxiliaryPrimes.FullSystem
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AuxiliaryPrimes.FiniteExtension

set_option autoImplicit false

open NumberField ArtinGalois.Data ArtinGalois.BMid ArtinGalois.DeformationLinkStatements
open scoped Classical Pointwise
noncomputable section

namespace ArtinGaloisProofs.B3full



theorem full2 (H : ArtinGalois.AutomorphyLiftingGlobalData.Claims2) : FullAll := by
  intro p _ d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 S x₀ x₁ r₀ r₁ hd
  by_cases hF : FiniteDimensional ℚ d9.F
  swap
  · refine ⟨∅, fun g hg => absurd hg (Finset.notMem_empty g), fun d11 => absurd ?_ hF⟩
    obtain ⟨h1, h2, -⟩ := d11.fin 0
    exact FiniteDimensional.of_injective (IntermediateField.inclusion h2).toLinearMap
      (IntermediateField.inclusion_injective h2)
  obtain ⟨-, -, -, -, HA⟩ := H
  obtain ⟨-, -, -, -, -, h9⟩ := HA p d1 d2 d3 d4 d5 d6 d7 d8
  obtain ⟨-, hax, h10⟩ := h9 d9
  obtain ⟨hB, c, hc⟩ := h10 d10
  have hPv : SmallV d8 d8.Pv := ⟨d8.hPv.1,
    (samePl_mono le_sup_left d8.hPv.2.1).trans d7.hfv.2, ?_⟩
  swap
  · exact fun σ P hP h => d8.hPv.2.2 σ P hP h
  obtain ⟨⟨dW, a, hW⟩, tt, htt⟩ := hax c hc _ hPv
  have hgen := (hB c hc _ hPv dW a hW tt htt).2.1.2.2
  have hFs : FiniteDimensional ℚ S.F := by rw [hd.F]; exact hF
  obtain ⟨N, hN, hN2⟩ := exists_finite_field_gal_subset (p := p) (m := S.m) hFs S.rb S.mod.ringComplete S.mod.lift S.mod.fin
  have hN' : FiniteDimensional ℚ (N ⊔ S.F : CharactersWithLocalConditions.Fld) := fin_sup hN hFs
  obtain ⟨gs₀, hgs, hcov⟩ := reps (N ⊔ S.F) hN' hgen
  refine ⟨gs₀, hgs, fun d11 hsub Q hQP hQ => ?_⟩
  refine (sub_fn d11.mono d11.exh _ hN').mono fun m hm => ?_
  have hi : ∀ i : d11.gs, (i.1)⁻¹ * (Q m).φ i ∈ CharactersWithLocalConditions.Gal (N ⊔ S.F) := by
    intro i
    have hfr := frob_conv ((hQ m).frob i)
    rw [hQP m i] at hfr
    have key := (d11.frob i.1 i.2 m).2.2 _ hfr
    refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_
    have hk := key x (hm hx)
    rw [inv_inv] at hk
    rw [AlgEquiv.mul_apply, hk]
    exact i.1.symm_apply_apply x
  have hs : ∀ g, d2.ω g = -1 ↔ g S.s ≠ S.s := by
    intro g
    rw [hd.s]
    unfold I2.ω quad
    split_ifs with hq <;> simp [hq]
  have hW' : ∀ g, g ∈ CharactersWithLocalConditions.Gal (S.W ⊔ AutomorphyLiftingStatement.cyc p) ⊓ CharactersWithLocalConditions.Gal S.F ↔
      g ∈ CharactersWithLocalConditions.Gal (d9.K ⊔ d10.Ω) ⊓ CharactersWithLocalConditions.Gal d9.F := by
    intro g
    have e : (S.W ⊔ AutomorphyLiftingStatement.cyc p) ⊔ S.F = (d9.K ⊔ d10.Ω) ⊔ d9.F := by
      have ec : AutomorphyLiftingStatement.cyc p = DworkFamily.St.cyc p := rfl
      rw [hd.W, hd.F, ec, I9.K, Kf]
      ac_nf
    rw [← gal_sup, ← gal_sup, e]
  refine ⟨fun i => ⟨i.1, ?_, hN2 _ (gal_anti le_sup_left (hi i))⟩, fun g hg => ?_⟩
  · obtain ⟨⟨h1, h2, h3⟩, -⟩ := d11.refl i.1 i.2
    obtain ⟨a, b⟩ := Subgroup.mem_inf.1 ((hW' i.1).2 ⟨h2, h1⟩)
    exact ⟨b, a, (hs _).1 h3⟩
  · obtain ⟨h1, h2, h3⟩ := hg
    obtain ⟨a, b⟩ := Subgroup.mem_inf.1 ((hW' g).1 ⟨h2, h1⟩)
    obtain ⟨i, hi₀, hgi⟩ := hcov g ⟨b, a, (hs _).2 h3⟩
    refine ⟨⟨i, hsub hi₀⟩, hN2 _ (gal_anti (le_sup_left : N ≤ N ⊔ S.F) ?_)⟩
    simpa [mul_assoc] using mul_mem hgi (hi ⟨i, hsub hi₀⟩)

end ArtinGaloisProofs.B3full

theorem ArtinGalois.AutomorphyLiftingGlobalData.c_full_holds : ArtinGalois.AutomorphyLiftingGlobalData.C_full := fun H => ArtinGaloisProofs.B3full.full2 H
