import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiagonalVanishingOrder.TwistedPlace
import Gln.AnabelianGeometry.Foundations.Curves.AutomorphismAction.Lifts

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.ThetaVarieties.SpecializationComposition PadicSections.G.ThetaVarieties.GenericPairOverField

theorem lift_fixes_functionsOver {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω) (hC : C.IsCurveModel)
    (L : IntermediateField K Ω) (σ : Ω ≃ₐ[K] Ω) (hσ : ∀ c ∈ L, σ c = c) (f : C.F) (hf : f ∈ C.FunctionSubfieldOver L) :
    (C.lift σ).σ f = f := by
  induction hf using Subfield.closure_induction with
  | mem x hx =>
    rcases hx with hx | ⟨c, hc, rfl⟩
    · exact GaloisActionLift.lift_F0 C hC σ hx
    · rw [GaloisActionLift.lift_alg C hC, hσ c hc]
  | one => exact map_one _
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | neg x _ hx => rw [map_neg, hx]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]
  | inv x _ hx => rw [map_inv₀, hx]

theorem genericCentreTwist_of (hPs : ThetaFunctionFourthStatement) (hS0a : S0a) : GenericCentreTwist := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT hJ C hC hNH S hΔ hπ hS hO hF x x₀ hx₀ V hV s hs
  have hC0 : C.IsCurveModel := hC.1
  have hG2 := hS.2.2.2.2.2.1
  have hpm : ¬ p ∣ S.m := hS.2.2.2.2.1
  have c0 := c0_of p K k Ω hp hU
  obtain ⟨-, hxt⟩ := placeDivisorEleventhStatement_of jR_holds p K k Ω hp hU C hC0 (k0 K k Ω) S.P₂ le_rfl hG2.1
  have hmap : (k0 K k Ω).map (1 : Ω ≃ₐ[K] Ω).toAlgHom = k0 K k Ω := by
    ext a; simp [IntermediateField.mem_map]
  obtain ⟨σ, hσ1, hσP⟩ := hxt 1 V c0.1.2 (by rw [hmap]; exact hV)
  have hσ : ∀ c ∈ k0 K k Ω, σ c = c := fun c hc => by simpa using hσ1 c hc
  have hvl : ∀ g ∈ C.FunctionSubfieldOver (k0 K k Ω), σ (C.vl S.P₂ g) = C.vl V g := by
    intro g hg
    have := placeValue_gp_lift C σ (hC0.2.2.2.2.2.2.1 σ) S.P₂ g
    rw [lift_fixes_functionsOver C hC0 _ σ hσ g hg, hσP] at this
    exact this.symm
  have hregV : ∀ g ∈ C.FunctionSubfieldOver (k0 K k Ω), g ∈ V.1 := fun g hg => mem_place_of_genericPoint C _ V hV g hg
  obtain ⟨hs0, hc1, hc2, hr⟩ := hs
  set s' := SpecializationCompAutInv s σ
  have hto := specializationCompAutInv_to_iff s σ
  refine ⟨s', σ, ⟨?_, ⟨?_, ?_, ?_, ?_⟩⟩, fun g hg _ => hvl g hg, fun a b hab => (hto a b).1 hab⟩
  ·
    intro c hc
    rw [hto]
    induction hc using IntermediateField.adjoin_induction with
    | mem c hc =>
      rcases hc with hc | ⟨g, hg, hgP, rfl⟩
      · rw [hσ c hc]; exact hs0 c hc
      · rw [hvl g hg]; exact hc2 g hg (hregV g hg)
    | algebraMap r =>
      have hr0 : algebraMap K Ω r ∈ k0 K k Ω := IntermediateField.algebraMap_mem _ r
      rw [hσ _ hr0]; exact hs0 _ hr0
    | add x y _ _ hx hy => rw [map_add]; exact ImplicitDifferentiationAtPlace.to_add s hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact to_mul s hx hy
    | inv x _ hx =>
      by_cases hx0 : x = 0
      · rw [hx0, inv_zero, map_zero]; exact ImplicitDifferentiationAtPlace.to_zero s
      · rw [map_inv₀]; exact to_inv s hx (by simpa using hx0)
  · intro c hc; rw [hto, hσ c hc]; exact hs0 c hc
  · intro g hg _; rw [hto, hvl g hg]; exact hc1 g hg (hregV g hg)
  · intro g hg _; rw [hto, hvl g hg]; exact hc2 g hg (hregV g hg)
  · have e1 := red_specializationCompAutInv_sub_mem_lattice hPs hS0a hp hU T hT s hs0 σ hσ (S.rep x)
    have hflx : T.fl x₀ ≤ k0 K k Ω := (thetaFunctionSecondStatement_of c0_of p K k Ω hp hU h T hT S.m hpm).2.2 x₀ hx₀
    have hσi : ∀ a ∈ T.fl x₀, σ.symm a = a := fun a ha => by
      rw [AlgEquiv.symm_apply_eq]; exact (hσ a (hflx ha)).symm
    have e3 : σ.symm • x₀ - x₀ ∈ T.Λ := hT.o5e x₀ σ.symm hσi
    have e2 : σ.symm • T.red s (S.rep x) - σ.symm • x₀ ∈ T.Λ := by
      rw [← smul_sub]; exact (hT.o4 σ.symm).1 _ hr
    exact lam_trans T (lam_trans T e1 e2) e3

end PadicSections.G
