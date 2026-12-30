import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.NodesWithLocalConstants
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.SmallParameters.ArchimedeanPlaces
set_option autoImplicit false
open Complex ArtinGalois.Par
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_e22

theorem diff_prod {α : Type} (f : α → ℂ → ℂ) (hf : ∀ a, Differentiable ℂ (f a)) (P : Multiset α) :
    Differentiable ℂ (fun s => (P.map fun a => f a s).prod) := by
  induction P using Multiset.induction_on with
  | empty => simp
  | cons a P ih => simp only [Multiset.map_cons, Multiset.prod_cons]; exact (hf a).mul ih

theorem differentiable_invLFactorReal (P : RealParameter₄) : Differentiable ℂ (invLFactorReal P) := by
  refine diff_prod (fun c s => SymmetricPowerDeduction.RI.RealWeilLFactorInv c.1 (s + c.2)) (fun c => ?_) P
  obtain ⟨b | b, x⟩ := c
  · exact differentiable_Gammaℝ_inv.comp (((differentiable_id.add_const _).add_const _).add_const _)
  · exact differentiable_Gammaℂ_inv.comp (((differentiable_id.add_const _).add_const _).add_const _)

theorem differentiable_invLFactorComplex (P : ComplexParameter₅) : Differentiable ℂ (invLFactorComplex P) := by
  have hc : ∀ c : ℤ × ℂ, Differentiable ℂ (fun s => (Gammaℂ (s + c.2 + (c.1.natAbs : ℂ) / 2))⁻¹) := fun c => by
    have h1 : Differentiable ℂ (fun s : ℂ => s + c.2 + (c.1.natAbs : ℂ) / 2) := (differentiable_id.add_const _).add_const _
    exact differentiable_Gammaℂ_inv.comp h1
  unfold ArtinGalois.Par.invLFactorComplex
  exact diff_prod _ hc P

theorem ord_eq {A A' B B' : ℂ → ℂ} {c : ℂ} (hc : c ≠ 0) (hA : Differentiable ℂ A) (hA' : Differentiable ℂ A')
    (hB : Differentiable ℂ B) (hB' : Differentiable ℂ B') (h : ∀ s, A s * B' s = c * (A' s * B s))
    (d : ∀ s, A s = 0 → B s ≠ 0) (d' : ∀ s, A' s = 0 → B' s ≠ 0) (s : ℂ) :
    analyticOrderAt A s = analyticOrderAt A' s := by
  have z : ∀ {f g : ℂ → ℂ}, Differentiable ℂ f → Differentiable ℂ g → (∀ s, f s = 0 → g s ≠ 0) →
      analyticOrderAt f s = 0 ∨ analyticOrderAt g s = 0 := fun {f g} hf hg dd => by
    by_cases h0 : f s = 0
    · exact .inr (analyticOrderAt_eq_zero.2 (.inr (dd s h0)))
    · exact .inl (analyticOrderAt_eq_zero.2 (.inr h0))
  have e : analyticOrderAt (A * B') s = analyticOrderAt ((fun _ => c) * (A' * B)) s := congrArg (analyticOrderAt · s) (funext h)
  rw [analyticOrderAt_mul (hA.analyticAt s) (hB'.analyticAt s),
    analyticOrderAt_mul analyticAt_const ((hA'.analyticAt s).mul (hB.analyticAt s)),
    analyticOrderAt_mul (hA'.analyticAt s) (hB.analyticAt s),
    (show analyticOrderAt (fun _ : ℂ => c) s = 0 from analyticOrderAt_eq_zero.2 (.inr hc)), zero_add] at e
  rcases z hA hB d with h1 | h1 <;> rcases z hA' hB' d' with h2 | h2
  · rw [h1, h2]
  · rw [h1, h2, zero_add] at e
    rw [h1]
    exact (add_eq_zero.1 e.symm).1.symm
  · rw [h1, h2, add_zero] at e
    rw [h2]
    exact (add_eq_zero.1 e).1
  · simpa [h1, h2] using e

theorem smallR_tw {P : RealParameter₄} (hP : SmallR P) (e : Bool) (t : ℝ) : SmallR (tensorReal P {(.inl (e, t), 0)}) := by
  have h1 : tensorReal P {(.inl (e, t), 0)} = P.map fun c => (ArtinGaloisProofs.ArchimedeanGammaOrders.tw e t c.1, c.2) := by
    rw [← Multiset.bind_singleton]
    unfold ArtinGalois.Par.tensorReal SymmetricPowerDeduction.Loc.tenP
    refine Multiset.bind_congr fun c _ => ?_
    obtain ⟨b | b, x⟩ := c <;> simp [WeilDeligneTheory.locR, SymmetricPowerDeduction.RI.realWeilTensorDecomposition, ArtinGaloisProofs.ArchimedeanGammaOrders.tw]
  rw [h1]
  refine ⟨fun c hc => ?_, ?_⟩
  · obtain ⟨c', hc', rfl⟩ := Multiset.mem_map.1 hc
    exact hP.1 c' hc'
  · conv_rhs => rw [← hP.2]
    rw [Multiset.map_map, Multiset.map_map]
    rfl

theorem smallC_tw {P : ComplexParameter₅} (hP : SmallC P) (k : ℤ) (t : ℝ) : SmallC (tensorComplex P {(k, t * I)}) := by
  have h1 : tensorComplex P {(k, t * I)} = P.map fun c => (c.1 + k, c.2 + t * I) := by
    simp [tensorComplex, Multiset.bind_singleton]
  rw [h1]
  refine ⟨fun c hc => ?_, ?_⟩
  · obtain ⟨c', hc', rfl⟩ := Multiset.mem_map.1 hc
    simpa using hP.1 c' hc'
  · conv_rhs => rw [← hP.2]
    rw [Multiset.map_map, Multiset.map_map]
    refine Multiset.map_congr rfl fun c _ => ?_
    apply Prod.ext <;> simp [Complex.ext_iff, add_comm]

theorem eqR (h21a : ArtinGalois.E.SmallParameterNoCommonPole) (h21c : ArtinGalois.E.PolesDetermineSmallParameter) {P Q : RealParameter₄} (hP : SmallR P) (hQ : SmallR Q)
    (h : ∀ (e : Bool) (t : ℝ), ∃ c : ℂ, c ≠ 0 ∧ ∀ s,
      invLFactorReal (tensorReal P {(.inl (e, t), 0)}) s * invLFactorReal (dualReal (tensorReal Q {(.inl (e, t), 0)})) (1 - s) =
      c * (invLFactorReal (tensorReal Q {(.inl (e, t), 0)}) s * invLFactorReal (dualReal (tensorReal P {(.inl (e, t), 0)})) (1 - s))) : P = Q := by
  refine h21c.1 P Q hP hQ fun e t s => ?_
  obtain ⟨c, hc, hh⟩ := h e t
  have hd : ∀ R, Differentiable ℂ (fun s => invLFactorReal (dualReal R) (1 - s)) := fun R =>
    (differentiable_invLFactorReal _).comp (differentiable_id.const_sub 1)
  exact ord_eq hc (differentiable_invLFactorReal _) (differentiable_invLFactorReal _) (hd _) (hd _) hh (fun s => h21a.2.1 _ s (smallR_tw hP e t))
    (fun s => h21a.2.1 _ s (smallR_tw hQ e t)) s

theorem eqC (h21a : ArtinGalois.E.SmallParameterNoCommonPole) (h21c : ArtinGalois.E.PolesDetermineSmallParameter) {P Q : ComplexParameter₅} (hP : SmallC P) (hQ : SmallC Q)
    (h : ∀ (k : ℤ) (t : ℝ), ∃ c : ℂ, c ≠ 0 ∧ ∀ s,
      invLFactorComplex (tensorComplex P {(k, t * I)}) s * invLFactorComplex (dualComplex (tensorComplex Q {(k, t * I)})) (1 - s) =
      c * (invLFactorComplex (tensorComplex Q {(k, t * I)}) s * invLFactorComplex (dualComplex (tensorComplex P {(k, t * I)})) (1 - s))) : P = Q := by
  refine h21c.2 P Q hP hQ fun k t s => ?_
  obtain ⟨c, hc, hh⟩ := h k t
  have hd : ∀ R, Differentiable ℂ (fun s => invLFactorComplex (dualComplex R) (1 - s)) := fun R =>
    (differentiable_invLFactorComplex _).comp (differentiable_id.const_sub 1)
  exact ord_eq hc (differentiable_invLFactorComplex _) (differentiable_invLFactorComplex _) (hd _) (hd _) hh (fun s => h21a.2.2 _ s (smallC_tw hP k t))
    (fun s => h21a.2.2 _ s (smallC_tw hQ k t)) s

end ArtinGaloisProofs.e_e22
end
