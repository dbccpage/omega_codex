import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiagonalVanishingOrder.IndicatorFunction
import Gln.AnabelianGeometry.Foundations.Curves.DiagonalCentre.ReductionClass
import Gln.AnabelianGeometry.Foundations.Curves.DiagonalCentre.TwistedReductionFixed

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.ThetaVarieties.SpecializationComposition PadicSections.G.ThetaVarieties.GenericPairOverField

def FixedFieldOfAutomorphism {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (τ : Ω ≃ₐ[K] Ω) : IntermediateField K Ω where
  carrier := {y | τ y = y}
  mul_mem' := fun {a b} ha hb => by simp only [Set.mem_ofPred_eq] at *; rw [map_mul, ha, hb]
  add_mem' := fun {a b} ha hb => by simp only [Set.mem_ofPred_eq] at *; rw [map_add, ha, hb]
  algebraMap_mem' := fun r => by simp
  inv_mem' := fun a ha => by simp only [Set.mem_ofPred_eq] at *; rw [map_inv₀, ha]

theorem aut_eq_on_extension_of_sub_mem_lattice {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) {C : Cv K Ω} (S : Sf T C C)
    (x : S.X) (σ σ' : Ω ≃ₐ[K] Ω) (hσ : ∀ a ∈ S.E₀ (k0 K k Ω), σ a = a) (hσ' : ∀ a ∈ S.E₀ (k0 K k Ω), σ' a = a)
    (hc : (σ • S.rep x - S.rep x) - (σ' • S.rep x - S.rep x) ∈ T.Λ) :
    ∀ y ∈ S.E (k0 K k Ω) x, σ y = σ' y := by
  set τ := σ'.symm * σ
  have hτX : τ • S.rep x - S.rep x ∈ T.Λ := by
    have e : τ • S.rep x - S.rep x = σ'.symm • ((σ • S.rep x - S.rep x) - (σ' • S.rep x - S.rep x)) := by
      rw [smul_sub, smul_sub, smul_sub, mul_smul]
      have h1 : σ'.symm * σ' = 1 := by ext a; simp [AlgEquiv.mul_apply]
      rw [show σ'.symm • σ' • S.rep x = S.rep x by rw [← mul_smul, h1, one_smul]]
      abel
    rw [e]; exact (hT.o4 σ'.symm).1 _ hc
  have hfl := hT.o5f (S.rep x) τ hτX
  have hle : S.E (k0 K k Ω) x ≤ FixedFieldOfAutomorphism τ := by
    refine sup_le (fun a ha => ?_) (fun a ha => hfl a ha)
    show τ a = a
    show σ'.symm (σ a) = a
    rw [hσ a ha, AlgEquiv.symm_apply_eq, hσ' a ha]
  intro y hy
  have : σ'.symm (σ y) = y := hle hy
  rw [AlgEquiv.symm_apply_eq] at this
  exact this

theorem values_mem_baseField {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] {T : ThetaVarietyData K Ω} {C : Cv K Ω} (S : Sf T C C) (f : C.F)
    (hf : f ∈ C.FunctionSubfieldOver (k0 K k Ω)) : C.vl S.P₁ f ∈ S.E₀ (k0 K k Ω) ∧ C.vl S.P₂ f ∈ S.E₀ (k0 K k Ω) :=
  ⟨le_sup_left (b := C.ptF (k0 K k Ω) S.P₂) (value_mem_pointField_of_mem_functionsOver C _ S.P₁ f hf),
    le_sup_right (a := C.ptF (k0 K k Ω) S.P₁) (value_mem_pointField_of_mem_functionsOver C _ S.P₂ f hf)⟩

theorem diagonal_place_twistedSpecialization (hPs : ThetaFunctionFourthStatement) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h : ℕ} {T : ThetaVarietyData K Ω}
    (hT : T.IsThetaVariety p k h) {C : Cv K Ω} (S : Sf T C C) (hS : S.IsAdmissible₂ k p) (x : S.X) (x₀ : T.M)
    (s₁ : Sp Ω) (hD : S.Dvx (k0 K k Ω) x s₁ x₀) (σ : Ω ≃ₐ[K] Ω) (hσ : ∀ a ∈ S.E₀ (k0 K k Ω), σ a = a)
    (hσm : σ • S.rep x - S.rep x ∈ T.TorsionPreimageSubgroup S.m) :
    S.Dvx (k0 K k Ω) x (TwistedSpecialization s₁ σ) (x₀ + (σ • S.rep x - S.rep x)) := by
  have hpm : ¬ p ∣ S.m := hS.2.2.2.2.1
  have c0 := c0_of p K k Ω hp hU
  have hk : ∀ L : IntermediateField K Ω, IsAlgClosedFiniteTrdeg L → k0 K k Ω ≤ L := fun L hL => (c0.2.1 L hL).1
  have hkE : k0 K k Ω ≤ S.E₀ (k0 K k Ω) := fun c hc =>
    le_sup_left (b := C.ptF (k0 K k Ω) S.P₂) (IntermediateField.subset_adjoin K _ (Or.inl hc))
  have hσk : ∀ c ∈ k0 K k Ω, σ c = c := fun c hc => hσ c (hkE hc)
  obtain ⟨hsP, hs, hc1, hc2, hr⟩ := hD
  refine ⟨fun c hc => ?_, ⟨fun c hc => ?_, fun f hf hfV => ?_, fun f hf hfV => ?_, ?_⟩⟩
  · rw [twistedSpecialization_to_iff, hσ c (le_sup_right (a := C.ptF (k0 K k Ω) S.P₁) hc)]; exact hsP c hc
  · rw [twistedSpecialization_to_iff, hσk c hc]; exact hs c hc
  · rw [twistedSpecialization_to_iff, hσ _ (values_mem_baseField S f hf).1]; exact hc1 f hf hfV
  · rw [twistedSpecialization_to_iff, hσ _ (values_mem_baseField S f hf).2]; exact hc2 f hf hfV
  · set t := σ • S.rep x - S.rep x with htd
    have e1 := reductionAtTwistedSpecialization_of hPs p K k Ω hp hU h T hT s₁ σ (S.rep x) hs hσk
    have e2 : T.red s₁ (σ • S.rep x) = T.red s₁ (S.rep x) + T.red s₁ t := by
      rw [← map_add, htd]; congr 1; abel
    have hflt : T.fl t ≤ k0 K k Ω := PadicSections.G.PointFieldGenericSum.tors_le hT hpm hσm (k0 K k Ω) c0.1.1
    have e3 := red_fix T hT hk (k0 K k Ω) c0.1 s₁ hs t hflt
    have : T.red (TwistedSpecialization s₁ σ) (S.rep x) - (x₀ + t) =
        (T.red (TwistedSpecialization s₁ σ) (S.rep x) - T.red s₁ (σ • S.rep x)) +
          (T.red s₁ (S.rep x) - x₀) + (T.red s₁ t - t) := by rw [e2]; abel
    rw [this]
    exact T.Λ.add_mem (T.Λ.add_mem e1 hr) e3

theorem diagonal_place_to_difference_zero {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] {T : ThetaVarietyData K Ω} {C : Cv K Ω} (S : Sf T C C) (hS : S.IsAdmissible₂ k p)
    (x : S.X) (x₀ : T.M) (s : Sp Ω) (hD : S.Dvx (k0 K k Ω) x s x₀) :
    s.SpecializesTo₂ (S.δ S.Δ₁.t₀) 0 := by
  have hG2 := hS.2.2.2.2.2.1
  have ht₀ : S.Δ₁.t₀ ∈ C.FunctionSubfieldOver (k0 K k Ω) := Subfield.subset_closure (Or.inl S.Δ₁.h₀)
  have hreg := mem_place_of_genericPoint C _ S.P₂ hG2.1 _ ht₀
  have := ImplicitDifferentiationAtPlace.to_add s (hD.2.2.1 _ ht₀ hreg) (ImplicitDifferentiationAtPlace.to_neg s (hD.2.2.2.1 _ ht₀ hreg))
  rw [add_neg_cancel, ← sub_eq_add_neg] at this
  exact this

end PadicSections.G
