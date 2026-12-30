import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.CartierThetaSections.Main
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.CartierThetaSections.Part01

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def MembersWithDescendingCoeffs {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {T : ThetaVarietyData K Ω} {C₁ C₂ : Cv K Ω}
    (S : Sf T C₁ C₂) (p h : ℕ) (L0 : IntermediateField K Ω)
    (U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂)) (n : ℕ) : Set (S.X → Ω) :=
  {γ | γ ∈ S.NN h L0 U (p * n) ∧ (∃ γ', S.C p L0 γ γ') ∧ ∀ γ', S.C p L0 γ γ' → γ' ∈ S.NN h L0 U n}

def GeneratorInSpanDescending : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω) (S : Sf T C₁ C₂) (U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂)), S.IsAdmissible₂ k p →
    Gd p h (k0 K k Ω) S.Δ₁ S.Δ₂ T S.π₁ S.π₂ U →
  T8 T p h (k0 K k Ω) → ∀ n : ℕ, 1 ≤ n → ∀ (L : IntermediateField K Ω) (Ψ : S.X → Ω),
    S.IsGenericFamilyDatum h (k0 K k Ω) U (p * n) L Ψ → Ψ ∈ Submodule.span L (MembersWithDescendingCoeffs S p h (k0 K k Ω) U n)

theorem cartierCoeff_add {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {T : ThetaVarietyData K Ω} {C₁ C₂ : Cv K Ω}
    (S : Sf T C₁ C₂) {p : ℕ} [Fact p.Prime] [CharP Ω p] (L0 : IntermediateField K Ω)
    {γ₁ γ₂ δ₁ δ₂ : S.X → Ω} (h1 : S.C p L0 γ₁ δ₁) (h2 : S.C p L0 γ₂ δ₂) :
    S.C p L0 (γ₁ + γ₂) (δ₁ + δ₂) := by
  intro x
  obtain ⟨a, ha, hγa, hδa⟩ := h1 x
  obtain ⟨b, hb, hγb, hδb⟩ := h2 x
  refine ⟨fun i j => a i j + b i j, fun i j => add_mem (ha i j) (hb i j), ?_, ?_⟩
  · simp only [Pi.add_apply, hγa, hγb, add_pow_char, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  · simp [hδa, hδb]

theorem cartierCoeff_mul_pow {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {T : ThetaVarietyData K Ω} {C₁ C₂ : Cv K Ω}
    (S : Sf T C₁ C₂) {p : ℕ} (L0 : IntermediateField K Ω) (c d : Ω) (hd : ∀ x, d ∈ S.E L0 x)
    (hc : d ^ p = c) {γ δ : S.X → Ω} (h1 : S.C p L0 γ δ) :
    S.C p L0 (fun x => c * γ x) (fun x => d * δ x) := by
  intro x
  obtain ⟨a, ha, hγa, hδa⟩ := h1 x
  refine ⟨fun i j => d * a i j, fun i j => mul_mem (hd x) (ha i j), ?_, ?_⟩
  · simp only [hγa, Finset.mul_sum, mul_pow, hc]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  · simp [hδa]

theorem cartierCoeffsDescendLevel_of_generator (h0 : N0a) (hC : TensorSubspaceThirdProperty) (hG : GeneratorInSpanDescending) : CartierCoeffsDescendLevel := by
  intro p K k Ω _ _ _ _ _ _ _ hp hum h T hT C₁ C₂ S U hS hGd h8 n hn
  have : CharP K p := hum.1
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have : Fact p.Prime := ⟨hp⟩
  have hpn : 1 ≤ p * n := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hp.ne_zero (by omega))
  have hEq : ∀ γ ∈ S.NN h (k0 K k Ω) U (p * n), S.IsEquivariantFamily₃ (k0 K k Ω) γ :=
    (h0 p K k Ω hp hum h T hT C₁ C₂ S U hS hGd (p * n) hpn).1.1
  have hcl := baseConstantField_closed_of_universal hum
  have hk := baseConstant_mem_pointField (K := K) (k := k) (Ω := Ω) S
  let M : Submodule (k0 K k Ω) (S.X → Ω) :=
    { carrier := MembersWithDescendingCoeffs S p h (k0 K k Ω) U n
      zero_mem' := by
        refine ⟨Submodule.zero_mem _, ⟨0, fun x => ⟨fun _ _ => 0, fun _ _ => IntermediateField.zero_mem _,
          by simp [zero_pow hp.ne_zero], rfl⟩⟩, fun γ' hγ' => ?_⟩
        have h00 : S.C p (k0 K k Ω) 0 0 := fun x => ⟨fun _ _ => 0, fun _ _ => IntermediateField.zero_mem _,
          by simp [zero_pow hp.ne_zero], rfl⟩
        rw [cartierCoeff_unique hC hp hum hT S hS (hEq 0 (Submodule.zero_mem _)) hγ' h00]
        exact Submodule.zero_mem _
      add_mem' := by
        rintro γ₁ γ₂ ⟨m1, ⟨δ₁, e1⟩, f1⟩ ⟨m2, ⟨δ₂, e2⟩, f2⟩
        have hs := cartierCoeff_add S (k0 K k Ω) e1 e2
        refine ⟨Submodule.add_mem _ m1 m2, ⟨_, hs⟩, fun γ' hγ' => ?_⟩
        rw [cartierCoeff_unique hC hp hum hT S hS (hEq _ (Submodule.add_mem _ m1 m2)) hγ' hs]
        exact Submodule.add_mem _ (f1 _ e1) (f2 _ e2)
      smul_mem' := by
        rintro c γ ⟨m1, ⟨δ, e1⟩, f1⟩
        have : IsAlgClosed (k0 K k Ω) := hcl.1
        obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c hp.pos
        have hs := cartierCoeff_mul_pow S (k0 K k Ω) (c : Ω) (d : Ω) (fun x => hk _ d.2 x)
          (by rw [← hd]; rfl) e1
        have hfun : (c • γ) = fun x => (c : Ω) * γ x := by funext x; rfl
        have hfun' : (d • δ) = fun x => (d : Ω) * δ x := by funext x; rfl
        rw [← hfun, ← hfun'] at hs
        refine ⟨Submodule.smul_mem _ c m1, ⟨_, hs⟩, fun γ' hγ' => ?_⟩
        rw [cartierCoeff_unique hC hp hum hT S hS (hEq _ (Submodule.smul_mem _ c m1)) hγ' hs]
        exact Submodule.smul_mem _ d (f1 _ e1) }
  have hle : S.NN h (k0 K k Ω) U (p * n) ≤ M :=
    sInf_le ⟨fun γ hγ => hEq γ hγ.1, fun L Ψ hΨ => hG p K k Ω hp hum h T hT C₁ C₂ S U hS hGd h8 n hn L Ψ hΨ⟩
  intro γ hγ γ' hc
  exact (hle hγ).2.2 γ' hc

end PadicSections.G.Mv
