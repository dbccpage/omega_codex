import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.CartierGenerators.Level
import Gln.AnabelianGeometry.Foundations.FieldTheory.PBasisExpansion.Separability

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

open scoped TensorProduct

def CartierPreservesFunctions : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ (Δ : CoordinateDerivation₂ C)
    (L : IntermediateField K Ω), IsAlgClosedFiniteTrdeg L → ∀ f ∈ C.FunctionSubfieldOver L, Δ.CartierOperator p f ∈ C.FunctionSubfieldOver L

theorem cartierTensor_mem_TL {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C₁ C₂ : Cv K Ω} (p : ℕ)
    (Δ₁ : CoordinateDerivation₂ C₁) (Δ₂ : CoordinateDerivation₂ C₂) (L : IntermediateField K Ω)
    (h₁ : ∀ f ∈ C₁.FunctionSubfieldOver L, Δ₁.CartierOperator p f ∈ C₁.FunctionSubfieldOver L) (h₂ : ∀ f ∈ C₂.FunctionSubfieldOver L, Δ₂.CartierOperator p f ∈ C₂.FunctionSubfieldOver L)
    {t : TensorFunctionField C₁ C₂} (ht : t ∈ RationalTensorSubgroup C₁ C₂ L) : C2 p Δ₁ Δ₂ t ∈ RationalTensorSubgroup C₁ C₂ L := by
  unfold C2
  split_ifs with hh
  · have hc := Classical.choose_spec hh
    set c := Classical.choose hh
    have : RationalTensorSubgroup C₁ C₂ L ≤ (RationalTensorSubgroup C₁ C₂ L).comap c := by
      unfold RationalTensorSubgroup
      rw [AddSubgroup.closure_le]
      rintro _ ⟨f, hf, f', hf', rfl⟩
      show c (f ⊗ₜ[Ω] f') ∈ RationalTensorSubgroup C₁ C₂ L
      rw [hc]
      unfold RationalTensorSubgroup
      exact AddSubgroup.subset_closure ⟨_, h₁ f hf, _, h₂ f' hf', rfl⟩
    exact this ht
  · exact zero_mem _

theorem powerSumCoeffsDescend_of_pBasisExpansion (hK3 : ThetaFactorRational) (hCa : CartierPreservesFunctions) (hP : PadicSections.G.PBasisExpansionStatement.P)
    (hUq : PadicSections.G.PBasisExpansionStatement.U) (hCv2 : TensorSubspaceThirdProperty) (hL2 : L2) (h0 : N0a) : PowerSumCoeffsDescend := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT C₁ C₂ S U hS hGd h8 n hn L Ψ hΨ r β γ hβL hli hγ hΨe j γ' hC'
  obtain ⟨hCl, hG2, a, D, e₁, e₂, c₁, c₂, B, t, hgen, hFa, hFB, hk₁, hk₂, hFL, htU, htL, hsum, hform⟩ := hΨ
  obtain ⟨g, hgmem, hg⟩ := hK3 p K k Ω hp hU h T hT C₁ C₂ S U hS hGd L hCl hG2 n hn a D e₁ e₂ c₁ c₂ B
    hgen hFa hFB hk₁ hk₂ hFL hsum
  have hΨg : ∀ x, Ψ x = g x ^ p * S.ev t := by
    intro x
    obtain ⟨y₁, y₂, h₁, h₂, h₁₂⟩ := exists_lifts_add_eq_smul_rep S x
    rw [hform x y₁ y₂ h₁ h₂ h₁₂, hg x y₁ y₂ h₁ h₂ h₁₂, mul_comm]
  have hpn : 1 ≤ p * n := Nat.mul_pos hp.pos hn
  have hEq : ∀ i, S.IsEquivariantFamily₃ (k0 K k Ω) (γ i) := fun i =>
    (h0 p K k Ω hp hU h T hT C₁ C₂ S U hS hGd (p * n) hpn).1.1 (γ i) (hγ i)
  have hEx : ∀ i x, γ i x ∈ S.E (k0 K k Ω) x := fun i x => (hEq i).1 x
  choose a' ha' hsum' using fun i x => hP p K k Ω hp hU h T hT C₁ C₂ S hS x (γ i x) (hEx i x)
  set γc : Fin r → S.X → Ω := fun i x => a' i x (p - 1) (p - 1) with hγc
  have hCc : ∀ i, S.C p (k0 K k Ω) (γ i) (γc i) := fun i x => ⟨a' i x, ha' i x, hsum' i x, rfl⟩
  have hcv : ∀ x, ∑ i, β i * γc i x = g x * S.ev (C2 p S.Δ₁ S.Δ₂ t) := fun x =>
    hCv2 p K k Ω hp hU h T hT C₁ C₂ S hS L hCl hG2 t htL r γ γc β (g x) x hEq hCc hβL (hgmem x)
      (by rw [← hΨe x, hΨg x])
  have hC2U : C2 p S.Δ₁ S.Δ₂ t ∈ U a D :=
    (hGd.1 a D hgen ⟨⟨e₁, c₁, hk₁⟩, ⟨e₂, c₂, hk₂⟩⟩).2.2.2.2 t htU
  have hyp106 : C2 p S.Δ₁ S.Δ₂ t ∈ RationalTensorSubgroup C₁ C₂ L :=
    cartierTensor_mem_TL p S.Δ₁ S.Δ₂ L (hCa p K k Ω hp hU C₁ hS.1 S.Δ₁ L hCl)
      (hCa p K k Ω hp hU C₂ hS.2.1 S.Δ₂ L hCl) htL
  have hGn : S.IsGenericFamilyDatum h (k0 K k Ω) U n L (fun x => g x * S.ev (C2 p S.Δ₁ S.Δ₂ t)) := by
    refine ⟨hCl, hG2, a, D, e₁, e₂, c₁, c₂, B, _, hgen, hFa, hFB, hk₁, hk₂, hFL, hC2U, hyp106, hsum, ?_⟩
    intro x y₁ y₂ h₁ h₂ h₁₂
    show g x * _ = _
    rw [hg x y₁ y₂ h₁ h₂ h₁₂]
    ring
  have hΦ := (h0 p K k Ω hp hU h T hT C₁ C₂ S U hS hGd n hn).1.2 L _ hGn
  obtain ⟨m, l, δ, hδ⟩ := Submodule.mem_span_set'.1 hΦ
  have hδEq : ∀ i, S.IsEquivariantFamily₃ (k0 K k Ω) (δ i : S.X → Ω) := fun i =>
    (h0 p K k Ω hp hU h T hT C₁ C₂ S U hS hGd n hn).1.1 _ (δ i).2
  obtain ⟨π, hπ⟩ := exists_dual_of_linearIndependent (M := k0 K k Ω) hli j
  have hval : ∀ x, γc j x = ∑ i, ((π (l i : Ω) : k0 K k Ω) : Ω) * (δ i : S.X → Ω) x := by
    intro x
    have hδx : ∑ i, (l i : Ω) * (δ i : S.X → Ω) x = g x * S.ev (C2 p S.Δ₁ S.Δ₂ t) := by
      have := congrFun hδ x
      rw [Finset.sum_apply] at this
      rw [← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.smul_apply, intermediateField_smul_eq_mul]
    set cc : Fin (r + m) → Ω := Fin.append β fun i => -((l i : L) : Ω)
    set vv : Fin (r + m) → Ω := Fin.append (fun i => γc i x) fun i => (δ i : S.X → Ω) x
    have hcc : ∀ i, cc i ∈ L := by
      intro i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp only [cc, Fin.append_left]; exact hβL i
      · simp only [cc, Fin.append_right]; exact neg_mem (l i).2
    have halg : ∀ i, IsAlgebraic (S.E₀ (k0 K k Ω)) (vv i) := by
      intro i
      have hE : vv i ∈ S.E (k0 K k Ω) x := by
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i
        · simp only [vv, Fin.append_left]; exact ha' i x (p - 1) (p - 1)
        · simp only [vv, Fin.append_right]; exact (hδEq i).1 x
      exact (PadicSections.G.FieldOfSumSeparable.sep_holds p K k Ω hp hU h T hT C₁ C₂ S hS x _ hE).isIntegral.isAlgebraic
    have hrel : ∑ i, cc i * vv i = 0 := by
      rw [Fin.sum_univ_add]
      simp only [cc, vv, Fin.append_left, Fin.append_right, neg_mul, Finset.sum_neg_distrib]
      rw [hcv x, hδx, add_neg_cancel]
    have hL := hL2 p K k Ω hp hU h T hT C₁ C₂ S hS L hCl hG2 π (r + m) cc vv hcc halg hrel
    rw [Fin.sum_univ_add] at hL
    simp only [cc, vv, Fin.append_left, Fin.append_right, map_neg, hπ] at hL
    simp only [IntermediateField.coe_neg, neg_mul, Finset.sum_neg_distrib] at hL
    have hs : ∑ i, ((if i = j then (1 : k0 K k Ω) else 0 : k0 K k Ω) : Ω) * γc i x = γc j x := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb; simp [hb]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hs] at hL
    linear_combination hL
  have hγcN : γc j ∈ S.NN h (k0 K k Ω) U n := by
    have : γc j = ∑ i, (π (l i : Ω)) • (δ i : S.X → Ω) := by
      funext x
      rw [hval x, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.smul_apply, intermediateField_smul_eq_mul]
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (δ i).2
  have heq : γ' = γc j := by
    funext x
    obtain ⟨b, hb, hγb, hγ'b⟩ := hC' x
    have := hUq p K k Ω hp hU h T hT C₁ C₂ S hS x b (a' j x) hb (ha' j x) (by rw [← hγb, ← hsum' j x])
      (p - 1) (p - 1) (Nat.sub_lt hp.pos one_pos) (Nat.sub_lt hp.pos one_pos)
    rw [hγ'b, this]
  rw [heq]
  exact hγcN

end PadicSections.G.Mv
