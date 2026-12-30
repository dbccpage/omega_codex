import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.CartierThetaSections.TensorProjection

noncomputable section

open Classical

open scoped TensorProduct

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem exists_projection_sum_smul_ne_zero {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω)
    {F : Type} [AddCommGroup F] [Module Ω F] {ι : Type} [Fintype ι] (c : ι → Ω) (v : ι → F)
    (h : ∑ j, c j • v j ≠ 0) : ∃ π : Ω →ₗ[L] L, ∑ j, ((π (c j) : L) : Ω) • v j ≠ 0 := by
  by_contra hall
  push Not at hall
  apply h
  set s : Submodule L Ω := Submodule.span L (Set.range c)
  have : FiniteDimensional L s := FiniteDimensional.span_of_finite L (Set.finite_range c)
  have : Module.Free L s := Module.Free.of_divisionRing L s
  set ω : Module.Basis (Fin (Module.finrank L s)) L s := Module.finBasis L s
  have hcs : ∀ j, c j ∈ s := fun j => Submodule.subset_span ⟨j, rfl⟩
  choose g hg using fun k => LinearMap.exists_extend (ω.coord k)
  have hgc : ∀ k j, g k (c j) = ω.repr ⟨c j, hcs j⟩ k := by
    intro k j
    have := congrArg (fun f => f ⟨c j, hcs j⟩) (hg k)
    simpa using this
  have hcj : ∀ j, c j = ∑ k, ((ω.repr ⟨c j, hcs j⟩ k : L) : Ω) * (ω k : Ω) := by
    intro j
    have := congrArg (Subtype.val) (ω.sum_repr ⟨c j, hcs j⟩)
    refine this.symm.trans ?_
    rw [Submodule.coe_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Submodule.coe_smul, Algebra.smul_def]
    rfl
  calc ∑ j, c j • v j = ∑ j, ∑ k, (ω k : Ω) • (((ω.repr ⟨c j, hcs j⟩ k : L) : Ω) • v j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        refine (congrArg (· • v j) (hcj j)).trans ?_
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [smul_smul, mul_comm]
    _ = ∑ k, (ω k : Ω) • ∑ j, ((g k (c j) : L) : Ω) • v j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hgc]
    _ = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [hall (g k), smul_zero]

theorem mem_functionsOver_of_pow_mem (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC : C.IsCurveModel) {L : IntermediateField K Ω} (hL : IsAlgClosedFiniteTrdeg L) {g : C.F}
    (hg : g ^ p ∈ C.FunctionSubfieldOver L) : g ∈ C.FunctionSubfieldOver L := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := hU.1
  have : CharP C.F p := charP_of_injective_algebraMap (algebraMap K C.F).injective p
  have : IsAlgClosed L := hL.1
  set R : Subalgebra Ω C.F := Algebra.adjoin Ω (C.FunctionSubfieldOver L : Set C.F)
  have hRsp : ∀ y ∈ R, y ∈ Submodule.span Ω (C.FunctionSubfieldOver L : Set C.F) := by
    intro y hy
    rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at hy
    refine Submodule.span_mono ?_ hy
    exact (Submonoid.closure_le (S := (C.FunctionSubfieldOver L).toSubmonoid)).2 (fun x hx => hx)
  have hgcl : g ∈ Subfield.closure (R : Set C.F) := by
    have htop : C.FunctionSubfieldOver ⊤ = ⊤ := hC.2.2.2.2.1
    have hgt : g ∈ C.FunctionSubfieldOver ⊤ := by rw [htop]; trivial
    refine (Subfield.closure_le.2 ?_) hgt
    rintro x (hx | ⟨c, -, rfl⟩)
    · exact Subfield.subset_closure (Algebra.subset_adjoin (Subfield.subset_closure (Or.inl hx)))
    · exact Subfield.subset_closure (R.algebraMap_mem c)
  obtain ⟨y, hy, z, hz, rfl⟩ := Subfield.mem_closure_iff.1 hgcl
  have hyR : y ∈ R := (Subring.closure_le (t := R.toSubring)).2 (fun x hx => hx) hy
  have hzR : z ∈ R := (Subring.closure_le (t := R.toSubring)).2 (fun x hx => hx) hz
  by_cases hz0 : z = 0
  · rw [hz0, div_zero]; exact (C.FunctionSubfieldOver L).zero_mem
  obtain ⟨n, α, a, hαa⟩ := Submodule.mem_span_set'.1 (hRsp y hyR)
  obtain ⟨m, β, b, hβb⟩ := Submodule.mem_span_set'.1 (hRsp z hzR)
  set h₀ := (y / z) ^ p with hh₀
  have hpow : ∀ {r : ℕ} (γ : Fin r → Ω) (x : Fin r → C.F),
      (∑ i, γ i • x i) ^ p = ∑ i, γ i ^ p • x i ^ p := by
    intro r γ x
    rw [sum_pow_char]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_pow]
  have hzp : z ^ p ≠ 0 := pow_ne_zero _ hz0
  have hrel : y ^ p = h₀ * z ^ p := by
    rw [hh₀, div_pow]; field_simp
  obtain ⟨π, hπ⟩ := exists_projection_sum_smul_ne_zero L (fun j => β j ^ p) (fun j => (b j : C.F) ^ p)
    (by rw [← hpow, hβb]; exact hzp)
  set ι := Fin n ⊕ Fin m
  have hLD := sum_projection_smul_eq_zero₂ p K k Ω hp hU C hC L π ι
    (Sum.elim (fun i => α i ^ p) (fun j => -(β j ^ p)))
    (Sum.elim (fun i => (a i : C.F) ^ p) (fun j => h₀ * (b j : C.F) ^ p))
    (fun i => by cases i with
      | inl i => exact pow_mem (a i).2 p
      | inr j => exact mul_mem hg (pow_mem (b j).2 p))
    (by
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, neg_smul, Finset.sum_neg_distrib]
      rw [← hpow, hαa]
      have : ∑ j, β j ^ p • (h₀ * (b j : C.F) ^ p) = h₀ * z ^ p := by
        rw [← hβb, hpow, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_smul_comm]
      rw [this, hrel]; exact add_neg_cancel _)
  rw [Fintype.sum_sum_type] at hLD
  simp only [Sum.elim_inl, Sum.elim_inr, map_neg, IntermediateField.coe_neg, neg_smul,
    Finset.sum_neg_distrib] at hLD
  choose lam hlam using fun i => IsAlgClosed.exists_pow_nat_eq (π (α i ^ p)) hp.pos
  choose mu hmu using fun j => IsAlgClosed.exists_pow_nat_eq (π (β j ^ p)) hp.pos
  set y' : C.F := ∑ i, ((lam i : L) : Ω) • (a i : C.F)
  set z' : C.F := ∑ j, ((mu j : L) : Ω) • (b j : C.F)
  have hy'L : y' ∈ C.FunctionSubfieldOver L := sum_mem fun i _ => by
    rw [Algebra.smul_def]
    exact mul_mem (Subfield.subset_closure (Or.inr ⟨_, (lam i).2, rfl⟩)) (a i).2
  have hz'L : z' ∈ C.FunctionSubfieldOver L := sum_mem fun j _ => by
    rw [Algebra.smul_def]
    exact mul_mem (Subfield.subset_closure (Or.inr ⟨_, (mu j).2, rfl⟩)) (b j).2
  have hy'p : y' ^ p = ∑ i, ((π (α i ^ p) : L) : Ω) • (a i : C.F) ^ p := by
    rw [hpow]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hlam i, IntermediateField.coe_pow]
  have hz'p : z' ^ p = ∑ j, ((π (β j ^ p) : L) : Ω) • (b j : C.F) ^ p := by
    rw [hpow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hmu j, IntermediateField.coe_pow]
  have hz'0 : z' ≠ 0 := by
    intro h0; apply hπ; rw [← hz'p, h0, zero_pow hp.ne_zero]
  have hfin : (y' / z') ^ p = (y / z) ^ p := by
    rw [div_pow, hy'p, hz'p]
    rw [div_eq_iff (by rw [← hz'p]; exact pow_ne_zero _ hz'0)]
    rw [add_neg_eq_zero] at hLD
    rw [hLD, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_smul_comm]
  have heq : y / z = y' / z' := (frobenius_inj C.F p) (by simp only [frobenius_def]; exact hfin.symm)
  rw [heq]
  exact div_mem hy'L hz'L

theorem cartier_mem_functionsOver_of_closed (hDe2 : DerivationStatementTwo) (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) {L : IntermediateField K Ω} (hL : IsAlgClosedFiniteTrdeg L) {f : C.F}
    (hf : f ∈ C.FunctionSubfieldOver L) : Δ.CartierOperator p f ∈ C.FunctionSubfieldOver L := by
  refine mem_functionsOver_of_pow_mem p K k Ω hp hU C hC hL ?_
  rw [(cartierOperatorStatement_of_derivation hDe2 p K k Ω hp hU C hC Δ).1]
  refine neg_mem ?_
  have hdr := ((hDe2 p K k Ω hp hU C hC Δ).2.2.2 L).2
  clear hU
  induction p - 1 with
  | zero => simpa using hf
  | succ r ih => rw [Function.iterate_succ_apply']; exact hdr _ ih

theorem cartierPreservesRationalPart_of_de2 (hDe2 : DerivationStatementTwo) : CartierPreservesRationalPart := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C₁ C₂ hC₁ hC₂ Δ₁ Δ₂ L hL t ht
  obtain ⟨n, x, x', hxx, rfl⟩ := exists_sum_tmul_of_mem_rationalTensorSubgroup C₁ C₂ L ht
  rw [map_sum]
  refine sum_mem fun i _ => ?_
  rw [cartierTensor_tmul (tensorDifferentialAuxiliaryA_of_cartierOperator (cartierOperatorStatement_of_derivation hDe2)) hp hU C₁ C₂ hC₁ hC₂ Δ₁ Δ₂]
  exact AddSubgroup.subset_closure ⟨_, cartier_mem_functionsOver_of_closed hDe2 p K k Ω hp hU C₁ hC₁ Δ₁ hL (hxx i).1, _,
    cartier_mem_functionsOver_of_closed hDe2 p K k Ω hp hU C₂ hC₂ Δ₂ hL (hxx i).2, rfl⟩

end PadicSections.G.Mv
