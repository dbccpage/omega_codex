import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DerivationLifts.PBasisSpanPowers

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem isPBasisCombination_of_mem_baseFunctionField {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    {C : Cv K Ω} (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) (hd : HasDerivationPBasis p Δ) (L : IntermediateField K Ω)
    {f : C.F} (hf : f ∈ C.F₀) : IsPBasisCombination C p Δ.t₀ L f := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := hU.1
  have : CharP C.F p := charP_of_injective_algebraMap (algebraMap K C.F).injective p
  have hF0L : ∀ g ∈ C.F₀, g ∈ C.FunctionSubfieldOver L := fun g hg => Subfield.subset_closure (Or.inl hg)
  have ht : Δ.t₀ ∈ C.FunctionSubfieldOver L := hF0L _ Δ.h₀
  obtain ⟨b, hb, -⟩ := hd.2.1 Δ.t₀ (by rw [Δ.h₁]; exact one_ne_zero) f
  obtain ⟨w, hwS, hw0, hbw⟩ := exists_common_denominator_span_baseFunctions hC b
  obtain ⟨n, ω, e, hwe⟩ := (Submodule.mem_span_set').1 hwS
  have hbe : ∀ j, ∃ (m : ℕ) (υ : Fin m → Ω) (e' : Fin m → (C.F₀ : Set C.F)),
      ∑ i, υ i • (e' i : C.F) = b j * w := fun j => (Submodule.mem_span_set').1 (hbw j)
  choose m υ e' hυ using hbe
  have hwp : w ^ p = ∑ i, ω i ^ p • ((e i : C.F) ^ p) := by
    rw [← hwe, sum_pow_char]
    exact Finset.sum_congr rfl (fun i _ => smul_pow _ _ _)
  have hbp : ∀ j, (b j * w) ^ p = ∑ i, υ j i ^ p • ((e' j i : C.F) ^ p) := by
    intro j
    rw [← hυ j, sum_pow_char]
    exact Finset.sum_congr rfl (fun i _ => smul_pow _ _ _)
  have hfw : f * w ^ p = ∑ j, (b j * w) ^ p * Δ.t₀ ^ (j : ℕ) := by
    rw [hb, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [mul_pow]; ring
  have hne : ∑ i, ω i ^ p • (e i : C.F) ^ p ≠ 0 := by
    rw [← hwp]; exact pow_ne_zero _ hw0
  obtain ⟨π, hπ⟩ := exists_linearMap_sum_smul_ne_zero L (fun i => ω i ^ p) (fun i => (e i : C.F) ^ p) hne
  set c := ∑ i, ((π (ω i ^ p) : L) : Ω) • (e i : C.F) ^ p with hc
  let u : Fin n ⊕ (Σ j : Fin p, Fin (m j)) → Ω :=
    Sum.elim (fun i => ω i ^ p) (fun q => -(υ q.1 q.2 ^ p))
  let x : Fin n ⊕ (Σ j : Fin p, Fin (m j)) → C.F :=
    Sum.elim (fun i => f * (e i : C.F) ^ p) (fun q => (e' q.1 q.2 : C.F) ^ p * Δ.t₀ ^ (q.1 : ℕ))
  have hx : ∀ o, x o ∈ C.FunctionSubfieldOver L := by
    rintro (i | q)
    · exact Subfield.mul_mem _ (hF0L _ hf) (Subfield.pow_mem _ (hF0L _ (e i).2) _)
    · exact Subfield.mul_mem _ (Subfield.pow_mem _ (hF0L _ (e' q.1 q.2).2) _) (Subfield.pow_mem _ ht _)
  have h0 : ∑ o, u o • x o = 0 := by
    rw [Fintype.sum_sum_type, Fintype.sum_sigma]
    have e1 : ∑ i, u (Sum.inl i) • x (Sum.inl i) = f * w ^ p := by
      rw [hwp, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      exact mul_smul_comm _ _ _ |>.symm
    have e2 : ∀ j, ∑ i, u (Sum.inr ⟨j, i⟩) • x (Sum.inr ⟨j, i⟩) = -((b j * w) ^ p * Δ.t₀ ^ (j : ℕ)) := by
      intro j
      rw [hbp j, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      show (-(υ j i ^ p)) • ((e' j i : C.F) ^ p * Δ.t₀ ^ (j : ℕ)) = _
      rw [neg_smul, smul_mul_assoc]
    rw [e1, Finset.sum_congr rfl (fun j _ => e2 j), Finset.sum_neg_distrib, hfw, add_neg_cancel]
  have hLD := sum_projection_smul_eq_zero placeDivisorFirstStatement_holds hp hU C hC L π u x hx h0
  rw [Fintype.sum_sum_type, Fintype.sum_sigma] at hLD
  have e3 : ∑ i, ((π (u (Sum.inl i)) : L) : Ω) • x (Sum.inl i) = f * c := by
    rw [hc, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    exact mul_smul_comm _ _ _ |>.symm
  set rhs := ∑ j : Fin p, ∑ i : Fin (m j),
    ((π (υ j i ^ p) : L) : Ω) • ((e' j i : C.F) ^ p * Δ.t₀ ^ (j : ℕ)) with hrhs
  have e4 : ∑ j : Fin p, ∑ i : Fin (m j), ((π (u (Sum.inr ⟨j, i⟩)) : L) : Ω) • x (Sum.inr ⟨j, i⟩) =
      -rhs := by
    rw [hrhs, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    show ((π (-(υ j i ^ p)) : L) : Ω) • _ = _
    rw [map_neg, IntermediateField.coe_neg, neg_smul]
    rfl
  rw [e3, e4, ← sub_eq_add_neg, sub_eq_zero] at hLD
  have hcR : IsPBasisCombination C p Δ.t₀ L c := by
    refine ⟨Fin n, inferInstance, fun i => ((π (ω i ^ p) : L) : Ω), fun i => (e i : C.F),
      fun _ => ⟨0, hp.pos⟩, fun i => (π _).2, fun i => hF0L _ (e i).2, ?_⟩
    rw [hc]
    unfold PBasisCombinationValue
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Algebra.smul_def]; simp
  have hrR : IsPBasisCombination C p Δ.t₀ L rhs := by
    refine ⟨Σ j : Fin p, Fin (m j), inferInstance, fun q => ((π (υ q.1 q.2 ^ p) : L) : Ω),
      fun q => (e' q.1 q.2 : C.F), fun q => q.1, fun q => (π _).2, fun q => hF0L _ (e' q.1 q.2).2, ?_⟩
    rw [hrhs]
    unfold PBasisCombinationValue
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
    rw [Algebra.smul_def, mul_assoc]
  have hcL : c ∈ C.FunctionSubfieldOver L := mem_FL_of_isPBasisCombination ht hcR
  have hc0 : c ≠ 0 := hπ
  have hfe : f = (c⁻¹) ^ p * (c ^ (p - 1) * rhs) := by
    rw [← hLD, inv_pow]
    have hpc : c ^ (p - 1) * c = c ^ p := by rw [← pow_succ, Nat.sub_add_cancel hp.pos]
    have hcp : c ^ p ≠ 0 := pow_ne_zero _ hc0
    calc f = f * (c ^ p * (c ^ p)⁻¹) := by rw [mul_inv_cancel₀ hcp, mul_one]
      _ = _ := by rw [← hpc]; ring
  rw [hfe]
  exact isPBasisCombination_pow_char_mul (Subfield.inv_mem _ hcL)
    (isPBasisCombination_mul ht (isPBasisCombination_pow hp.pos ht hcR _) hrR)

end PadicSections.G.Mv
