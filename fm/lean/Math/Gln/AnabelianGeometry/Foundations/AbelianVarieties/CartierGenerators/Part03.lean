import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.CartierGenerators.AutomorphyFactorRational
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullback.TrivialDivisor

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem fx_nsmul_point {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {T : ThetaVarietyData K Ω}
    {L : IntermediateField K Ω} {X : T.M} (hX : T.IsFixedOverSubfield L X) (n : ℕ) : T.IsFixedOverSubfield L (n • X) :=
  fun σ hσ => by
    rw [show σ • (n • X) = n • (σ • X) from map_nsmul (DistribSMul.toAddMonoidHom T.M σ) n X, hX σ hσ]

theorem chi_cancel {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (T : ThetaVarietyData K Ω) (l : T.Λ)
    (m : ℕ) (X : T.M) : T.χv (-(m • l)) X * T.χv l (m • X) = 1 := by
  unfold ThetaVarietyData.χv
  rw [← Units.val_mul, ← toMul_add, map_neg, map_nsmul, map_nsmul]
  simp

theorem dn_update {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {p : ℕ} {k : Type}
    [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω] {h : ℕ} {T : ThetaVarietyData K Ω}
    (hT : T.IsThetaVariety p k h) {N : ℕ} (B : Fin N → T.M) (i : Fin N) (μ : T.Λ) (X : T.M) :
    T.ThetaTranslateProduct (Function.update B i (B i + μ)) X = T.c μ * T.χv μ (X + B i) * T.ThetaTranslateProduct B X := by
  unfold ThetaVarietyData.ThetaTranslateProduct
  conv_lhs => rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  conv_rhs => rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  rw [Function.update_self]
  rw [Finset.prod_congr rfl (fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])]
  have : X + (B i + μ) = (X + B i) + μ := by abel
  rw [this, hT.o1]
  ring

theorem sum_update_add₃ {M : Type} [AddCommGroup M] {N : ℕ} (B : Fin N → M) (i : Fin N) (v : M) :
    ∑ j, Function.update B i (B i + v) j = ∑ j, B j + v := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have he : (Finset.univ \ {i} : Finset (Fin N)) = Finset.univ.erase i := by
    ext j; simp [and_comm]
  rw [he]; abel

theorem theta_ratio_mul_automorphyFactor {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {p : ℕ} {k : Type}
    [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω] {h : ℕ} {T : ThetaVarietyData K Ω}
    (hT : T.IsThetaVariety p k h) (lt : T.Λ) (a a₁ : T.M) (ha1 : a₁ = a + lt) (c0 : Ωˣ) (y b : T.M)
    (hθ : T.ϑ (y + b) ≠ 0) :
    ((T.c lt : Ω) * T.χv lt (a + b)) * ((c0 : Ω) * (T.ϑ (y + a + b) / T.ϑ (y + b))) =
      ((c0 * (Additive.toMul (T.χ lt y))⁻¹ : Ωˣ) : Ω) * (T.ϑ (y + a₁ + b) / T.ϑ (y + b)) := by
  have e1 : y + a₁ + b = (y + (a + b)) + lt := by rw [ha1]; abel
  have e2 : y + a + b = y + (a + b) := by abel
  rw [e1, hT.o1, e2, automorphyCharacter_map_add T lt y (a + b)]
  have hu : ((Additive.toMul (T.χ lt y) : Ωˣ) : Ω) = T.χv lt y := rfl
  rw [Units.val_mul, Units.val_inv_eq_inv_val, hu]
  have h1 : T.χv lt y ≠ 0 := Units.ne_zero _
  field_simp

theorem generatorReducesToGenericMultiple_holds (hPp : MultiplicationByIntegerProperty) : GeneratorReducesToGenericMultiple := by
  intro p K k Ω _ _ _ _ _ _ _ hp hum h T hT C₁ C₂ S U hS hGd h8 n hn L Ψ hΨ
  obtain ⟨a, hCl, hG2, D, e₁, e₂, c₁, c₂, B, t, hgen, hfa, hB, hK1, hK2, he, ht, htL, hsum, hform⟩ :=
    exists_isGeneratorAtPoint S h _ U _ L Ψ hΨ
  obtain ⟨a', hlam, hgen', hfa'⟩ := exists_generic_prime_smul_sub_mem_lattice hPp hp hum hT L hCl a hgen hfa
  let lt : T.Λ := ⟨p • a' - a, hlam⟩
  have hltv : (lt : T.M) = p • a' - a := rfl
  have ha1 : p • a' = a + (lt : T.M) := by rw [hltv]; abel
  have hfl : T.IsFixedOverSubfield L (lt : T.M) := fun σ hσ => by
    rw [hltv, smul_sub, fx_nsmul_point hfa' p σ hσ, hfa σ hσ]
  let s : T.M → Ω := fun b => (T.c lt : Ω) * T.χv lt (a + b)
  have hs : ∀ b, s b ≠ 0 := fun b => mul_ne_zero (T.c lt).ne_zero (Units.ne_zero _)
  have hsL : ∀ b, T.IsFixedOverSubfield L b → s b ∈ L := fun b hb =>
    automorphyFactor_mem_of_fx hp hum hT hCl lt hfl (a + b) (PointFieldValueMembership.fixedBy_add₃ L hfa hb)
  have hK1' := section_family_rescale hp hum hS.1 hK1 s hs
    (a₁ := p • a') (c' := fun V y => c₁ V y * (Additive.toMul (T.χ lt y))⁻¹)
    (fun V y b _ hθ => theta_ratio_mul_automorphyFactor hT lt a _ ha1 (c₁ V y) y b hθ)
  have hK2' := section_family_rescale hp hum hS.2.1 hK2 s hs
    (a₁ := p • a') (c' := fun V y => c₂ V y * (Additive.toMul (T.χ lt y))⁻¹)
    (fun V y b _ hθ => theta_ratio_mul_automorphyFactor hT lt a _ ha1 (c₂ V y) y b hθ)
  have hpn : 0 < p * n := Nat.mul_pos hp.pos hn
  let i0 : Fin (p * n) := ⟨0, hpn⟩
  let μ : T.Λ := -(S.m • lt)
  have hμv : (μ : T.M) = -(S.m • (lt : T.M)) := by simp [μ]
  have hfμ : T.IsFixedOverSubfield L (μ : T.M) := by rw [hμv]; exact fx_neg_point (fx_nsmul_point hfl S.m)
  let B₁ := Function.update B i0 (B i0 + μ)
  have hsum₁ : ∑ j, B₁ j = (p * n) • S.b₀ - S.m • (p • a') := by
    rw [sum_update_add₃, hsum, hμv, ha1, smul_add]; abel
  have hB₁ : ∀ j, T.IsFixedOverSubfield L (B₁ j) := by
    intro j
    by_cases hj : j = i0
    · subst hj; simp only [B₁, Function.update_self]; exact PointFieldValueMembership.fixedBy_add₃ L (hB i0) hfμ
    · simp only [B₁, Function.update_of_ne hj]; exact hB j
  have hK2a : K2 T S.π₁ S.π₂ a D := ⟨⟨e₁, c₁, hK1⟩, ⟨e₂, c₂, hK2⟩⟩
  have htA : t ∈ U (p • a') D := by
    rw [ha1, (hGd.1 a D hgen hK2a).2.1 lt lt.2]; exact ht
  have hgenA : T.Gen h (k0 K k Ω) (p • a') := by
    rw [ha1]; exact (generic_add_lattice_iff hT _ a lt lt.2).2 hgen
  have heL : ∀ b, T.IsFixedOverSubfield L b → s b • e₁ b ∈ C₁.FunctionSubfieldOver L ∧ s b • e₂ b ∈ C₂.FunctionSubfieldOver L := by
    intro b hb
    refine ⟨?_, ?_⟩
    · rw [Algebra.smul_def]
      exact Subfield.mul_mem _ (Subfield.subset_closure (Or.inr ⟨s b, hsL b hb, rfl⟩)) (he b hb).1
    · rw [Algebra.smul_def]
      exact Subfield.mul_mem _ (Subfield.subset_closure (Or.inr ⟨s b, hsL b hb, rfl⟩)) (he b hb).2
  let κ₀ : Ω := (T.c μ : Ω) * T.χv μ (B i0)
  have hκ₀L : κ₀ ∈ L := automorphyFactor_mem_of_fx hp hum hT hCl μ hfμ (B i0) (hB i0)
  have hκ₀ : κ₀ ≠ 0 := mul_ne_zero (T.c μ).ne_zero (Units.ne_zero _)
  refine ⟨a', κ₀⁻¹, fun x => κ₀ * Ψ x, L.inv_mem hκ₀L, fun x => by field_simp, hgen', hfa', hCl, hG2, D,
    (fun b => s b • e₁ b), (fun b => s b • e₂ b), _, _, B₁, t, hgenA, fx_nsmul_point hfa' p, hB₁,
    hK1', hK2', heL, htA, htL, hsum₁, ?_⟩
  intro x y₁ y₂ hy₁ hy₂ hy
  show κ₀ * Ψ x = _
  simp only [B₁]
  rw [hform x y₁ y₂ hy₁ hy₂ hy, dn_update hT B i0 μ]
  have hχ := chi_cancel T lt S.m (S.rep x)
  rw [← hy, automorphyCharacter_map_add T lt y₁ y₂] at hχ
  have hsplit := automorphyCharacter_map_add T μ (S.rep x) (B i0)
  simp only [Units.val_mul, Units.val_inv_eq_inv_val]
  have hu1 : ((Additive.toMul (T.χ lt y₁) : Ωˣ) : Ω) = T.χv lt y₁ := rfl
  have hu2 : ((Additive.toMul (T.χ lt y₂) : Ωˣ) : Ω) = T.χv lt y₂ := rfl
  rw [hu1, hu2, hsplit]
  have hμeq : μ = -(S.m • lt) := rfl
  rw [← hμeq] at hχ
  have n1 : T.χv lt y₁ ≠ 0 := Units.ne_zero _
  have n2 : T.χv lt y₂ ≠ 0 := Units.ne_zero _
  have n3 : (c₁ S.P₁ y₁ : Ω) ≠ 0 := Units.ne_zero _
  have n4 : (c₂ S.P₂ y₂ : Ω) ≠ 0 := Units.ne_zero _
  have hθ : T.ϑ (S.rep x + S.b₀) ^ (p * n) ≠ 0 := pow_ne_zero _ (hS.2.2.2.2.2.2.2 x)
  simp only [κ₀]
  field_simp
  linear_combination (-(T.χv μ (B i0) * S.ev t * T.ThetaTranslateProduct B (S.rep x))) * hχ

end PadicSections.G.Mv
