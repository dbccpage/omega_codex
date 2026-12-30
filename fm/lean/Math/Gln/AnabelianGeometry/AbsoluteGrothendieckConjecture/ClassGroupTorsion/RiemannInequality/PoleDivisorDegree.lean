import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.RiemannInequality.PoleDivisor

namespace AbsoluteGrothendieck.ClassGroupPTorsion.C
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg LL dm Dv IsRiemannGenus)
open scoped IntermediateField 
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]


theorem pow_mul_mem_riemannRochSpace_poleDivisor₂ {f : F} (hf : Transcendental k f) {ι : Type} [Fintype ι] (u : ι → F)
    (hu : ∀ i, u i ≠ 0) (m : ℕ) (a : Fin (m + 1)) (j : ι) :
    f ^ (a : ℕ) * u j ∈ RiemannRochSubmodule₅ ((m : ℤ) • poleDivisor₇ k f + ∑ i, poleDivisor₇ k (u i)) := by
  rw [mem_riemannRochSpace]; right; intro V
  have hf0 := ne_zero_of_transcendental₄ hf
  rw [ord_mul V (pow_ne_zero _ hf0) (hu j), ord_pow]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.finsetSum_apply]
  have h1 := pr_pd_le f V
  have h2 := poleDivisor_apply_nonneg₂ f V
  have h3 := pr_pd_le (u j) V
  have h4 : poleDivisor₇ k (u j) V ≤ ∑ i, poleDivisor₇ k (u i) V :=
    Finset.single_le_sum (f := fun i => poleDivisor₇ k (u i) V) (fun i _ => poleDivisor_apply_nonneg₂ _ V)
      (Finset.mem_univ j)
  have ha : (a : ℕ) ≤ m := Nat.lt_succ_iff.1 a.2
  have ha' : ((a : ℕ) : ℤ) ≤ m := by exact_mod_cast ha
  have ha0 : (0 : ℤ) ≤ ((a : ℕ) : ℤ) := by positivity
  have h5 : ((a : ℕ) : ℤ) * ord V f ≥ -(((a : ℕ) : ℤ) * poleDivisor₇ k f V) := by nlinarith
  have h6 : ((a : ℕ) : ℤ) * poleDivisor₇ k f V ≤ m * poleDivisor₇ k f V := mul_le_mul_of_nonneg_right ha' h2
  linarith

theorem card_mul_le_dim_riemann_key {f : F} (hf : Transcendental k f) {ι : Type} [Fintype ι] (u : ι → F)
    (hu : LinearIndependent k⟮f⟯ u) (m : ℕ) :
    (Fintype.card ι : ℤ) * (m + 1) ≤ dm k (LL ((m : ℤ) • poleDivisor₇ k f + ∑ i, poleDivisor₇ k (u i))) := by
  set D := (m : ℤ) • poleDivisor₇ k f + ∑ i, poleDivisor₇ k (u i)
  have hu0 : ∀ i, u i ≠ 0 := fun i => hu.ne_zero i
  let b : Fin (m + 1) → k⟮f⟯ :=
    fun a => (⟨f, IntermediateField.mem_adjoin_simple_self k f⟩ : k⟮f⟯) ^ (a : ℕ)
  have hb : LinearIndependent k b := by
    apply LinearIndependent.of_comp (IntermediateField.val k⟮f⟯).toLinearMap
    have : ((IntermediateField.val k⟮f⟯).toLinearMap ∘ b) = fun a : Fin (m + 1) => f ^ (a : ℕ) := by
      funext a; simp [b]
    rw [this]; exact linearIndependent_pow_of_transcendental₁₃ hf (m + 1)
  have hw := linearIndependent_smul hb hu
  have hmem : ∀ p : Fin (m + 1) × ι, b p.1 • u p.2 ∈ RiemannRochSubmodule₅ D := fun p => by
    have : b p.1 • u p.2 = f ^ (p.1 : ℕ) * u p.2 := by simp [b, Algebra.smul_def]
    rw [this]; exact pow_mul_mem_riemannRochSpace_poleDivisor₂ hf u hu0 m p.1 p.2
  let w : Fin (m + 1) × ι → RiemannRochSubmodule₅ D := fun p => ⟨b p.1 • u p.2, hmem p⟩
  have hw' : LinearIndependent k w := LinearIndependent.of_comp (RiemannRochSubmodule₅ D).subtype hw
  have := finiteDimensional_riemannRochSpace₂ D
  have h1 := hw'.fintype_card_le_finrank
  rw [Fintype.card_prod, Fintype.card_fin] at h1
  rw [riemannRochDim_eq_finrank]
  have h2 : (((m + 1) * Fintype.card ι : ℕ) : ℤ) ≤ (Module.finrank k (RiemannRochSubmodule₅ D) : ℤ) := by exact_mod_cast h1
  push_cast at h2
  linarith

theorem sum_poleDivisor_nonneg₂ {ι : Type} [Fintype ι] (u : ι → F) : (0 : Dv k F) ≤ ∑ i, poleDivisor₇ k (u i) :=
  Finsupp.le_def.2 fun V => by
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.finsetSum_apply]
    exact Finset.sum_nonneg fun i _ => poleDivisor_apply_nonneg₂ _ V

theorem divisor_deg_nonneg₄ {D : Dv k F} (h : 0 ≤ D) : 0 ≤ deg D := by
  simpa [deg_zero] using deg_mono h

theorem card_le_deg_poleDivisor_of_linearIndependent {f : F} (hf : Transcendental k f) {ι : Type} [Fintype ι] (u : ι → F)
    (hu : LinearIndependent k⟮f⟯ u) : (Fintype.card ι : ℤ) ≤ deg (poleDivisor₇ k f) := by
  have hC := divisor_deg_nonneg₄ (sum_poleDivisor_nonneg₂ (k := k) u)
  have hB := divisor_deg_nonneg₄ (poleDivisor_nonneg₄ (k := k) f)
  by_contra hlt
  push Not at hlt
  set C : Dv k F := ∑ i, poleDivisor₇ k (u i) with hCdef
  set m := (deg C).toNat + 1 with hmdef
  have hm : (m : ℤ) = deg C + 1 := by rw [hmdef]; push_cast; omega
  have hm0 : (0 : ℤ) ≤ m := by positivity
  have h1 := card_mul_le_dim_riemann_key hf u hu m
  have h2 := dim_riemannRochSpace_le_deg_add_one (D := (m : ℤ) • poleDivisor₇ k f + C)
    (add_nonneg (zsmul_nonneg (poleDivisor_nonneg₄ f) hm0) (sum_poleDivisor_nonneg₂ u))
  rw [deg_add, deg_smul] at h2
  have h3 : (deg (poleDivisor₇ k f) + 1) * ((m : ℤ) + 1) ≤ (Fintype.card ι : ℤ) * (m + 1) :=
    mul_le_mul_of_nonneg_right (by omega) (by positivity)
  nlinarith

theorem finiteDimensional_adjoin_of_transcendental₅ {f : F} (hf : Transcendental k f) : FiniteDimensional k⟮f⟯ F := by
  have h : Module.rank k⟮f⟯ F ≤ (deg (poleDivisor₇ k f)).toNat := by
    apply rank_le
    intro s hs
    have := card_le_deg_poleDivisor_of_linearIndependent hf (fun i : s => (i : F)) hs
    simp only [Fintype.card_coe] at this
    omega
  rw [FiniteDimensional, ← Module.rank_lt_aleph0_iff]
  exact lt_of_le_of_lt h Cardinal.natCast_lt_aleph0

theorem finrank_le_deg_poleDivisor₂ {f : F} (hf : Transcendental k f) :
    (Module.finrank k⟮f⟯ F : ℤ) ≤ deg (poleDivisor₇ k f) := by
  have := finiteDimensional_adjoin_of_transcendental₅ hf
  have := card_le_deg_poleDivisor_of_linearIndependent hf _ (Module.finBasis k⟮f⟯ F).linearIndependent
  simpa using this


end
end AbsoluteGrothendieck.ClassGroupPTorsion.C
