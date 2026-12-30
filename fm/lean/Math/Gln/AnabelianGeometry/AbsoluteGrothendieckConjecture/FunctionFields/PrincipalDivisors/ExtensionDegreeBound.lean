import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.PrincipalDivisors.PoleDivisor

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem pow_mul_mem_riemannRochSpace_poleDivisor {f : F} (hf : Transcendental k f) {ι : Type} [Fintype ι] (u : ι → F)
    (hu : ∀ i, u i ≠ 0) (m : ℕ) (a : Fin (m + 1)) (j : ι) :
    f ^ (a : ℕ) * u j ∈ RiemannRochSubspace₄ ((m : ℤ) • poleDivisor₆ k f + ∑ i, poleDivisor₆ k (u i)) := by
  rw [mem_riemannRochSpace_iff₆]; right; intro V
  have hf0 := ne_zero_of_transcendental₃ hf
  rw [ord_mul V (pow_ne_zero _ hf0) (hu j), ord_pow]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.finsetSum_apply]
  have h1 := pr_pd_le f V
  have h2 := poleDivisor_apply_nonneg f V
  have h3 := pr_pd_le (u j) V
  have h4 : poleDivisor₆ k (u j) V ≤ ∑ i, poleDivisor₆ k (u i) V :=
    Finset.single_le_sum (f := fun i => poleDivisor₆ k (u i) V) (fun i _ => poleDivisor_apply_nonneg _ V)
      (Finset.mem_univ j)
  have ha : (a : ℕ) ≤ m := Nat.lt_succ_iff.1 a.2
  have ha' : ((a : ℕ) : ℤ) ≤ m := by exact_mod_cast ha
  have ha0 : (0 : ℤ) ≤ ((a : ℕ) : ℤ) := by positivity
  have h5 : ((a : ℕ) : ℤ) * ord V f ≥ -(((a : ℕ) : ℤ) * poleDivisor₆ k f V) := by nlinarith
  have h6 : ((a : ℕ) : ℤ) * poleDivisor₆ k f V ≤ m * poleDivisor₆ k f V := mul_le_mul_of_nonneg_right ha' h2
  linarith

theorem card_mul_le_dim_poleDivisor_key {f : F} (hf : Transcendental k f) {ι : Type} [Fintype ι] (u : ι → F)
    (hu : LinearIndependent k⟮f⟯ u) (m : ℕ) :
    (Fintype.card ι : ℤ) * (m + 1) ≤ dm k (LL ((m : ℤ) • poleDivisor₆ k f + ∑ i, poleDivisor₆ k (u i))) := by
  set D := (m : ℤ) • poleDivisor₆ k f + ∑ i, poleDivisor₆ k (u i)
  have hu0 : ∀ i, u i ≠ 0 := fun i => hu.ne_zero i
  let b : Fin (m + 1) → k⟮f⟯ :=
    fun a => (⟨f, IntermediateField.mem_adjoin_simple_self k f⟩ : k⟮f⟯) ^ (a : ℕ)
  have hb : LinearIndependent k b := by
    apply LinearIndependent.of_comp (IntermediateField.val k⟮f⟯).toLinearMap
    have : ((IntermediateField.val k⟮f⟯).toLinearMap ∘ b) = fun a : Fin (m + 1) => f ^ (a : ℕ) := by
      funext a; simp [b]
    rw [this]; exact linearIndependent_pow_of_transcendental₁₂ hf (m + 1)
  have hw := linearIndependent_smul hb hu
  have hmem : ∀ p : Fin (m + 1) × ι, b p.1 • u p.2 ∈ RiemannRochSubspace₄ D := fun p => by
    have : b p.1 • u p.2 = f ^ (p.1 : ℕ) * u p.2 := by simp [b, Algebra.smul_def]
    rw [this]; exact pow_mul_mem_riemannRochSpace_poleDivisor hf u hu0 m p.1 p.2
  let w : Fin (m + 1) × ι → RiemannRochSubspace₄ D := fun p => ⟨b p.1 • u p.2, hmem p⟩
  have hw' : LinearIndependent k w := LinearIndependent.of_comp (RiemannRochSubspace₄ D).subtype hw
  have := riemannRochSpace_finiteDimensional D
  have h1 := hw'.fintype_card_le_finrank
  rw [Fintype.card_prod, Fintype.card_fin] at h1
  rw [dim_eq_finrank_riemannRochSpace]
  have h2 : (((m + 1) * Fintype.card ι : ℕ) : ℤ) ≤ (Module.finrank k (RiemannRochSubspace₄ D) : ℤ) := by exact_mod_cast h1
  push_cast at h2
  linarith

theorem sum_poleDivisor_nonneg {ι : Type} [Fintype ι] (u : ι → F) : (0 : Dv k F) ≤ ∑ i, poleDivisor₆ k (u i) :=
  Finsupp.le_def.2 fun V => by
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.finsetSum_apply]
    exact Finset.sum_nonneg fun i _ => poleDivisor_apply_nonneg _ V

theorem deg_nonneg_of_effective₇ {D : Dv k F} (h : 0 ≤ D) : 0 ≤ deg D := by
  simpa [deg_zero] using deg_mono h

theorem card_le_deg_poleDivisor₂ {f : F} (hf : Transcendental k f) {ι : Type} [Fintype ι] (u : ι → F)
    (hu : LinearIndependent k⟮f⟯ u) : (Fintype.card ι : ℤ) ≤ deg (poleDivisor₆ k f) := by
  have hC := deg_nonneg_of_effective₇ (sum_poleDivisor_nonneg (k := k) u)
  have hB := deg_nonneg_of_effective₇ (poleDivisor_nonneg₃ (k := k) f)
  by_contra hlt
  push Not at hlt
  set C : Dv k F := ∑ i, poleDivisor₆ k (u i) with hCdef
  set m := (deg C).toNat + 1 with hmdef
  have hm : (m : ℤ) = deg C + 1 := by rw [hmdef]; push_cast; omega
  have hm0 : (0 : ℤ) ≤ m := by positivity
  have h1 := card_mul_le_dim_poleDivisor_key hf u hu m
  have h2 := dim_riemannRoch_le_deg_add_one (D := (m : ℤ) • poleDivisor₆ k f + C) (by rw [deg_add, deg_smul]; nlinarith)
  rw [deg_add, deg_smul] at h2
  have h3 : (deg (poleDivisor₆ k f) + 1) * ((m : ℤ) + 1) ≤ (Fintype.card ι : ℤ) * (m + 1) :=
    mul_le_mul_of_nonneg_right (by omega) (by positivity)
  nlinarith

theorem finiteDimensional_adjoin_of_transcendental₄ {f : F} (hf : Transcendental k f) : FiniteDimensional k⟮f⟯ F := by
  have h : Module.rank k⟮f⟯ F ≤ (deg (poleDivisor₆ k f)).toNat := by
    apply rank_le
    intro s hs
    have := card_le_deg_poleDivisor₂ hf (fun i : s => (i : F)) hs
    simp only [Fintype.card_coe] at this
    omega
  rw [FiniteDimensional, ← Module.rank_lt_aleph0_iff]
  exact lt_of_le_of_lt h Cardinal.natCast_lt_aleph0

theorem finrank_le_deg_poleDivisor {f : F} (hf : Transcendental k f) :
    (Module.finrank k⟮f⟯ F : ℤ) ≤ deg (poleDivisor₆ k f) := by
  have := finiteDimensional_adjoin_of_transcendental₄ hf
  have := card_le_deg_poleDivisor₂ hf _ (Module.finBasis k⟮f⟯ F).linearIndependent
  simpa using this

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
