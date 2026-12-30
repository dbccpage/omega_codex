import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.PrincipalDivisors.PoleDegreeBound

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem exists_transcendental_function : ∃ f : F, Transcendental k f :=
  ⟨algebraMap (RatFunc k) F RatFunc.X,
    (transcendental_algebraMap_iff (algebraMap (RatFunc k) F).injective).2 (RatFunc.transcendental_X (K := k))⟩

theorem deg_add_one_sub_dim_bounded : ∃ c : ℤ, ∀ D : Dv k F, deg D + 1 - dm k (LL D) ≤ c := by
  obtain ⟨f, hf⟩ := exists_transcendental_function (k := k) (F := F)
  obtain ⟨hfd, hnB⟩ := finrank_eq_deg_poleDivisor hf
  set B := poleDivisor₆ k f with hBdef
  set n := Module.finrank k⟮f⟯ F with hndef
  set u := Module.finBasis k⟮f⟯ F
  set C : Dv k F := ∑ i, poleDivisor₆ k (u i) with hCdef
  have hn : 0 < n := Module.finrank_pos
  have hn' : (1 : ℤ) ≤ n := by exact_mod_cast hn
  have hC : 0 ≤ C := sum_poleDivisor_nonneg _
  have hC' : ∀ V, 0 ≤ C V := fun V => by simpa using Finsupp.le_def.1 hC V
  have hl : ∀ m : ℕ, (n : ℤ) * (m + 1) - deg C ≤ dm k (LL ((m : ℤ) • B)) := fun m => by
    have h1 := card_mul_le_dim_poleDivisor_key hf u u.linearIndependent m
    rw [Fintype.card_fin] at h1
    have hle : (m : ℤ) • B ≤ (m : ℤ) • B + C :=
      Finsupp.le_def.2 fun V => by simp only [Finsupp.add_apply]; linarith [hC' V]
    have h2 := dim_riemannRoch_sub_le_deg_sub hle
    rw [deg_add] at h2
    linarith
  refine ⟨deg C + 1 - n, fun D => ?_⟩
  set E : Dv k F := Finsupp.ofSupportFinite (fun V => max 0 (D V)) (D.finite_support.subset
    (fun V hV => by
      simp only [Function.mem_support] at hV ⊢
      intro h; apply hV; rw [h]; rfl)) with hEdef
  have hEV : ∀ V, E V = max 0 (D V) := fun V => rfl
  have hE0 : 0 ≤ E := Finsupp.le_def.2 fun V => by rw [hEV]; simp
  have hDE : ∀ V, D V ≤ E V := fun V => by rw [hEV]; exact le_max_right _ _
  have hEd := deg_nonneg_of_effective₇ hE0
  have hCd := deg_nonneg_of_effective₇ hC
  set m := (deg C + deg E).toNat with hmdef
  have hm : deg C + deg E ≤ (m : ℤ) := by rw [hmdef]; omega
  have hle : (m : ℤ) • B - E ≤ (m : ℤ) • B := Finsupp.le_def.2 fun V => by
    simp only [Finsupp.sub_apply]; linarith [Finsupp.le_def.1 hE0 V, hEV V, le_max_left 0 (D V)]
  have h3 := dim_riemannRoch_sub_le_deg_sub hle
  rw [deg_sub] at h3
  have h4 := hl m
  have h5 : (1 : ℤ) * ((m : ℤ) + 1) ≤ n * ((m : ℤ) + 1) :=
    mul_le_mul_of_nonneg_right hn' (by positivity)
  have hpos : 0 < dm k (LL ((m : ℤ) • B - E)) := by
    have : (0 : ℤ) < dm k (LL ((m : ℤ) • B - E)) := by linarith
    exact_mod_cast this
  obtain ⟨z, hz0, hz⟩ := (dim_riemannRoch_pos_iff _).1 hpos
  have hDz : D ≤ (m : ℤ) • B + dv k z := Finsupp.le_def.2 fun V => by
    have h6 := hz V
    simp only [Finsupp.sub_apply, Finsupp.add_apply, principal_divisor_apply_eq_ord] at h6 ⊢
    linarith [hDE V]
  have h6 := dim_riemannRoch_sub_le_deg_sub hDz
  rw [dim_riemannRoch_add_principal _ hz0, deg_add, deg_principal_divisor_eq_zero₂, deg_smul, ← hnB] at h6
  linarith

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
