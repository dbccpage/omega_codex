import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.Clifford.Inequality

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem cl_step (D : Dv k F)
    (IH : ∀ D' : Dv k F, deg D' < deg D → 0 < dm k (LL D') → 0 < dm k (WW D') →
      2 * ((dm k (LL D') : ℤ) - 1) = deg D' → cliffordEqualityAlternatives D')
    (hl : 0 < dm k (LL D)) (hi : 0 < dm k (WW D)) (he : 2 * ((dm k (LL D) : ℤ) - 1) = deg D) : cliffordEqualityAlternatives D := by
  classical
  have hdK := deg_canonical_eq_two_genus_sub_two (k := k) (F := F)
  have hgK := cl_gen (k := k) (F := F)
  have hi0 := hi
  rw [cl_i] at hi
  have hrr := riemann_roch₂ D
  rw [cl_i] at hrr
  have hd0 := cl_deg_nonneg hl
  have hdK' := cl_deg_nonneg hi
  rw [deg_sub] at hdK'
  by_cases h0 : deg D = 0
  · exact Or.inl (principal_of_deg_zero_of_dim_pos h0 hl)
  by_cases hc : deg D = 2 * (gen k F : ℤ) - 2
  · right; left
    obtain ⟨f, hf0, hf⟩ := principal_of_deg_zero_of_dim_pos (by rw [deg_sub]; omega) hi
    refine ⟨f, hf0, fun V => ?_⟩
    rw [ordw_eq_ord_add_ordw_one V hf0, hf V]
    have : dw k (1 : F) V = formOrder₂ V (1 : F) := form_divisor_apply_eq_formOrder 1 V
    simp only [Finsupp.coe_sub, Pi.sub_apply]
    omega
  by_cases h2 : deg D = 2
  · obtain ⟨g, hg0, hg⟩ := (dim_riemannRoch_pos_iff D).mp hl
    have hD1 : 0 ≤ D + dv k g := cl_le fun V => by
      simp only [Finsupp.coe_add, Pi.add_apply, principal_divisor_apply_eq_ord, Finsupp.coe_zero, Pi.zero_apply]
      have := hg V; omega
    have hdD1 : deg (D + dv k g) = deg D := by rw [deg_add, deg_principal_divisor_eq_zero₂, add_zero]
    have hlD1 : dm k (LL (D + dv k g)) = dm k (LL D) := dim_riemannRoch_add_principal D hg0
    rcases cl_low hD1 (by rw [hlD1]; omega) with h | h | h
    · omega
    · exact Or.inr (Or.inr h.1)
    · rw [hdD1] at h; omega
  have h4 : 4 ≤ deg D := by omega
  have hlt : deg D < 2 * (gen k F : ℤ) - 2 := by omega
  haveI := infinite_places (k := k) (F := F)
  obtain ⟨fE, hfE0, hfE⟩ := (dim_riemannRoch_pos_iff (dw k (1 : F) - D)).mp hi
  obtain ⟨E, hEdef⟩ : ∃ E : Dv k F, E = dw k (1 : F) - D + dv k fE := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := cl_le fun V => by
    rw [hEdef]
    simp only [Finsupp.coe_add, Pi.add_apply, principal_divisor_apply_eq_ord, Finsupp.coe_zero, Pi.zero_apply]
    have := hfE V; omega
  have hdE : deg E = deg (dw k (1 : F)) - deg D := by rw [hEdef, deg_add, deg_principal_divisor_eq_zero₂, deg_sub, add_zero]
  have hlE : dm k (LL E) = dm k (LL (dw k (1 : F) - D)) := by rw [hEdef]; exact dim_riemannRoch_add_principal _ hfE0
  obtain ⟨P, hP⟩ : ∃ P, E P ≠ 0 := by
    by_contra hcon; push_neg at hcon
    have : E = 0 := Finsupp.ext hcon
    rw [this, deg_zero] at hdE; omega
  have hEP : 1 ≤ E P := by
    have := cl_le_apply hE0 P
    simp only [Finsupp.coe_zero, Pi.zero_apply] at this; omega
  obtain ⟨Q, hQ⟩ := Infinite.exists_notMem_finset E.support
  have hEQ : E Q = 0 := by rwa [Finsupp.mem_support_iff, not_not] at hQ
  obtain ⟨S2, hS2⟩ : ∃ S2 : Dv k F, S2 = Finsupp.single P 1 + Finsupp.single Q 1 := ⟨_, rfl⟩
  have hS20 : 0 ≤ S2 := by rw [hS2]; exact add_nonneg (cl_single_nonneg P) (cl_single_nonneg Q)
  have hdS2 : deg S2 = 2 := by rw [hS2, deg_add, deg_single, deg_single]; norm_num
  have hS2P : 1 ≤ S2 P := by
    rw [hS2, Finsupp.add_apply, Finsupp.single_eq_same]; have := cl_single_apply_nonneg Q P; omega
  have hS2Q : 1 ≤ S2 Q := by
    rw [hS2, Finsupp.add_apply, Finsupp.single_eq_same]; have := cl_single_apply_nonneg P Q; omega
  have hdiff := dim_riemannRoch_sub_le_deg_sub (sub_le_self D hS20)
  rw [deg_sub, hdS2] at hdiff
  obtain ⟨g1, hg10, hg1⟩ := (dim_riemannRoch_pos_iff (D - S2)).mp (by omega)
  obtain ⟨D1, hyp123⟩ : ∃ D1 : Dv k F, D1 = D + dv k g1 := ⟨_, rfl⟩
  have hD1S : S2 ≤ D1 := cl_le fun V => by
    have := hg1 V
    rw [hyp123]
    simp only [Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply, principal_divisor_apply_eq_ord] at this ⊢
    omega
  have hD10 : 0 ≤ D1 := le_trans hS20 hD1S
  have hdD1 : deg D1 = deg D := by rw [hyp123, deg_add, deg_principal_divisor_eq_zero₂, add_zero]
  have hlD1 : dm k (LL D1) = dm k (LL D) := by rw [hyp123]; exact dim_riemannRoch_add_principal D hg10
  have hsum : D1 ⊓ E + D1 ⊔ E = D1 + E := Finsupp.ext fun V => by
    rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.inf_apply, Finsupp.sup_apply]
    rcases le_total (D1 V) (E V) with h | h
    · rw [inf_eq_left.mpr h, sup_eq_right.mpr h]
    · rw [inf_eq_right.mpr h, sup_eq_left.mpr h, add_comm]
  have hDE : D1 + E = dw k (1 : F) + dv k g1 + dv k fE := by rw [hyp123, hEdef]; abel
  have hsup1 : D1 ⊔ E = D1 + E - D1 ⊓ E := by rw [← hsum]; abel
  have hsup : D1 ⊔ E = dw k (1 : F) - D1 ⊓ E + dv k g1 + dv k fE := by rw [hsup1, hDE]; abel
  have hlsup : dm k (LL (D1 ⊔ E)) = dm k (LL (dw k (1 : F) - D1 ⊓ E)) := by
    rw [hsup, dim_riemannRoch_add_principal _ hfE0, dim_riemannRoch_add_principal _ hg10]
  have hinf0 : 0 ≤ D1 ⊓ E := le_inf hD10 hE0
  have hl' : 0 < dm k (LL (D1 ⊓ E)) := one_le_dim_riemannRoch_of_nonneg hinf0
  have hi' : 0 < dm k (WW (D1 ⊓ E)) := by
    rw [cl_i, ← hlsup]; exact one_le_dim_riemannRoch_of_nonneg (le_trans hE0 le_sup_right)
  have hcl := cliffordInequality_holds (D1 ⊓ E) hl' hi'
  have hrr' := riemann_roch₂ (D1 ⊓ E)
  rw [cl_i, ← hlsup] at hrr'
  have hlat := cl_lat D1 E
  have he' : 2 * ((dm k (LL (D1 ⊓ E)) : ℤ) - 1) = deg (D1 ⊓ E) := by
    rw [hlD1, hlE] at hlat
    omega
  have hltD : deg (D1 ⊓ E) < deg D := by
    by_contra hcon
    push_neg at hcon
    have heq := eq_of_le_of_deg (inf_le_left : D1 ⊓ E ≤ D1) (by omega)
    have := congrArg (fun X : Dv k F => X Q) heq
    simp only [Finsupp.inf_apply] at this
    have h1 : D1 Q ⊓ E Q ≤ E Q := inf_le_right
    have h2 := cl_le_apply hD1S Q
    omega
  have hpos : 1 ≤ deg (D1 ⊓ E) := by
    have hle : Finsupp.single P 1 ≤ D1 ⊓ E := cl_le fun V => by
      rw [Finsupp.inf_apply, Finsupp.single_apply]
      split_ifs with hPV
      · subst hPV
        have := cl_le_apply hD1S P
        exact le_inf (by omega) hEP
      · exact le_inf (cl_le_apply hD10 V) (cl_le_apply hE0 V)
    have := deg_mono hle
    rwa [deg_single] at this
  rcases IH (D1 ⊓ E) hltD hl' hi' he' with ⟨f, hf0, hf⟩ | ⟨f, hf0, hf⟩ | h
  · exfalso
    have : D1 ⊓ E = -dv k f := Finsupp.ext fun V => by rw [Finsupp.neg_apply, principal_divisor_apply_eq_ord, hf V, neg_neg]
    rw [this, deg_neg, deg_principal_divisor_eq_zero₂] at hpos; omega
  · exfalso
    have : D1 ⊓ E = dw k f := Finsupp.ext fun V => by rw [form_divisor_apply_eq_formOrder, hf V]
    rw [this, deg_form_divisor_eq_two_genus_sub_two hf0] at hltD; omega
  · exact Or.inr (Or.inr h)

theorem cliffordEqualityCase_holds : CliffordEqualityCase k F := by
  suffices H : ∀ n : ℕ, ∀ D : Dv k F, deg D ≤ n → 0 < dm k (LL D) → 0 < dm k (WW D) →
      2 * ((dm k (LL D) : ℤ) - 1) = deg D → cliffordEqualityAlternatives D from
    fun D hl hi he => H (deg D).toNat D (Int.self_le_toNat _) hl hi he
  intro n
  induction n with
  | zero =>
    intro D hd hl hi he
    refine cl_step D (fun D' hlt hl' _ _ => ?_) hl hi he
    have := cl_deg_nonneg hl'; push_cast at hd; omega
  | succ n ih =>
    intro D hd hl hi he
    exact cl_step D (fun D' hlt hl' hi' he' => ih D' (by push_cast at hd ⊢; omega) hl' hi' he') hl hi he

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
