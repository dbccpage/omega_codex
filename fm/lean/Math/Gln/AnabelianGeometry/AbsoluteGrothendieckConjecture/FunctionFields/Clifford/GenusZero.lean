import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.RiemannRoch

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem cl_le {D E : Dv k F} (h : ∀ V : Place k F, D V ≤ E V) : D ≤ E := Finsupp.le_def.mpr h

theorem cl_le_apply {D E : Dv k F} (h : D ≤ E) (V : Place k F) : D V ≤ E V := Finsupp.le_def.mp h V

theorem cl_single_nonneg (P : Place k F) : (0 : Dv k F) ≤ Finsupp.single P 1 :=
  Finsupp.single_nonneg.mpr zero_le_one

theorem cl_const_mem {D : Dv k F} (hD : 0 ≤ D) (c : k) : algebraMap k F c ∈ RiemannRochSubspace₄ D := by
  rw [mem_riemannRochSpace_iff₆]; right; intro V
  rw [ord_const]
  have := cl_le_apply hD V
  simp only [Finsupp.coe_zero, Pi.zero_apply] at this
  omega

theorem cl_trans {f : F} (h : f ∉ RiemannRochSubspace₄ (0 : Dv k F)) : Transcendental k f := by
  intro ha
  obtain ⟨c, rfl⟩ := const_of_algebraic ha
  exact h (cl_const_mem le_rfl c)

theorem cl_ord_of_mem {D : Dv k F} {f : F} (hf : f ∈ RiemannRochSubspace₄ D) (h0 : f ≠ 0) (V : Place k F) : -D V ≤ ord V f :=
  ((mem_riemannRochSpace_iff₆ D f).mp hf).resolve_left h0 V

theorem cl_deg {D : Dv k F} (hD : 0 ≤ D) {f : F} (hf : f ∈ RiemannRochSubspace₄ D) (h0 : f ∉ RiemannRochSubspace₄ (0 : Dv k F)) :
    FiniteDimensional k⟮f⟯ F ∧ 1 ≤ Module.finrank k⟮f⟯ F ∧ (Module.finrank k⟮f⟯ F : ℤ) ≤ deg D := by
  obtain ⟨hfd, heq⟩ := poleDivisorDegree_holds₂ f (cl_trans h0)
  have hf0 : f ≠ 0 := fun h => h0 (h ▸ Submodule.zero_mem _)
  refine ⟨hfd, Nat.succ_le_of_lt Module.finrank_pos, ?_⟩
  rw [heq, deg_eq_finsum]
  refine finsum_le_finsum' ?_ D.finite_support fun V => ?_
  · refine (ord_finite (k := k) f).subset fun V hV => ?_
    simp only [Function.mem_support] at hV ⊢
    intro h; apply hV; rw [h]; simp
  · have h1 := cl_le_apply hD V
    simp only [Finsupp.coe_zero, Pi.zero_apply] at h1
    have h2 := cl_ord_of_mem hf hf0 V
    show max 0 (-ord V f) ≤ D V
    exact max_le h1 (by omega)

theorem cl_exists {D : Dv k F} (hD : 0 ≤ D) (h : 2 ≤ dm k (LL D)) : ∃ f ∈ RiemannRochSubspace₄ D, f ∉ RiemannRochSubspace₄ (0 : Dv k F) := by
  have hle : RiemannRochSubspace₄ (0 : Dv k F) ≤ RiemannRochSubspace₄ D := riemannRochSpace_mono₁₁ hD
  have hne : RiemannRochSubspace₄ (0 : Dv k F) ≠ RiemannRochSubspace₄ D := by
    intro he
    have := dim_riemannRoch_zero (k := k) (F := F)
    rw [dim_eq_finrank_riemannRochSpace, he, ← dim_eq_finrank_riemannRochSpace] at this; omega
  exact SetLike.exists_of_lt (lt_of_le_of_ne hle hne)

theorem cl_trans_of_top {u : F} (h : k⟮u⟯ = ⊤) : Transcendental k u := by
  intro ha
  obtain ⟨c, hc⟩ := const_of_algebraic ha
  obtain ⟨P⟩ := exists_place (k := k) (F := F)
  obtain ⟨t, _, ht⟩ := exists_ord_eq P 1
  have hmem : t ∈ k⟮u⟯ := by rw [h]; exact IntermediateField.mem_top
  have hbot : k⟮u⟯ = ⊥ := by
    rw [IntermediateField.adjoin_simple_eq_bot_iff, hc]; exact IntermediateField.algebraMap_mem _ c
  rw [hbot, IntermediateField.mem_bot] at hmem
  obtain ⟨c', hc'⟩ := hmem
  rw [← hc', ord_const] at ht
  exact zero_ne_one ht

theorem cl_gen_of_top {u : F} (h : k⟮u⟯ = ⊤) : gen k F = 0 := by
  obtain ⟨_, heq⟩ := poleDivisorDegree_holds₂ u (cl_trans_of_top h)
  have h1 : Module.finrank k⟮u⟯ F = 1 := IntermediateField.finrank_eq_one_iff_eq_top.mpr h
  rw [h1] at heq
  have hs : (Function.support fun V : Place k F => max 0 (-ord V u)).Finite := by
    refine (ord_finite (k := k) u).subset fun V hV => ?_
    simp only [Function.mem_support] at hV ⊢
    intro h; apply hV; rw [h]; simp
  set D : Dv k F := Finsupp.ofSupportFinite (fun V : Place k F => max 0 (-ord V u)) hs with hDdef
  have hDV : ∀ V, D V = max 0 (-ord V u) := fun V => rfl
  have hdeg : deg D = 1 := by
    rw [deg_eq_finsum]; exact_mod_cast heq.symm
  have hD0 : 0 ≤ D := cl_le fun V => by rw [hDV]; exact le_max_left _ _
  have hu0 : u ≠ 0 := by
    rintro rfl
    have := hDV; simp [ord_zero] at this
    have h0 : D = 0 := Finsupp.ext fun V => by rw [hDV, ord_zero]; simp
    rw [h0, deg_zero] at hdeg; exact zero_ne_one hdeg
  obtain ⟨W, hW⟩ : ∃ W, D W ≠ 0 := by
    by_contra hc; push_neg at hc
    have h0 : D = 0 := Finsupp.ext hc
    rw [h0, deg_zero] at hdeg; exact zero_ne_one hdeg
  have hWu : ord W u = -D W := by
    rw [hDV] at hW ⊢; rcases le_total 0 (-ord W u) with h | h
    · rw [max_eq_right h]; ring
    · rw [max_eq_left h] at hW; exact absurd rfl hW
  have hWpos : 0 < D W := lt_of_le_of_ne (cl_le_apply hD0 W) (Ne.symm hW)
  have key : ∀ n : ℕ, n + 1 ≤ dm k (LL ((n : ℤ) • D)) := by
    intro n
    induction n with
    | zero => simp [dim_riemannRoch_zero]
    | succ n ih =>
      have hle : (n : ℤ) • D ≤ ((n + 1 : ℕ) : ℤ) • D := cl_le fun V => by
        simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]; push_cast
        have := cl_le_apply hD0 V; simp only [Finsupp.coe_zero, Pi.zero_apply] at this; nlinarith
      have hmem : u ^ (n + 1) ∈ RiemannRochSubspace₄ (((n + 1 : ℕ) : ℤ) • D) := by
        rw [mem_riemannRochSpace_iff₆]; right; intro V
        simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, ord_pow]; push_cast
        have : -D V ≤ ord V u := by rw [hDV]; exact neg_le.mpr (le_max_right _ _) |>.trans (by omega)
        nlinarith
      have hnot : u ^ (n + 1) ∉ RiemannRochSubspace₄ ((n : ℤ) • D) := by
        intro hm
        have := cl_ord_of_mem hm (pow_ne_zero _ hu0) W
        simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, ord_pow, hWu] at this; push_cast at this
        nlinarith
      have hlt : RiemannRochSubspace₄ ((n : ℤ) • D) < RiemannRochSubspace₄ (((n + 1 : ℕ) : ℤ) • D) :=
        lt_of_le_of_ne (riemannRochSpace_mono₁₁ hle) fun he => hnot (he ▸ hmem)
      haveI := riemannRochSpace_finiteDimensional (((n + 1 : ℕ) : ℤ) • D)
      have := Submodule.finrank_lt_finrank_of_lt hlt
      rw [dim_eq_finrank_riemannRochSpace] at ih ⊢; omega
  have h2 := key (2 * gen k F)
  have h3 := (riemann_roch_of_large_deg (D := ((2 * gen k F : ℕ) : ℤ) • D) (by rw [deg_smul, hdeg]; push_cast; omega)).2
  rw [deg_smul, hdeg] at h3
  generalize hn : 2 * gen k F = n at h2 h3
  omega

theorem cl_g0 : GenusZeroStatement k F := by
  constructor
  · intro hg
    obtain ⟨P⟩ := exists_place (k := k) (F := F)
    have hD := cl_single_nonneg P
    have hdm : dm k (LL (Finsupp.single P 1)) = 2 := by
      have := (riemann_roch_of_large_deg (D := Finsupp.single P 1) (by rw [deg_single, hg]; norm_num)).2
      rw [deg_single, hg] at this; push_cast at this; omega
    obtain ⟨f, hf, h0⟩ := cl_exists hD (by omega)
    obtain ⟨_, h1, h2⟩ := cl_deg hD hf h0
    rw [deg_single] at h2
    exact ⟨f, IntermediateField.finrank_eq_one_iff_eq_top.mp (by omega)⟩
  · rintro ⟨u, hu⟩; exact cl_gen_of_top hu

theorem cl_low {D : Dv k F} (hD : 0 ≤ D) (h : 2 ≤ dm k (LL D)) : gen k F = 0 ∨ (IsHyperelliptic₂ k F ∧ 2 ≤ deg D) ∨ 3 ≤ deg D := by
  obtain ⟨f, hf, h0⟩ := cl_exists hD h
  obtain ⟨_, h1, h2⟩ := cl_deg hD hf h0
  by_cases e1 : Module.finrank k⟮f⟯ F = 1
  · exact Or.inl (cl_gen_of_top (IntermediateField.finrank_eq_one_iff_eq_top.mp e1))
  by_cases e2 : Module.finrank k⟮f⟯ F = 2
  · exact Or.inr (Or.inl ⟨⟨f, e2⟩, by omega⟩)
  · exact Or.inr (Or.inr (by omega))

theorem one_le_dim_riemannRoch_of_nonneg {D : Dv k F} (hD : 0 ≤ D) : 1 ≤ dm k (LL D) := by
  have := dim_riemannRoch_mono hD; rw [dim_riemannRoch_zero] at this; exact this

theorem cl_sep : CanonicalSeparatesUnlessHyperelliptic k F := by
  intro hg
  constructor
  · intro P
    have hD := cl_single_nonneg P
    have h1 : dm k (LL (Finsupp.single P 1)) = 1 := by
      have := one_le_dim_riemannRoch_of_nonneg hD
      by_contra hc
      rcases cl_low hD (by omega) with h | h | h
      · omega
      · rw [deg_single] at h; omega
      · rw [deg_single] at h; omega
    have := riemann_roch₂ (Finsupp.single P 1)
    rw [h1, deg_single] at this; omega
  · intro hH P Q
    have hD : (0 : Dv k F) ≤ Finsupp.single P 1 + Finsupp.single Q 1 :=
      add_nonneg (cl_single_nonneg P) (cl_single_nonneg Q)
    have hd : deg (Finsupp.single P 1 + Finsupp.single Q 1) = 2 := by
      rw [deg_add, deg_single, deg_single]; norm_num
    have h1 : dm k (LL (Finsupp.single P 1 + Finsupp.single Q 1)) = 1 := by
      have := one_le_dim_riemannRoch_of_nonneg hD
      by_contra hc
      rcases cl_low hD (by omega) with h | h | h
      · omega
      · exact hH h.1
      · omega
    have := riemann_roch₂ (Finsupp.single P 1 + Finsupp.single Q 1)
    rw [h1, hd] at this; omega

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
