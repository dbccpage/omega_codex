import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.CanonicalMap.CanonicalSubfieldDichotomy

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem hyp_trans {u : F} (h : Module.finrank k⟮u⟯ F = 2) : Transcendental k u := by
  intro ha
  obtain ⟨c, rfl⟩ := const_of_algebraic ha
  have hb : k⟮algebraMap k F c⟯ = ⊥ :=
    IntermediateField.adjoin_simple_eq_bot_iff.mpr (IntermediateField.algebraMap_mem _ c)
  rw [hb, IntermediateField.finrank_bot'] at h
  have : FiniteDimensional k F := Module.finite_of_finrank_pos (by omega)
  obtain ⟨x, hx⟩ := exists_transcendental_function (k := k) (F := F)
  exact hx (Algebra.IsAlgebraic.isAlgebraic x)

theorem neg_mul_pole_order_le_ord_pow {u : F} {n j : ℕ} (hj : j ≤ n) (V : Place k F) :
    -((n : ℤ) * max 0 (-ord V u)) ≤ ord V (u ^ j) := by
  rw [ord_pow]
  rcases le_or_gt 0 (ord V u) with ho | ho
  · rw [max_eq_left (by omega)]; nlinarith
  · rw [max_eq_right (by omega)]
    have : (j : ℤ) ≤ n := by exact_mod_cast hj
    nlinarith

theorem canonical_subfield_ne_top_of_hyperelliptic (hg : 2 ≤ gen k F) (hH : IsHyperelliptic₂ k F) : can k F ≠ ⊤ := by
  obtain ⟨u, hu⟩ := hH
  have ht := hyp_trans hu
  have hu0 := ne_zero_of_transcendental₃ ht
  obtain ⟨-, hdeg⟩ := poleDivisorDegree_holds₂ u ht
  rw [hu] at hdeg
  have hsupp : (Function.support fun V : Place k F => max 0 (-ord V u)).Finite :=
    (ord_finite u).subset fun V hV h => hV (by simp only at h ⊢; rw [h]; simp)
  let B : Dv k F := Finsupp.ofSupportFinite _ hsupp
  have hB : ∀ V, B V = max 0 (-ord V u) := fun V => rfl
  have hdB : deg B = 2 := by rw [deg_eq_finsum]; exact hdeg.symm
  let n := gen k F - 1
  let D : Dv k F := (n : ℤ) • B
  have hD : ∀ V, D V = n * max 0 (-ord V u) := fun V => by
    show ((n : ℤ) • B) V = _
    rw [Finsupp.smul_apply, hB, smul_eq_mul]
  have hdD : deg D = 2 * (gen k F : ℤ) - 2 := by
    show deg ((n : ℤ) • B) = _
    rw [deg_smul, hdB]
    have : ((gen k F - 1 : ℕ) : ℤ) = gen k F - 1 := by omega
    show ((gen k F - 1 : ℕ) : ℤ) * 2 = _
    rw [this]; ring
  have hLm : ∀ j : Fin (gen k F), u ^ (j : ℕ) ∈ RiemannRochSubspace₄ D := fun j =>
    (mem_riemannRochSpace_iff₆ _ _).mpr (Or.inr fun V => by rw [hD]; exact neg_mul_pole_order_le_ord_pow (by have := j.2; omega) V)
  have := riemannRochSpace_finiteDimensional D
  have hl : gen k F ≤ dm k (LL D) := by
    have hli : LinearIndependent k (fun j : Fin (gen k F) => (⟨u ^ (j : ℕ), hLm j⟩ : RiemannRochSubspace₄ D)) :=
      LinearIndependent.of_comp (RiemannRochSubspace₄ D).subtype (linearIndependent_pow_of_transcendental₁₂ ht (gen k F))
    have := hli.fintype_card_le_finrank
    rw [Fintype.card_fin] at this
    rw [dim_eq_finrank_riemannRochSpace]; exact this
  have hrr := riemann_roch₂ D
  have hi : 0 < Module.finrank k (FormSubspaceOfDivisor D) := by rw [← dm_WW_eq_finrank_WS]; omega
  have := finiteDimensional_WS D
  obtain ⟨⟨ω0, hω0m⟩, hω0⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hi
  have hω0 : ω0 ≠ 0 := fun h => hω0 (Subtype.ext h)
  have hω0D : ∀ V, D V ≤ formOrder₂ V ω0 := ((mem_formSubspaceOfDivisor_iff _ _).mp hω0m).resolve_left hω0
  have hWm : ∀ j : Fin (gen k F), u ^ (j : ℕ) * ω0 ∈ FormSubspaceOfDivisor (0 : Dv k F) := fun j =>
    (mem_formSubspaceOfDivisor_iff _ _).mpr (Or.inr fun V => by
      rw [ordw_mul_eq_ord_add_ordw V (pow_ne_zero _ hu0) hω0, Finsupp.coe_zero, Pi.zero_apply, ord_pow]
      have h2 := hω0D V
      rw [hD] at h2
      have hjn : (j : ℕ) ≤ n := by have := j.2; omega
      have hjn' : ((j : ℕ) : ℤ) ≤ (n : ℤ) := by exact_mod_cast hjn
      have hj0 : (0 : ℤ) ≤ ((j : ℕ) : ℤ) := by positivity
      rcases le_or_gt 0 (ord V u) with ho | ho
      · rw [max_eq_left (by omega)] at h2; nlinarith
      · rw [max_eq_right (by omega)] at h2; nlinarith)
  have := finiteDimensional_WS (0 : Dv k F)
  have hli : LinearIndependent k (fun j : Fin (gen k F) => (⟨u ^ (j : ℕ) * ω0, hWm j⟩ : FormSubspaceOfDivisor (0 : Dv k F))) :=
    LinearIndependent.of_comp (FormSubspaceOfDivisor (0 : Dv k F)).subtype
      ((linearIndependent_pow_of_transcendental₁₂ ht (gen k F)).map' (LinearMap.mulRight k ω0)
        (LinearMap.ker_eq_bot.mpr (mul_left_injective₀ hω0)))
  have hsp := hli.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, genus_eq_finrank_formSubspace_zero])
  have hq : ∀ p ∈ WW (0 : Dv k F), ∃ q ∈ k⟮u⟯, p = q * ω0 := by
    intro p hp
    have hm : (⟨p, Submodule.subset_span hp⟩ : FormSubspaceOfDivisor (0 : Dv k F)) ∈
        Submodule.span k (Set.range fun j : Fin (gen k F) =>
          (⟨u ^ (j : ℕ) * ω0, hWm j⟩ : FormSubspaceOfDivisor (0 : Dv k F))) := by rw [hsp]; trivial
    rw [Submodule.mem_span_range_iff_exists_fun] at hm
    obtain ⟨c, hc⟩ := hm
    have e := congrArg Subtype.val hc
    simp only [Submodule.coe_sum, Submodule.coe_smul] at e
    refine ⟨∑ j, c j • u ^ (j : ℕ), IntermediateField.sum_mem _ fun j _ =>
      IntermediateField.smul_mem _ (pow_mem (IntermediateField.mem_adjoin_simple_self k u) _), ?_⟩
    rw [← e, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => (smul_mul_assoc _ _ _).symm
  have hle : can k F ≤ k⟮u⟯ := by
    show IntermediateField.adjoin k (rat k F) ≤ _
    rw [IntermediateField.adjoin_le_iff]
    rintro z ⟨p, hp, q, hq', rfl⟩
    obtain ⟨a, ha, rfl⟩ := hq p hp
    obtain ⟨b, hb, rfl⟩ := hq q hq'
    rw [mul_div_mul_right _ _ hω0]
    exact div_mem ha hb
  intro htop
  rw [htop, top_le_iff] at hle
  rw [hle, IntermediateField.finrank_top] at hu
  omega

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
